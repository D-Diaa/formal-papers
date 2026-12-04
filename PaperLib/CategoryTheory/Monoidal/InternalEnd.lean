module

public import PaperLib.CategoryTheory.Monoidal.EndomorphismAlgebra
public import TauCeti.CategoryTheory.Monoidal.Mod.Comap

/-!
# Internal Endomorphism Algebras and Ostrik's Comparison Functor

Given a right action `MonoidalRightAction C M` of a monoidal category `C` on a category `M` and an
object `m : M` whose orbit functor `actionLeft C m : C ⥤ M` (`X ↦ m ⊙ᵣ X`) admits a right adjoint
`ihom : M ⥤ C` (`adj : actionLeft C m ⊣ ihom`), the internal endomorphism object `ihom.obj m`
inherits a canonical monoid structure in `C`, every `ihom.obj x` inherits a canonical left
`(internalEndMon adj).X`-module structure, and the internal Hom functor lifts to **Ostrik's
comparison functor** `M ⥤ Mod C (internalEndMon adj).X`:

- **Internal endomorphism monoid and module actions**: `internalEndUnit`, `internalHomAct`,
  `internalEndMul`, counit mate identities, unitality and associativity, `internalEndMonObj`,
  `internalEndMon`, `internalHomModObj`, and `isModHom_ihom_map`.
- **Ostrik's comparison functor**: `ostrikComparison : M ⥤ Mod C (internalEndMon adj).X` lifting
  `ihom` (`ostrikComparisonCompForgetIso`) and sending `m` to `Mod.regular (internalEndMon adj).X`
  (`ostrikComparisonSelfIso`), with `(internalEndMon adj).X = ihom.obj m` definitionally.
- **Free-module comparison and exact-pairing recovery**: `ostrikFreeComparison` from
  `TauCeti.freeMod (internalEndMon adj).X` to `actionLeft C m ⋙ ostrikComparison adj`, exact-pairing
  recovery (`internalEndMonIsoExactPairingEndMon`, `ostrikComparisonTensorLeftIso`,
  `ostrikComparisonTensorLeftFullyFaithful`), and `[Nontrivial]` witnesses in `FGModuleCat ℚ`.

All declarations are proved under standard Lean axioms.

## Main declarations

- `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.internalEndUnit`,
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.internalHomAct`,
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.internalEndMul`: internal
  endomorphism unit, internal Hom left action, and internal endomorphism multiplication.
- `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.internalEndMonObj`,
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.internalEndMon`,
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.internalHomModObj`: canonical
  monoid and module structures on `ihom.obj m` and `ihom.obj x`.
- `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.ostrikComparison`,
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.ostrikComparisonCompForgetIso`,
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.ostrikComparisonSelfIso`: Ostrik's
  comparison functor and its compatibility with `Mod.forget` and `Mod.regular`.
- `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.ostrikFreeComparisonApp`,
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.ostrikFreeComparison`: natural
  transformation from free `(internalEndMon adj).X`-modules to Ostrik images of `m ⊙ᵣ X`.
- `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.`
  `internalEndMonIsoExactPairingEndMon`,
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.ostrikComparisonTensorLeftIso`,
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.`
  `ostrikComparisonTensorLeftFullyFaithful`:
  recovery of `ExactPairing.endMon` and `ExactPairing.endTensorFunctor` from
  `tensorLeftAdjunction X Y`.
- `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.`
  `nontrivial_end_internalEndMon_ratProd_fgModuleCat`,
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.`
  `full_ostrikComparison_ratProd_fgModuleCat`,
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.`
  `faithful_ostrikComparison_ratProd_fgModuleCat`,
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction.`
  `not_faithful_ostrikComparison_zero_fgModuleCat_rat`:
  nontrivial positive and negative faithfulness witnesses in `FGModuleCat ℚ`.

## References

- V. Ostrik, *Module categories, weak Hopf algebras and modular invariants*, Transformation Groups
  8 (2003), 177–206, DOI: 10.1007/s00031-003-0515-6.
- P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS (2015), ISBN: 978-1-4704-3441-0.
-/

public section

namespace PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction

open _root_.CategoryTheory MonoidalCategory Limits MonoidalRightAction
open scoped MonObj ModObj ZeroObject PaperLib.CategoryTheory

section InternalEndAlgebra

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [MonoidalRightAction C M]
  {m : M} {ihom : M ⥤ C}

/-- The unit morphism `𝟙_ C ⟶ ihom.obj m` of the internal endomorphism algebra associated to an
adjunction `adj : actionLeft C m ⊣ ihom`, defined as the adjunct of `(ρᵣ m).hom : m ⊙ᵣ 𝟙_ C ⟶ m`. -/
@[expose]
def internalEndUnit (adj : actionLeft C m ⊣ ihom) : 𝟙_ C ⟶ ihom.obj m :=
  adj.homEquiv (𝟙_ C) m (ρᵣ m).hom

/-- Definitional unfolding of `internalEndUnit`. -/
lemma internalEndUnit_def (adj : actionLeft C m ⊣ ihom) :
    internalEndUnit adj = adj.homEquiv (𝟙_ C) m (ρᵣ m).hom :=
  rfl

/-- Evaluating `m ⊴ᵣ internalEndUnit adj` against `adj.counit.app m` recovers `(ρᵣ m).hom`. -/
@[simp, grind =]
theorem actionHomRight_internalEndUnit_counit (adj : actionLeft C m ⊣ ihom) :
    dsimp% [curriedAction] m ⊴ᵣ internalEndUnit adj ≫ adj.counit.app m = (ρᵣ m).hom :=
  (adj.homEquiv (𝟙_ C) m).left_inv (ρᵣ m).hom

/-- Reassociated variant of `actionHomRight_internalEndUnit_counit` postcomposed with `h`. -/
@[simp, grind =]
theorem actionHomRight_internalEndUnit_counit_assoc (adj : actionLeft C m ⊣ ihom) {Z : M}
    (h : m ⟶ Z) :
    dsimp% [curriedAction] m ⊴ᵣ internalEndUnit adj ≫ adj.counit.app m ≫ h =
      (ρᵣ m).hom ≫ h := by
  let εm : m ⊙ᵣ ihom.obj m ⟶ m := adj.counit.app m
  change m ⊴ᵣ internalEndUnit adj ≫ εm ≫ h = (ρᵣ m).hom ≫ h
  rw [← Category.assoc, actionHomRight_internalEndUnit_counit adj]

/-- The canonical left action `ihom.obj m ⊗ ihom.obj x ⟶ ihom.obj x` induced by an adjunction
`adj : actionLeft C m ⊣ ihom`, defined as the adjunct of sequential counit evaluation
`m ⊙ᵣ (ihom.obj m ⊗ ihom.obj x) ⟶ (m ⊙ᵣ ihom.obj m) ⊙ᵣ ihom.obj x ⟶ m ⊙ᵣ ihom.obj x ⟶ x`. -/
@[expose]
def internalHomAct (adj : actionLeft C m ⊣ ihom) (x : M) :
    ihom.obj m ⊗ ihom.obj x ⟶ ihom.obj x :=
  adj.homEquiv (ihom.obj m ⊗ ihom.obj x) x
    ((αᵣ m (ihom.obj m) (ihom.obj x)).hom ≫ adj.counit.app m ⊵ᵣ ihom.obj x ≫ adj.counit.app x)

/-- Definitional unfolding of `internalHomAct`. -/
lemma internalHomAct_def (adj : actionLeft C m ⊣ ihom) (x : M) :
    internalHomAct adj x =
      adj.homEquiv (ihom.obj m ⊗ ihom.obj x) x
        ((αᵣ m (ihom.obj m) (ihom.obj x)).hom ≫
          adj.counit.app m ⊵ᵣ ihom.obj x ≫ adj.counit.app x) :=
  rfl

/-- Evaluating `m ⊴ᵣ internalHomAct adj x` against `adj.counit.app x` recovers the two-step counit
evaluation composite. -/
@[simp, grind =]
theorem actionHomRight_internalHomAct_counit (adj : actionLeft C m ⊣ ihom) (x : M) :
    dsimp% [curriedAction] m ⊴ᵣ internalHomAct adj x ≫ adj.counit.app x =
      (αᵣ m (ihom.obj m) (ihom.obj x)).hom ≫
        adj.counit.app m ⊵ᵣ ihom.obj x ≫ adj.counit.app x :=
  (adj.homEquiv (ihom.obj m ⊗ ihom.obj x) x).left_inv _

/-- Reassociated variant of `actionHomRight_internalHomAct_counit` postcomposed with `h : x ⟶ Z`. -/
@[simp, grind =]
theorem actionHomRight_internalHomAct_counit_assoc (adj : actionLeft C m ⊣ ihom) (x : M) {Z : M}
    (h : x ⟶ Z) :
    dsimp% [curriedAction] m ⊴ᵣ internalHomAct adj x ≫ adj.counit.app x ≫ h =
      (αᵣ m (ihom.obj m) (ihom.obj x)).hom ≫
        adj.counit.app m ⊵ᵣ ihom.obj x ≫ adj.counit.app x ≫ h := by
  let εm : m ⊙ᵣ ihom.obj m ⟶ m := adj.counit.app m
  let εx : m ⊙ᵣ ihom.obj x ⟶ x := adj.counit.app x
  have hx : m ⊴ᵣ internalHomAct adj x ≫ εx =
      (αᵣ m (ihom.obj m) (ihom.obj x)).hom ≫ εm ⊵ᵣ ihom.obj x ≫ εx :=
    actionHomRight_internalHomAct_counit adj x
  change m ⊴ᵣ internalHomAct adj x ≫ εx ≫ h =
    (αᵣ m (ihom.obj m) (ihom.obj x)).hom ≫ εm ⊵ᵣ ihom.obj x ≫ εx ≫ h
  rw [← Category.assoc, hx, Category.assoc, Category.assoc]

/-- The multiplication morphism `ihom.obj m ⊗ ihom.obj m ⟶ ihom.obj m` of the internal endomorphism
algebra associated to `adj : actionLeft C m ⊣ ihom`, defined as `internalHomAct adj m`. -/
@[expose]
def internalEndMul (adj : actionLeft C m ⊣ ihom) :
    ihom.obj m ⊗ ihom.obj m ⟶ ihom.obj m :=
  internalHomAct adj m

/-- Definitional unfolding of `internalEndMul`. -/
lemma internalEndMul_def (adj : actionLeft C m ⊣ ihom) :
    internalEndMul adj = internalHomAct adj m :=
  rfl

/-- Evaluating `m ⊴ᵣ internalEndMul adj` against `adj.counit.app m` recovers iterated counit
evaluation on `m`. -/
@[simp, grind =]
theorem actionHomRight_internalEndMul_counit (adj : actionLeft C m ⊣ ihom) :
    dsimp% [curriedAction] m ⊴ᵣ internalEndMul adj ≫ adj.counit.app m =
      (αᵣ m (ihom.obj m) (ihom.obj m)).hom ≫
        adj.counit.app m ⊵ᵣ ihom.obj m ≫ adj.counit.app m :=
  actionHomRight_internalHomAct_counit adj m

/-- Reassociated variant of `actionHomRight_internalEndMul_counit` postcomposed with `h : m ⟶ Z`. -/
@[simp, grind =]
theorem actionHomRight_internalEndMul_counit_assoc (adj : actionLeft C m ⊣ ihom) {Z : M}
    (h : m ⟶ Z) :
    dsimp% [curriedAction] m ⊴ᵣ internalEndMul adj ≫ adj.counit.app m ≫ h =
      (αᵣ m (ihom.obj m) (ihom.obj m)).hom ≫
        adj.counit.app m ⊵ᵣ ihom.obj m ≫ adj.counit.app m ≫ h :=
  actionHomRight_internalHomAct_counit_assoc adj m h

private lemma homEquiv_symm_eq (adj : actionLeft C m ⊣ ihom) {X : C} {x : M}
    (g : X ⟶ ihom.obj x) :
    (adj.homEquiv X x).symm g = (m ⊴ᵣ g : m ⊙ᵣ X ⟶ m ⊙ᵣ ihom.obj x) ≫ adj.counit.app x :=
  rfl

/-- Left unitality of `internalHomAct adj x` with respect to `internalEndUnit adj`. -/
theorem internalEndUnit_internalHomAct (adj : actionLeft C m ⊣ ihom) (x : M) :
    internalEndUnit adj ▷ ihom.obj x ≫ internalHomAct adj x = (λ_ (ihom.obj x)).hom := by
  apply (adj.homEquiv (𝟙_ C ⊗ ihom.obj x) x).symm.injective
  rw [homEquiv_symm_eq, homEquiv_symm_eq]
  let εm : m ⊙ᵣ ihom.obj m ⟶ m := adj.counit.app m
  let εx : m ⊙ᵣ ihom.obj x ⟶ x := adj.counit.app x
  have hu : m ⊴ᵣ internalEndUnit adj ≫ εm = (ρᵣ m).hom :=
    actionHomRight_internalEndUnit_counit adj
  have ha : m ⊴ᵣ internalHomAct adj x ≫ εx =
      (αᵣ m (ihom.obj m) (ihom.obj x)).hom ≫ εm ⊵ᵣ ihom.obj x ≫ εx :=
    actionHomRight_internalHomAct_counit adj x
  change m ⊴ᵣ (internalEndUnit adj ▷ ihom.obj x ≫ internalHomAct adj x) ≫ εx =
    m ⊴ᵣ (λ_ (ihom.obj x)).hom ≫ εx
  rw [actionHomRight_comp_assoc, ha, actionHomRight_whiskerRight_assoc, Iso.inv_hom_id_assoc,
    ← comp_actionHomLeft_assoc, hu, ← actionHom_leftUnitor_assoc]

/-- Right unitality of `internalEndMul adj` with respect to `internalEndUnit adj`. -/
theorem internalEndMul_rightUnital (adj : actionLeft C m ⊣ ihom) :
    ihom.obj m ◁ internalEndUnit adj ≫ internalEndMul adj = (ρ_ (ihom.obj m)).hom := by
  apply (adj.homEquiv (ihom.obj m ⊗ 𝟙_ C) m).symm.injective
  rw [homEquiv_symm_eq, homEquiv_symm_eq]
  let εm : m ⊙ᵣ ihom.obj m ⟶ m := adj.counit.app m
  have hu : m ⊴ᵣ internalEndUnit adj ≫ εm = (ρᵣ m).hom :=
    actionHomRight_internalEndUnit_counit adj
  have hm : m ⊴ᵣ internalEndMul adj ≫ εm =
      (αᵣ m (ihom.obj m) (ihom.obj m)).hom ≫ εm ⊵ᵣ ihom.obj m ≫ εm :=
    actionHomRight_internalEndMul_counit adj
  change m ⊴ᵣ (ihom.obj m ◁ internalEndUnit adj ≫ internalEndMul adj) ≫ εm =
    m ⊴ᵣ (ρ_ (ihom.obj m)).hom ≫ εm
  rw [actionHomRight_comp_assoc, hm, whiskerRight_actionHomLeft,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    action_exchange_assoc, hu, ← actionUnitIso_hom_naturality, ← actionHom_rightUnitor_assoc]

/-- Associativity of the left action `internalHomAct adj x` with respect to `internalEndMul adj`. -/
theorem internalHomAct_assoc (adj : actionLeft C m ⊣ ihom) (x : M) :
    internalEndMul adj ▷ ihom.obj x ≫ internalHomAct adj x =
      (α_ (ihom.obj m) (ihom.obj m) (ihom.obj x)).hom ≫
        ihom.obj m ◁ internalHomAct adj x ≫ internalHomAct adj x := by
  apply (adj.homEquiv ((ihom.obj m ⊗ ihom.obj m) ⊗ ihom.obj x) x).symm.injective
  rw [homEquiv_symm_eq, homEquiv_symm_eq]
  let εm : m ⊙ᵣ ihom.obj m ⟶ m := adj.counit.app m
  let εx : m ⊙ᵣ ihom.obj x ⟶ x := adj.counit.app x
  have hm : m ⊴ᵣ internalEndMul adj ≫ εm =
      (αᵣ m (ihom.obj m) (ihom.obj m)).hom ≫ εm ⊵ᵣ ihom.obj m ≫ εm :=
    actionHomRight_internalEndMul_counit adj
  have hx : m ⊴ᵣ internalHomAct adj x ≫ εx =
      (αᵣ m (ihom.obj m) (ihom.obj x)).hom ≫ εm ⊵ᵣ ihom.obj x ≫ εx :=
    actionHomRight_internalHomAct_counit adj x
  change m ⊴ᵣ (internalEndMul adj ▷ ihom.obj x ≫ internalHomAct adj x) ≫ εx =
    m ⊴ᵣ ((α_ (ihom.obj m) (ihom.obj m) (ihom.obj x)).hom ≫
      ihom.obj m ◁ internalHomAct adj x ≫ internalHomAct adj x) ≫ εx
  have hmid : (m ⊙ᵣ ihom.obj m) ⊴ᵣ internalHomAct adj x ≫ (εm ⊵ᵣ ihom.obj x ≫ εx) =
      εm ⊵ᵣ (ihom.obj m ⊗ ihom.obj x) ≫
        (αᵣ m (ihom.obj m) (ihom.obj x)).hom ≫ εm ⊵ᵣ ihom.obj x ≫ εx := by
    rw [action_exchange_assoc, hx]
  have hnat : εm ⊵ᵣ (ihom.obj m ⊗ ihom.obj x) ≫ (αᵣ m (ihom.obj m) (ihom.obj x)).hom =
      (αᵣ (m ⊙ᵣ ihom.obj m) (ihom.obj m) (ihom.obj x)).hom ≫ (εm ⊵ᵣ ihom.obj m) ⊵ᵣ ihom.obj x := by
    rw [actionHomLeft_tensor, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [actionHomRight_comp_assoc, hx, actionHomRight_whiskerRight_assoc, Iso.inv_hom_id_assoc,
    ← comp_actionHomLeft_assoc, hm, comp_actionHomLeft, comp_actionHomLeft,
    Category.assoc, Category.assoc]
  symm
  rw [actionHomRight_comp_assoc, actionHomRight_comp_assoc, hx, whiskerRight_actionHomLeft,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hmid,
    ← Category.assoc (εm ⊵ᵣ (ihom.obj m ⊗ ihom.obj x)), hnat, Category.assoc,
    ← actionHom_associator_assoc]

/-- The canonical internal endomorphism monoid structure `MonObj (ihom.obj m)` associated to an
adjunction `adj : actionLeft C m ⊣ ihom`. -/
@[expose, instance_reducible]
def internalEndMonObj (adj : actionLeft C m ⊣ ihom) : MonObj (ihom.obj m) where
  one := internalEndUnit adj
  mul := internalEndMul adj
  one_mul := internalEndUnit_internalHomAct adj m
  mul_one := internalEndMul_rightUnital adj
  mul_assoc := internalHomAct_assoc adj m

/-- The unit of `internalEndMonObj adj` is `internalEndUnit adj`. -/
lemma internalEndMonObj_one (adj : actionLeft C m ⊣ ihom) :
    (internalEndMonObj adj).one = internalEndUnit adj :=
  rfl

/-- The multiplication of `internalEndMonObj adj` is `internalEndMul adj`. -/
lemma internalEndMonObj_mul (adj : actionLeft C m ⊣ ihom) :
    (internalEndMonObj adj).mul = internalEndMul adj :=
  rfl

/-- The bundled internal endomorphism monoid `ihom.obj m` in `Mon C` associated to
`adj : actionLeft C m ⊣ ihom`. -/
@[expose]
def internalEndMon (adj : actionLeft C m ⊣ ihom) : Mon C :=
  { X := ihom.obj m
    mon := internalEndMonObj adj }

/-- Definitional unfolding of `internalEndMon`. -/
lemma internalEndMon_def (adj : actionLeft C m ⊣ ihom) :
    internalEndMon adj = { X := ihom.obj m, mon := internalEndMonObj adj } :=
  rfl

/-- The underlying object of `internalEndMon adj` in `C` is `ihom.obj m`. -/
@[simp, grind =]
lemma internalEndMon_X (adj : actionLeft C m ⊣ ihom) :
    (internalEndMon adj).X = ihom.obj m :=
  rfl

/-- The monoid structure on `internalEndMon adj` is `internalEndMonObj adj`. -/
lemma internalEndMon_mon (adj : actionLeft C m ⊣ ihom) :
    (internalEndMon adj).mon = internalEndMonObj adj :=
  rfl

/-- For every `x : M`, `ihom.obj x` carries a canonical left `(internalEndMon adj).X`-module action
given by `internalHomAct adj x`. -/
@[expose, instance_reducible]
def internalHomModObj (adj : actionLeft C m ⊣ ihom) (x : M) :
    ModObj (internalEndMon adj).X (ihom.obj x) where
  smul := internalHomAct adj x
  one_smul := internalEndUnit_internalHomAct adj x
  mul_smul := internalHomAct_assoc adj x

/-- The scalar multiplication of `internalHomModObj adj x` is `internalHomAct adj x`. -/
lemma internalHomModObj_smul (adj : actionLeft C m ⊣ ihom) (x : M) :
    (internalHomModObj adj x).smul = internalHomAct adj x :=
  rfl

/-- For every morphism `f : x ⟶ y` in `M`, `ihom.map f : ihom.obj x ⟶ ihom.obj y` is a morphism of
left `(internalEndMon adj).X`-modules with respect to `internalHomModObj adj`. -/
theorem isModHom_ihom_map (adj : actionLeft C m ⊣ ihom) {x y : M} (f : x ⟶ y) :
    let _ := internalHomModObj adj x
    let _ := internalHomModObj adj y
    IsModHom (internalEndMon adj).X (ihom.map f) := by
  let _ := internalHomModObj adj x
  let _ := internalHomModObj adj y
  refine ⟨?_⟩
  change internalHomAct adj x ≫ ihom.map f = ihom.obj m ◁ ihom.map f ≫ internalHomAct adj y
  apply (adj.homEquiv (ihom.obj m ⊗ ihom.obj x) y).symm.injective
  have hsymm := adj.homEquiv_naturality_right_symm (internalHomAct adj x) f
  rw [hsymm, homEquiv_symm_eq, homEquiv_symm_eq]
  let εm : m ⊙ᵣ ihom.obj m ⟶ m := adj.counit.app m
  let εx : m ⊙ᵣ ihom.obj x ⟶ x := adj.counit.app x
  let εy : m ⊙ᵣ ihom.obj y ⟶ y := adj.counit.app y
  have hx : m ⊴ᵣ internalHomAct adj x ≫ εx =
      (αᵣ m (ihom.obj m) (ihom.obj x)).hom ≫ εm ⊵ᵣ ihom.obj x ≫ εx :=
    actionHomRight_internalHomAct_counit adj x
  have hy : m ⊴ᵣ internalHomAct adj y ≫ εy =
      (αᵣ m (ihom.obj m) (ihom.obj y)).hom ≫ εm ⊵ᵣ ihom.obj y ≫ εy :=
    actionHomRight_internalHomAct_counit adj y
  have hnat : m ⊴ᵣ ihom.map f ≫ εy = εx ≫ f := adj.counit.naturality f
  change (m ⊴ᵣ internalHomAct adj x ≫ εx) ≫ f =
    m ⊴ᵣ (ihom.obj m ◁ ihom.map f ≫ internalHomAct adj y) ≫ εy
  rw [hx, Category.assoc, Category.assoc, ← hnat,
    actionHomRight_comp_assoc, hy, whiskerRight_actionHomLeft,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, action_exchange_assoc]

/-- **Ostrik's comparison functor** `M ⥤ Mod C (internalEndMon adj).X` associated to an adjunction
`adj : actionLeft C m ⊣ ihom`, sending `x ↦ (ihom.obj x, internalHomModObj adj x)` and
`f ↦ ihom.map f` (where `(internalEndMon adj).X = ihom.obj m` definitionally). -/
@[expose]
def ostrikComparison (adj : actionLeft C m ⊣ ihom) :
    M ⥤ _root_.CategoryTheory.Mod C (internalEndMon adj).X where
  obj x := let _ := internalHomModObj adj x; ⟨ihom.obj x⟩
  map {x y} f :=
    let _ := internalHomModObj adj x
    let _ := internalHomModObj adj y
    have _ := isModHom_ihom_map adj f
    ⟨ihom.map f⟩
  map_id x := by ext; exact ihom.map_id x
  map_comp f g := by ext; exact ihom.map_comp f g

/-- Definitional unfolding of `ostrikComparison`. -/
lemma ostrikComparison_def (adj : actionLeft C m ⊣ ihom) :
    ostrikComparison adj =
      { obj := fun x ↦ let _ := internalHomModObj adj x; ⟨ihom.obj x⟩
        map := fun {x y} f ↦
          let _ := internalHomModObj adj x
          let _ := internalHomModObj adj y
          have _ := isModHom_ihom_map adj f
          ⟨ihom.map f⟩
        map_id := (ostrikComparison adj).map_id
        map_comp := (ostrikComparison adj).map_comp } :=
  rfl

/-- The underlying object of `(ostrikComparison adj).obj x` in `C` is `ihom.obj x`. -/
@[simp, grind =]
theorem ostrikComparison_obj_X (adj : actionLeft C m ⊣ ihom) (x : M) :
    ((ostrikComparison adj).obj x).X = ihom.obj x :=
  rfl

/-- The left `(internalEndMon adj).X`-module structure on `(ostrikComparison adj).obj x` is
`internalHomModObj adj x`. -/
theorem ostrikComparison_obj_mod (adj : actionLeft C m ⊣ ihom) (x : M) :
    ((ostrikComparison adj).obj x).mod = internalHomModObj adj x :=
  rfl

/-- The underlying morphism of `(ostrikComparison adj).map f` in `C` is `ihom.map f`. -/
@[simp, grind =]
theorem ostrikComparison_map_hom (adj : actionLeft C m ⊣ ihom) {x y : M} (f : x ⟶ y) :
    ((ostrikComparison adj).map f).hom = ihom.map f :=
  rfl

/-- Composing `ostrikComparison adj` with the forgetful functor `Mod.forget (internalEndMon adj).X`
recovers `ihom` up to a canonical natural isomorphism with identity components. -/
def ostrikComparisonCompForgetIso (adj : actionLeft C m ⊣ ihom) :
    ostrikComparison adj ⋙ _root_.CategoryTheory.Mod.forget (internalEndMon adj).X ≅ ihom :=
  NatIso.ofComponents (fun x ↦ Iso.refl (ihom.obj x)) (fun f ↦ by
    change ihom.map f ≫ 𝟙 _ = 𝟙 _ ≫ ihom.map f
    rw [Category.comp_id, Category.id_comp])

/-- Definitional unfolding of `ostrikComparisonCompForgetIso`. -/
lemma ostrikComparisonCompForgetIso_def (adj : actionLeft C m ⊣ ihom) :
    ostrikComparisonCompForgetIso adj =
      NatIso.ofComponents (fun x ↦ Iso.refl (ihom.obj x)) (fun f ↦ by
        change ihom.map f ≫ 𝟙 _ = 𝟙 _ ≫ ihom.map f
        rw [Category.comp_id, Category.id_comp]) := by
  rfl

/-- The component at `x` of `(ostrikComparisonCompForgetIso adj).hom` is `𝟙 (ihom.obj x)`. -/
@[simp, grind =]
theorem ostrikComparisonCompForgetIso_hom_app (adj : actionLeft C m ⊣ ihom) (x : M) :
    (ostrikComparisonCompForgetIso adj).hom.app x = 𝟙 (ihom.obj x) := by
  rfl

/-- The component at `x` of `(ostrikComparisonCompForgetIso adj).inv` is `𝟙 (ihom.obj x)`. -/
@[simp, grind =]
theorem ostrikComparisonCompForgetIso_inv_app (adj : actionLeft C m ⊣ ihom) (x : M) :
    (ostrikComparisonCompForgetIso adj).inv.app x = 𝟙 (ihom.obj x) := by
  rfl

/-- Ostrik's comparison functor sends the base object `m` to the regular left module
`Mod.regular (internalEndMon adj).X` via a canonical isomorphism whose underlying morphism is
`𝟙 (ihom.obj m)`. -/
def ostrikComparisonSelfIso (adj : actionLeft C m ⊣ ihom) :
    (ostrikComparison adj).obj m ≅ _root_.CategoryTheory.Mod.regular (internalEndMon adj).X where
  hom := _root_.CategoryTheory.Mod.Hom.mk' (𝟙 (ihom.obj m)) (by
    change internalEndMul adj ≫ 𝟙 (ihom.obj m) =
      ihom.obj m ◁ 𝟙 (ihom.obj m) ≫ internalEndMul adj
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp])
  inv := _root_.CategoryTheory.Mod.Hom.mk' (𝟙 (ihom.obj m)) (by
    change internalEndMul adj ≫ 𝟙 (ihom.obj m) =
      ihom.obj m ◁ 𝟙 (ihom.obj m) ≫ internalEndMul adj
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp])
  hom_inv_id := by ext; exact Category.comp_id (𝟙 (ihom.obj m))
  inv_hom_id := by ext; exact Category.comp_id (𝟙 (ihom.obj m))

/-- The underlying morphism of `(ostrikComparisonSelfIso adj).hom` is `𝟙 (ihom.obj m)`. -/
@[simp, grind =]
theorem ostrikComparisonSelfIso_hom_hom (adj : actionLeft C m ⊣ ihom) :
    (ostrikComparisonSelfIso adj).hom.hom = 𝟙 (ihom.obj m) := by
  rfl

/-- The underlying morphism of `(ostrikComparisonSelfIso adj).inv` is `𝟙 (ihom.obj m)`. -/
@[simp, grind =]
theorem ostrikComparisonSelfIso_inv_hom (adj : actionLeft C m ⊣ ihom) :
    (ostrikComparisonSelfIso adj).inv.hom = 𝟙 (ihom.obj m) := by
  rfl

end InternalEndAlgebra

section OstrikFreeComparison

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [MonoidalRightAction C M]
  {m : M} {ihom : M ⥤ C}

/-- Component at `X : C` of the free-module comparison transformation
`(TauCeti.freeMod (internalEndMon adj).X).obj X ⟶ (ostrikComparison adj).obj (m ⊙ᵣ X)`, obtained by
extending the adjunction unit `adj.unit.app X : X ⟶ ihom.obj (m ⊙ᵣ X)` via
`TauCeti.freeModDesc`. -/
@[expose]
noncomputable def ostrikFreeComparisonApp (adj : actionLeft C m ⊣ ihom) (X : C) :
    (TauCeti.freeMod (internalEndMon adj).X).obj X ⟶ (ostrikComparison adj).obj (m ⊙ᵣ X) :=
  TauCeti.freeModDesc (internalEndMon adj).X ((ostrikComparison adj).obj (m ⊙ᵣ X)) (adj.unit.app X)

/-- Definitional unfolding of `ostrikFreeComparisonApp`. -/
lemma ostrikFreeComparisonApp_def (adj : actionLeft C m ⊣ ihom) (X : C) :
    ostrikFreeComparisonApp adj X =
      TauCeti.freeModDesc (internalEndMon adj).X ((ostrikComparison adj).obj (m ⊙ᵣ X))
        (adj.unit.app X) :=
  rfl

/-- The underlying morphism of `ostrikFreeComparisonApp adj X` is
`ihom.obj m ◁ adj.unit.app X ≫ internalHomAct adj (m ⊙ᵣ X)`. -/
@[simp, grind =]
theorem ostrikFreeComparisonApp_hom (adj : actionLeft C m ⊣ ihom) (X : C) :
    (ostrikFreeComparisonApp adj X).hom =
      ihom.obj m ◁ (adj.unit.app X : X ⟶ ihom.obj (m ⊙ᵣ X)) ≫ internalHomAct adj (m ⊙ᵣ X) := by
  let uX : X ⟶ ((ostrikComparison adj).obj (m ⊙ᵣ X)).X := adj.unit.app X
  exact TauCeti.freeModDesc_hom (internalEndMon adj).X ((ostrikComparison adj).obj (m ⊙ᵣ X)) uX

/-- Restricting `ostrikFreeComparisonApp adj X` along the free-module generator inclusion
`TauCeti.freeModι` recovers `adj.unit.app X`. -/
@[simp↓, grind =]
theorem freeModι_ostrikFreeComparisonApp (adj : actionLeft C m ⊣ ihom) (X : C) :
    dsimp% [curriedAction]
      TauCeti.freeModι (internalEndMon adj).X X ≫ (ostrikFreeComparisonApp adj X).hom =
        adj.unit.app X :=
  TauCeti.freeModι_desc (internalEndMon adj).X ((ostrikComparison adj).obj (m ⊙ᵣ X))
    (adj.unit.app X)

/-- Reassociated variant of `freeModι_ostrikFreeComparisonApp` postcomposed with `h`. -/
@[simp↓, grind =]
theorem freeModι_ostrikFreeComparisonApp_assoc (adj : actionLeft C m ⊣ ihom) (X : C) {Z : C}
    (h : ihom.obj (m ⊙ᵣ X) ⟶ Z) :
    dsimp% [curriedAction]
      TauCeti.freeModι (internalEndMon adj).X X ≫ (ostrikFreeComparisonApp adj X).hom ≫ h =
        adj.unit.app X ≫ h := by
  let uX : X ⟶ ihom.obj (m ⊙ᵣ X) := adj.unit.app X
  let φ : ihom.obj m ⊗ X ⟶ ihom.obj (m ⊙ᵣ X) := (ostrikFreeComparisonApp adj X).hom
  let ι : X ⟶ ihom.obj m ⊗ X := TauCeti.freeModι (internalEndMon adj).X X
  exact (Category.assoc ι φ h).symm.trans
    (congrArg (· ≫ h) (freeModι_ostrikFreeComparisonApp adj X))

/-- Naturality of `ostrikFreeComparisonApp adj` in `f : X ⟶ Y`. -/
@[reassoc]
theorem ostrikFreeComparisonApp_naturality (adj : actionLeft C m ⊣ ihom) {X Y : C} (f : X ⟶ Y) :
    (TauCeti.freeMod (internalEndMon adj).X).map f ≫ ostrikFreeComparisonApp adj Y =
      ostrikFreeComparisonApp adj X ≫ (ostrikComparison adj).map (m ⊴ᵣ f) := by
  apply TauCeti.freeMod_hom_ext
  let uX : X ⟶ ihom.obj (m ⊙ᵣ X) := adj.unit.app X
  let uY : Y ⟶ ihom.obj (m ⊙ᵣ Y) := adj.unit.app Y
  let φX : ihom.obj m ⊗ X ⟶ ihom.obj (m ⊙ᵣ X) := (ostrikFreeComparisonApp adj X).hom
  let φY : ihom.obj m ⊗ Y ⟶ ihom.obj (m ⊙ᵣ Y) := (ostrikFreeComparisonApp adj Y).hom
  let ιX : X ⟶ ihom.obj m ⊗ X := TauCeti.freeModι (internalEndMon adj).X X
  let ιY : Y ⟶ ihom.obj m ⊗ Y := TauCeti.freeModι (internalEndMon adj).X Y
  have h1 : ιX ≫ φX = uX := freeModι_ostrikFreeComparisonApp adj X
  have h2 : ιY ≫ φY = uY := freeModι_ostrikFreeComparisonApp adj Y
  have hnat : f ≫ uY = uX ≫ ihom.map (m ⊴ᵣ f) := adj.unit.naturality f
  have hgen : f ≫ ιY = ιX ≫ ihom.obj m ◁ f :=
    TauCeti.freeModι_naturality (internalEndMon adj).X f
  change ιX ≫ (ihom.obj m ◁ f ≫ φY) = ιX ≫ (φX ≫ ihom.map (m ⊴ᵣ f))
  rw [← Category.assoc, ← hgen, Category.assoc, h2, hnat, ← Category.assoc, h1]

/-- Canonical natural transformation from the free `(internalEndMon adj).X`-module functor
`TauCeti.freeMod (internalEndMon adj).X` to `actionLeft C m ⋙ ostrikComparison adj`. -/
@[expose]
noncomputable def ostrikFreeComparison (adj : actionLeft C m ⊣ ihom) :
    TauCeti.freeMod (internalEndMon adj).X ⟶ actionLeft C m ⋙ ostrikComparison adj where
  app X := ostrikFreeComparisonApp adj X
  naturality _ _ f := ostrikFreeComparisonApp_naturality adj f

/-- Definitional unfolding of `ostrikFreeComparison`. -/
lemma ostrikFreeComparison_def (adj : actionLeft C m ⊣ ihom) :
    ostrikFreeComparison adj =
      { app := fun X ↦ ostrikFreeComparisonApp adj X
        naturality := fun _ _ f ↦ ostrikFreeComparisonApp_naturality adj f } :=
  rfl

/-- The component of `ostrikFreeComparison adj` at `X : C` is `ostrikFreeComparisonApp adj X`. -/
@[simp, grind =]
theorem ostrikFreeComparison_app (adj : actionLeft C m ⊣ ihom) (X : C) :
    (ostrikFreeComparison adj).app X = ostrikFreeComparisonApp adj X := by
  rw [ostrikFreeComparison_def]

/-- At the monoidal unit `𝟙_ C`, `ostrikFreeComparisonApp adj (𝟙_ C)` has underlying morphism
`(ρ_ (ihom.obj m)).hom ≫ ihom.map (ρᵣ m).inv`, and in particular is an isomorphism. -/
theorem ostrikFreeComparisonApp_unit_hom (adj : actionLeft C m ⊣ ihom) :
    (ostrikFreeComparisonApp adj (𝟙_ C)).hom =
      (ρ_ (ihom.obj m)).hom ≫ ihom.map (ρᵣ m).inv := by
  let rHom : (actionLeft C m).obj (𝟙_ C) ⟶ m := (ρᵣ m).hom
  let rInv : m ⟶ (actionLeft C m).obj (𝟙_ C) := (ρᵣ m).inv
  let rInv' : m ⟶ m ⊙ᵣ 𝟙_ C := (ρᵣ[C] m).inv
  let u0 : 𝟙_ C ⟶ ihom.obj (m ⊙ᵣ 𝟙_ C) := adj.unit.app (𝟙_ C)
  have hu0 : u0 = internalEndUnit adj ≫ ihom.map rInv' := by
    have hr := adj.homEquiv_naturality_right rHom rInv
    have hid : rHom ≫ rInv = 𝟙 ((actionLeft C m).obj (𝟙_ C)) := (ρᵣ m).hom_inv_id
    have h1 := (adj.homEquiv_id (𝟙_ C)).symm
    have h2 := congrArg (adj.homEquiv (𝟙_ C) ((actionLeft C m).obj (𝟙_ C))) hid.symm
    exact h1.trans (h2.trans hr)
  let _ := internalHomModObj adj m
  let _ := internalHomModObj adj (m ⊙ᵣ 𝟙_ C)
  have _ := isModHom_ihom_map adj rInv'
  have hlin : internalHomAct adj m ≫ ihom.map rInv' =
      ihom.obj m ◁ ihom.map rInv' ≫ internalHomAct adj (m ⊙ᵣ 𝟙_ C) :=
    IsModHom.smul_hom (A := (internalEndMon adj).X) (f := ihom.map rInv')
  have h0 : (ostrikFreeComparisonApp adj (𝟙_ C)).hom =
      ihom.obj m ◁ u0 ≫ internalHomAct adj (m ⊙ᵣ 𝟙_ C) :=
    ostrikFreeComparisonApp_hom adj (𝟙_ C)
  rw [h0, hu0, whiskerLeft_comp_assoc,
    ← hlin, ← internalEndMul_def, ← Category.assoc, internalEndMul_rightUnital]

/-- Canonical isomorphism `(TauCeti.freeMod (internalEndMon adj).X).obj (𝟙_ C) ≅
(ostrikComparison adj).obj (m ⊙ᵣ 𝟙_ C)` whose forward morphism is
`ostrikFreeComparisonApp adj (𝟙_ C)`. -/
noncomputable def ostrikFreeComparisonAppUnitIso (adj : actionLeft C m ⊣ ihom) :
    (TauCeti.freeMod (internalEndMon adj).X).obj (𝟙_ C) ≅
      (ostrikComparison adj).obj (m ⊙ᵣ 𝟙_ C) :=
  let uIso : ((TauCeti.freeMod (internalEndMon adj).X).obj (𝟙_ C)).X ≅
      ((ostrikComparison adj).obj (m ⊙ᵣ 𝟙_ C)).X :=
    ρ_ (ihom.obj m) ≪≫ ihom.mapIso (ρᵣ m).symm
  let f := ostrikFreeComparisonApp adj (𝟙_ C)
  have hhom : f.hom = uIso.hom := ostrikFreeComparisonApp_unit_hom adj
  { hom := f
    inv := _root_.CategoryTheory.Mod.Hom.mk' uIso.inv (by
      let smulF : (internalEndMon adj).X ⊗ ((TauCeti.freeMod (internalEndMon adj).X).obj (𝟙_ C)).X ⟶
          ((TauCeti.freeMod (internalEndMon adj).X).obj (𝟙_ C)).X :=
        ((TauCeti.freeMod (internalEndMon adj).X).obj (𝟙_ C)).mod.smul
      let smulO : (internalEndMon adj).X ⊗ ((ostrikComparison adj).obj (m ⊙ᵣ 𝟙_ C)).X ⟶
          ((ostrikComparison adj).obj (m ⊙ᵣ 𝟙_ C)).X :=
        ((ostrikComparison adj).obj (m ⊙ᵣ 𝟙_ C)).mod.smul
      have hf : smulF ≫ uIso.hom = (internalEndMon adj).X ◁ uIso.hom ≫ smulO := by
        change ((TauCeti.freeMod (internalEndMon adj).X).obj (𝟙_ C)).mod.smul ≫ uIso.hom = _
        rw [← hhom]
        exact f.isModHom.smul_hom
      change smulO ≫ uIso.inv = (internalEndMon adj).X ◁ uIso.inv ≫ smulF
      rw [← cancel_mono uIso.hom, Category.assoc, uIso.inv_hom_id, Category.comp_id,
        Category.assoc, hf, ← Category.assoc, ← whiskerLeft_comp,
        uIso.inv_hom_id, whiskerLeft_id, Category.id_comp])
    hom_inv_id := by
      apply _root_.CategoryTheory.Mod.hom_ext
      change f.hom ≫ uIso.inv = 𝟙 _
      rw [hhom, uIso.hom_inv_id]
    inv_hom_id := by
      apply _root_.CategoryTheory.Mod.hom_ext
      change uIso.inv ≫ f.hom = 𝟙 _
      rw [hhom, uIso.inv_hom_id] }

/-- The forward morphism of `ostrikFreeComparisonAppUnitIso adj` is
`ostrikFreeComparisonApp adj (𝟙_ C)`. -/
@[simp, grind =]
theorem ostrikFreeComparisonAppUnitIso_hom (adj : actionLeft C m ⊣ ihom) :
    (ostrikFreeComparisonAppUnitIso adj).hom = ostrikFreeComparisonApp adj (𝟙_ C) := by
  apply _root_.CategoryTheory.Mod.hom_ext
  rfl

/-- At `X = 𝟙_ C`, the free-module comparison morphism `ostrikFreeComparisonApp adj (𝟙_ C)` is an
isomorphism in `Mod C (internalEndMon adj).X`. -/
instance isIso_ostrikFreeComparisonApp_unit (adj : actionLeft C m ⊣ ihom) :
    IsIso (ostrikFreeComparisonApp adj (𝟙_ C)) := by
  rw [← ostrikFreeComparisonAppUnitIso_hom]
  exact (ostrikFreeComparisonAppUnitIso adj).isIso_hom

end OstrikFreeComparison

section ExactPairingRecovery

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Under `selfRightAction` (`M = C`), the internal endomorphism unit of
`tensorLeftAdjunction X Y : actionLeft C Y ⊣ tensorLeft X` for an exact pairing `(X, Y)` equals the
coevaluation `η_ X Y`. -/
@[simp, grind =]
theorem internalEndUnit_tensorLeftAdjunction (X Y : C) [_root_.CategoryTheory.ExactPairing X Y] :
    internalEndUnit (tensorLeftAdjunction X Y : actionLeft C Y ⊣ tensorLeft X) = η_ X Y := by
  change (tensorLeftAdjunction X Y).homEquiv (𝟙_ C) Y (ρ_ Y).hom = η_ X Y
  rw [tensorLeftAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change (λ_ (𝟙_ C)).inv ≫ η_ X Y ▷ 𝟙_ C ≫ (α_ X Y (𝟙_ C)).hom ≫ X ◁ (ρ_ Y).hom = η_ X Y
  monoidal

/-- Formula for the counit of `tensorLeftAdjunction X Y` at any `Z : C`. -/
@[simp, grind =]
theorem tensorLeftAdjunction_counit_app (X Y Z : C) [_root_.CategoryTheory.ExactPairing X Y] :
    dsimp% (tensorLeftAdjunction X Y).counit.app Z =
      (α_ Y X Z).inv ≫ ε_ X Y ▷ Z ≫ (λ_ Z).hom := by
  rw [← Adjunction.homEquiv_symm_id, tensorLeftAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change Y ◁ 𝟙 (X ⊗ Z) ≫ (α_ Y X Z).inv ≫ ε_ X Y ▷ Z ≫ (λ_ Z).hom = _
  rw [whiskerLeft_id, Category.id_comp]

/-- Under `selfRightAction` (`M = C`), the internal Hom left action of
`tensorLeftAdjunction X Y : actionLeft C Y ⊣ tensorLeft X` on `Z : C` coincides with the
tautological action `(ExactPairing.endTensorModObj X Y Z).smul`. -/
theorem internalHomAct_tensorLeftAdjunction (X Y Z : C) [_root_.CategoryTheory.ExactPairing X Y] :
    internalHomAct (tensorLeftAdjunction X Y : actionLeft C Y ⊣ tensorLeft X) Z =
      (ExactPairing.endTensorModObj X Y Z).smul := by
  let adj : actionLeft C Y ⊣ tensorLeft X := tensorLeftAdjunction X Y
  apply (adj.homEquiv ((X ⊗ Y) ⊗ (X ⊗ Z)) Z).symm.injective
  have hLHS :
      (adj.homEquiv ((X ⊗ Y) ⊗ (X ⊗ Z)) Z).symm (internalHomAct adj Z) =
        (α_ Y (X ⊗ Y) (X ⊗ Z)).inv ≫
          ((α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom) ▷ (X ⊗ Z) ≫
          ((α_ Y X Z).inv ≫ ε_ X Y ▷ Z ≫ (λ_ Z).hom) := by
    have hleft :
        (adj.homEquiv ((X ⊗ Y) ⊗ (X ⊗ Z)) Z).symm (internalHomAct adj Z) =
          (αᵣ Y (X ⊗ Y) (X ⊗ Z)).hom ≫ adj.counit.app Y ⊵ᵣ (X ⊗ Z) ≫ adj.counit.app Z :=
      (adj.homEquiv ((X ⊗ Y) ⊗ (X ⊗ Z)) Z).left_inv _
    rw [hleft]
    change (α_ Y (X ⊗ Y) (X ⊗ Z)).inv ≫
        (tensorLeftAdjunction X Y).counit.app Y ▷ (X ⊗ Z) ≫
        (tensorLeftAdjunction X Y).counit.app Z = _
    rw [tensorLeftAdjunction_counit_app, tensorLeftAdjunction_counit_app]
  have hRHS :
      (adj.homEquiv ((X ⊗ Y) ⊗ (X ⊗ Z)) Z).symm (ExactPairing.endTensorModObj X Y Z).smul =
        Y ◁ ((α_ (X ⊗ Y) X Z).inv ≫ (α_ X Y X).hom ▷ Z ≫ (X ◁ ε_ X Y) ▷ Z ≫ (ρ_ X).hom ▷ Z) ≫
          (α_ Y X Z).inv ≫ ε_ X Y ▷ Z ≫ (λ_ Z).hom := by
    have heq : adj.homEquiv ((X ⊗ Y) ⊗ (X ⊗ Z)) Z =
        tensorLeftHomEquiv ((X ⊗ Y) ⊗ (X ⊗ Z)) X Y Z := by
      change (tensorLeftAdjunction X Y).homEquiv ((X ⊗ Y) ⊗ (X ⊗ Z)) Z = _
      rw [tensorLeftAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
    rw [heq, ExactPairing.endTensorModObj_smul]
    rfl
  rw [hLHS, hRHS]
  calc
    (α_ Y (X ⊗ Y) (X ⊗ Z)).inv ≫
        ((α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom) ▷ (X ⊗ Z) ≫
        ((α_ Y X Z).inv ≫ ε_ X Y ▷ Z ≫ (λ_ Z).hom)
      = 𝟙 _ ⊗≫ (ε_ X Y ▷ (Y ⊗ X) ≫ (𝟙_ C) ◁ ε_ X Y) ▷ Z ⊗≫ 𝟙 Z := by monoidal
    _ = 𝟙 _ ⊗≫ ((Y ⊗ X) ◁ ε_ X Y ≫ ε_ X Y ▷ (𝟙_ C)) ▷ Z ⊗≫ 𝟙 Z := by rw [← whisker_exchange]
    _ = Y ◁ ((α_ (X ⊗ Y) X Z).inv ≫ (α_ X Y X).hom ▷ Z ≫ (X ◁ ε_ X Y) ▷ Z ≫ (ρ_ X).hom ▷ Z) ≫
          (α_ Y X Z).inv ≫ ε_ X Y ▷ Z ≫ (λ_ Z).hom := by monoidal

/-- Under `selfRightAction` (`M = C`), the internal endomorphism multiplication of
`tensorLeftAdjunction X Y` coincides with `(ExactPairing.endMonObj X Y).mul`. -/
theorem internalEndMul_tensorLeftAdjunction (X Y : C) [_root_.CategoryTheory.ExactPairing X Y] :
    internalEndMul (tensorLeftAdjunction X Y : actionLeft C Y ⊣ tensorLeft X) =
      (ExactPairing.endMonObj X Y).mul :=
  internalHomAct_tensorLeftAdjunction X Y Y

/-- The unit of `internalEndMonObj (tensorLeftAdjunction X Y)` equals
`(ExactPairing.endMonObj X Y).one`. -/
theorem internalEndMonObj_tensorLeftAdjunction_one (X Y : C)
    [_root_.CategoryTheory.ExactPairing X Y] :
    (internalEndMonObj (tensorLeftAdjunction X Y : actionLeft C Y ⊣ tensorLeft X)).one =
      (ExactPairing.endMonObj X Y).one :=
  internalEndUnit_tensorLeftAdjunction X Y

/-- The multiplication of `internalEndMonObj (tensorLeftAdjunction X Y)` equals
`(ExactPairing.endMonObj X Y).mul`. -/
theorem internalEndMonObj_tensorLeftAdjunction_mul (X Y : C)
    [_root_.CategoryTheory.ExactPairing X Y] :
    (internalEndMonObj (tensorLeftAdjunction X Y : actionLeft C Y ⊣ tensorLeft X)).mul =
      (ExactPairing.endMonObj X Y).mul :=
  internalEndMul_tensorLeftAdjunction X Y

/-- For any exact pairing `(X, Y)` in `C`, the internal endomorphism `MonObj` induced by
`tensorLeftAdjunction X Y : actionLeft C Y ⊣ tensorLeft X` equals `ExactPairing.endMonObj X Y`. -/
theorem internalEndMonObj_tensorLeftAdjunction_eq (X Y : C)
    [_root_.CategoryTheory.ExactPairing X Y] :
    internalEndMonObj (tensorLeftAdjunction X Y : actionLeft C Y ⊣ tensorLeft X) =
      ExactPairing.endMonObj X Y :=
  MonObj.ext _ _ (internalEndMonObj_tensorLeftAdjunction_mul X Y)

/-- Canonical isomorphism in `Mon C` between `internalEndMon (tensorLeftAdjunction X Y)` and
`ExactPairing.endMon X Y`, whose underlying morphism in `C` is `𝟙 (X ⊗ Y)`. -/
def internalEndMonIsoExactPairingEndMon (X Y : C) [_root_.CategoryTheory.ExactPairing X Y] :
    internalEndMon (tensorLeftAdjunction X Y : actionLeft C Y ⊣ tensorLeft X) ≅
      ExactPairing.endMon X Y :=
  let adj : actionLeft C Y ⊣ tensorLeft X := tensorLeftAdjunction X Y
  Mon.mkIso (M := internalEndMon adj) (N := ExactPairing.endMon X Y) (Iso.refl (X ⊗ Y))
    (by
      let u1 : 𝟙_ C ⟶ X ⊗ Y := (internalEndMonObj adj).one
      let u2 : 𝟙_ C ⟶ X ⊗ Y := (ExactPairing.endMonObj X Y).one
      change u1 ≫ 𝟙 (X ⊗ Y) = u2
      rw [Category.comp_id]
      exact internalEndMonObj_tensorLeftAdjunction_one X Y)
    (by
      let m1 : (X ⊗ Y) ⊗ (X ⊗ Y) ⟶ X ⊗ Y := (internalEndMonObj adj).mul
      let m2 : (X ⊗ Y) ⊗ (X ⊗ Y) ⟶ X ⊗ Y := (ExactPairing.endMonObj X Y).mul
      change m1 ≫ 𝟙 (X ⊗ Y) = (𝟙 (X ⊗ Y) ⊗ₘ 𝟙 (X ⊗ Y)) ≫ m2
      rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
      exact internalEndMonObj_tensorLeftAdjunction_mul X Y)

/-- The underlying morphism of `(internalEndMonIsoExactPairingEndMon X Y).hom` is `𝟙 (X ⊗ Y)`. -/
@[simp, grind =]
theorem internalEndMonIsoExactPairingEndMon_hom_hom (X Y : C)
    [_root_.CategoryTheory.ExactPairing X Y] :
    (internalEndMonIsoExactPairingEndMon X Y).hom.hom = 𝟙 (X ⊗ Y) := by
  rfl

/-- The underlying morphism of `(internalEndMonIsoExactPairingEndMon X Y).inv` is `𝟙 (X ⊗ Y)`. -/
@[simp, grind =]
theorem internalEndMonIsoExactPairingEndMon_inv_hom (X Y : C)
    [_root_.CategoryTheory.ExactPairing X Y] :
    (internalEndMonIsoExactPairingEndMon X Y).inv.hom = 𝟙 (X ⊗ Y) := by
  rfl

/-- Restricting scalars along `(internalEndMonIsoExactPairingEndMon X Y).hom` identifies the Morita
tensor functor `ExactPairing.endTensorFunctor X Y` with
`ostrikComparison (tensorLeftAdjunction X Y)` via a canonical natural isomorphism with `𝟙 (X ⊗ Z)`
components. -/
def ostrikComparisonTensorLeftIso (X Y : C) [_root_.CategoryTheory.ExactPairing X Y] :
    ostrikComparison (tensorLeftAdjunction X Y : actionLeft C Y ⊣ tensorLeft X) ≅
      ExactPairing.endTensorFunctor X Y ⋙
        @_root_.CategoryTheory.Mod.comap C _ _ C _ (selfLeftAction C)
          (internalEndMon (tensorLeftAdjunction X Y : actionLeft C Y ⊣ tensorLeft X)).X
          (ExactPairing.endMon X Y).X _ _
          (internalEndMonIsoExactPairingEndMon X Y).hom.hom
          (internalEndMonIsoExactPairingEndMon X Y).hom.isMonHom_hom :=
  let adj : actionLeft C Y ⊣ tensorLeft X := tensorLeftAdjunction X Y
  let _ := ExactPairing.endMonObj X Y
  NatIso.ofComponents
    (fun Z ↦
      let s1 : (X ⊗ Y) ⊗ (X ⊗ Z) ⟶ X ⊗ Z := internalHomAct adj Z
      let s2 : (X ⊗ Y) ⊗ (X ⊗ Z) ⟶ X ⊗ Z := (ExactPairing.endTensorModObj X Y Z).smul
      have hs : s1 = s2 := internalHomAct_tensorLeftAdjunction X Y Z
      { hom := _root_.CategoryTheory.Mod.Hom.mk' (𝟙 (X ⊗ Z)) (by
          change s1 ≫ 𝟙 (X ⊗ Z) = (X ⊗ Y) ◁ 𝟙 (X ⊗ Z) ≫ (𝟙 (X ⊗ Y) ▷ (X ⊗ Z) ≫ s2)
          rw [Category.comp_id, whiskerLeft_id, Category.id_comp,
            id_whiskerRight, Category.id_comp, hs])
        inv := _root_.CategoryTheory.Mod.Hom.mk' (𝟙 (X ⊗ Z)) (by
          change (𝟙 (X ⊗ Y) ▷ (X ⊗ Z) ≫ s2) ≫ 𝟙 (X ⊗ Z) = (X ⊗ Y) ◁ 𝟙 (X ⊗ Z) ≫ s1
          rw [Category.comp_id, whiskerLeft_id, Category.id_comp,
            id_whiskerRight, Category.id_comp, hs])
        hom_inv_id := by ext; exact Category.comp_id (𝟙 (X ⊗ Z))
        inv_hom_id := by ext; exact Category.comp_id (𝟙 (X ⊗ Z)) })
    (fun {Z W} g ↦ by
      ext
      change (X ◁ g) ≫ 𝟙 (X ⊗ W) = 𝟙 (X ⊗ Z) ≫ (X ◁ g)
      rw [Category.comp_id, Category.id_comp])

/-- The underlying morphism of `(ostrikComparisonTensorLeftIso X Y).hom.app Z` is `𝟙 (X ⊗ Z)`. -/
@[simp, grind =]
theorem ostrikComparisonTensorLeftIso_hom_app_hom (X Y Z : C)
    [_root_.CategoryTheory.ExactPairing X Y] :
    ((ostrikComparisonTensorLeftIso X Y).hom.app Z).hom = 𝟙 (X ⊗ Z) := by
  rfl

/-- The underlying morphism of `(ostrikComparisonTensorLeftIso X Y).inv.app Z` is `𝟙 (X ⊗ Z)`. -/
@[simp, grind =]
theorem ostrikComparisonTensorLeftIso_inv_app_hom (X Y Z : C)
    [_root_.CategoryTheory.ExactPairing X Y] :
    ((ostrikComparisonTensorLeftIso X Y).inv.app Z).hom = 𝟙 (X ⊗ Z) := by
  rfl

/-- Whenever `ε_ X Y : Y ⊗ X ⟶ 𝟙_ C` is a split epimorphism, Ostrik's comparison functor
`ostrikComparison (tensorLeftAdjunction X Y)` is fully faithful. -/
noncomputable def ostrikComparisonTensorLeftFullyFaithful (X Y : C)
    [_root_.CategoryTheory.ExactPairing X Y] [IsSplitEpi (ε_ X Y)] :
    (ostrikComparison
      (tensorLeftAdjunction X Y : actionLeft C Y ⊣ tensorLeft X)).FullyFaithful := by
  let adj : actionLeft C Y ⊣ tensorLeft X := tensorLeftAdjunction X Y
  let eMon := internalEndMonIsoExactPairingEndMon X Y
  let eIso : (internalEndMon adj).X ≅ (ExactPairing.endMon X Y).X :=
    { hom := eMon.hom.hom
      inv := eMon.inv.hom
      hom_inv_id := by rw [← Mon.comp_hom', eMon.hom_inv_id, Mon.id_hom']
      inv_hom_id := by rw [← Mon.comp_hom', eMon.inv_hom_id, Mon.id_hom'] }
  have he : IsMonHom eIso.hom := eMon.hom.isMonHom_hom
  have ffComap :
      (@_root_.CategoryTheory.Mod.comap C _ _ C _ (selfLeftAction C)
        (internalEndMon adj).X (ExactPairing.endMon X Y).X _ _ eMon.hom.hom he).FullyFaithful :=
    (@_root_.CategoryTheory.Mod.comapEquivalence C _ _ C _ (selfLeftAction C)
      (internalEndMon adj).X (ExactPairing.endMon X Y).X _ _ eIso he).fullyFaithfulFunctor
  let _ := ExactPairing.endMonObj X Y
  exact Functor.FullyFaithful.ofIso
    ((ExactPairing.endTensorFunctorFullyFaithful X Y).comp ffComap)
    (ostrikComparisonTensorLeftIso X Y).symm

/-- Whenever `ε_ X Y` is a split epimorphism, `ostrikComparison (tensorLeftAdjunction X Y)` is
full. -/
theorem ostrikComparison_tensorLeftAdjunction_full (X Y : C)
    [_root_.CategoryTheory.ExactPairing X Y] [IsSplitEpi (ε_ X Y)] :
    (ostrikComparison (tensorLeftAdjunction X Y : actionLeft C Y ⊣ tensorLeft X)).Full :=
  (ostrikComparisonTensorLeftFullyFaithful X Y).full

/-- Whenever `ε_ X Y` is a split epimorphism, `ostrikComparison (tensorLeftAdjunction X Y)` is
faithful. -/
theorem ostrikComparison_tensorLeftAdjunction_faithful (X Y : C)
    [_root_.CategoryTheory.ExactPairing X Y] [IsSplitEpi (ε_ X Y)] :
    (ostrikComparison (tensorLeftAdjunction X Y : actionLeft C Y ⊣ tensorLeft X)).Faithful :=
  (ostrikComparisonTensorLeftFullyFaithful X Y).faithful

end ExactPairingRecovery

section SeparationWitnesses

/-- Conjugation `s.hom ⊗ₘ rightAdjointMate s.inv` on `X ⊗ Xᘁ` by any automorphism `s : X ≅ X` of a
right-dualizable object is a monoid morphism of `ExactPairing.endMonObj X (Xᘁ)`. -/
theorem isMonHom_conj_rightDual {C : Type*} [Category* C] [MonoidalCategory C]
    {X : C} [HasRightDual X] (s : X ≅ X) :
    let _ := ExactPairing.endMonObj X (Xᘁ)
    IsMonHom (s.hom ⊗ₘ rightAdjointMate s.inv : X ⊗ Xᘁ ⟶ X ⊗ Xᘁ) := by
  let _ := ExactPairing.endMonObj X (Xᘁ)
  let smate : Xᘁ ⟶ Xᘁ := rightAdjointMate s.inv
  refine ⟨?_, ?_⟩
  · change η_ X (Xᘁ) ≫ (s.hom ⊗ₘ smate) = η_ X (Xᘁ)
    dsimp only [smate]
    rw [tensorHom_def, ← Category.assoc, ← coevaluation_comp_rightAdjointMate s.hom,
      Category.assoc, ← whiskerLeft_comp, ← comp_rightAdjointMate,
      s.inv_hom_id, rightAdjointMate_id, whiskerLeft_id, Category.comp_id]
  · change (ExactPairing.endMonObj X (Xᘁ)).mul ≫ (s.hom ⊗ₘ smate) =
      ((s.hom ⊗ₘ smate) ⊗ₘ (s.hom ⊗ₘ smate)) ≫ (ExactPairing.endMonObj X (Xᘁ)).mul
    have hmid : (smate ⊗ₘ s.hom) ≫ ε_ X (Xᘁ) = ε_ X (Xᘁ) := by
      dsimp only [smate]
      rw [tensorHom_def'_assoc, rightAdjointMate_comp_evaluation,
        ← whiskerLeft_comp_assoc, s.hom_inv_id,
        whiskerLeft_id, Category.id_comp]
    have htail :
        (X ◁ ε_ X (Xᘁ)) ▷ (Xᘁ) ≫ (ρ_ X).hom ▷ (Xᘁ) ≫ (s.hom ⊗ₘ smate) =
          (s.hom ▷ (Xᘁ ⊗ X)) ▷ (Xᘁ) ≫ (X ◁ ε_ X (Xᘁ)) ▷ (Xᘁ) ≫
            (X ⊗ 𝟙_ C) ◁ smate ≫ (ρ_ X).hom ▷ (Xᘁ) := by
      rw [tensorHom_def, ← comp_whiskerRight_assoc (ρ_ X).hom, ← rightUnitor_naturality,
        comp_whiskerRight_assoc, ← comp_whiskerRight_assoc (X ◁ ε_ X (Xᘁ)),
        whisker_exchange, comp_whiskerRight_assoc, whisker_exchange]
    have hhead :
        ((s.hom ⊗ₘ smate) ⊗ₘ (s.hom ⊗ₘ smate)) ≫
            ((α_ (X ⊗ Xᘁ) X (Xᘁ)).inv ≫ (α_ X (Xᘁ) X).hom ▷ (Xᘁ)) =
          (α_ (X ⊗ Xᘁ) X (Xᘁ)).inv ≫ (α_ X (Xᘁ) X).hom ▷ (Xᘁ) ≫
            (s.hom ▷ (Xᘁ ⊗ X)) ▷ (Xᘁ) ≫ (X ◁ (smate ⊗ₘ s.hom)) ▷ (Xᘁ) ≫
            (X ⊗ (Xᘁ ⊗ X)) ◁ smate := by
      rw [tensorHom_def, tensorHom_def, tensorHom_def]
      monoidal
    have hcomm :
        (X ◁ (smate ⊗ₘ s.hom)) ▷ (Xᘁ) ≫ (X ⊗ (Xᘁ ⊗ X)) ◁ smate ≫
            (X ◁ ε_ X (Xᘁ)) ▷ (Xᘁ) ≫ (ρ_ X).hom ▷ (Xᘁ) =
          (X ◁ ε_ X (Xᘁ)) ▷ (Xᘁ) ≫ (X ⊗ 𝟙_ C) ◁ smate ≫ (ρ_ X).hom ▷ (Xᘁ) := by
      have hex := whisker_exchange (X ◁ ε_ X (Xᘁ)) smate
      have hwhisk :
          (X ◁ (smate ⊗ₘ s.hom)) ▷ (Xᘁ) ≫ (X ◁ ε_ X (Xᘁ)) ▷ (Xᘁ) =
            (X ◁ ε_ X (Xᘁ)) ▷ (Xᘁ) := by
        rw [← comp_whiskerRight, ← whiskerLeft_comp, hmid]
      rw [reassoc_of% hex, reassoc_of% hwhisk]
    rw [ExactPairing.endMonObj_mul]
    simp only [Category.assoc]
    rw [htail]
    symm
    rw [reassoc_of% hhead, hcomm]

/-- Positive `[Nontrivial]` carrier witness in `FGModuleCat ℚ`: for
`V = FGModuleCat.of ℚ (ℚ × ℚ)` paired with its right dual `Vᘁ`, the underlying module of
`internalEndMon` is nontrivial. -/
theorem nontrivial_internalEndMon_carrier_ratProd_fgModuleCat :
    Nontrivial
      ↥(internalEndMon
        (tensorLeftAdjunction (FGModuleCat.of ℚ (ℚ × ℚ)) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ) :
          actionLeft (FGModuleCat ℚ) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ) ⊣
            tensorLeft (FGModuleCat.of ℚ (ℚ × ℚ)))).X :=
  nontrivial_pivotalEnd_ratProd_fgModuleCat

/-- Positive `[Nontrivial]` algebra-endomorphism witness in `FGModuleCat ℚ`: on
`V = FGModuleCat.of ℚ (ℚ × ℚ)` paired with `Vᘁ`, the internal endomorphism monoid
`internalEndMon (tensorLeftAdjunction V Vᘁ)` has a nontrivial monoid of algebra endomorphisms
`End (internalEndMon ...)` (witnessed by conjugation by coordinate swap `(1, 0) ↔ (0, 1)` vs.
`1`). -/
theorem nontrivial_end_internalEndMon_ratProd_fgModuleCat :
    Nontrivial
      (End (internalEndMon
        (tensorLeftAdjunction (FGModuleCat.of ℚ (ℚ × ℚ)) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ) :
          actionLeft (FGModuleCat ℚ) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ) ⊣
            tensorLeft (FGModuleCat.of ℚ (ℚ × ℚ))))) := by
  let V : FGModuleCat ℚ := FGModuleCat.of ℚ (ℚ × ℚ)
  let swapLin : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) := (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap
  let s : V ≅ V :=
    { hom := FGModuleCat.ofHom swapLin
      inv := FGModuleCat.ofHom swapLin
      hom_inv_id := by apply FGModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨a, b⟩; rfl
      inv_hom_id := by apply FGModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨a, b⟩; rfl }
  let _ := ExactPairing.endMonObj V (Vᘁ)
  let φ : V ⊗ Vᘁ ⟶ V ⊗ Vᘁ := s.hom ⊗ₘ rightAdjointMate s.inv
  have hφ : IsMonHom φ := isMonHom_conj_rightDual s
  let φMon : ExactPairing.endMon V (Vᘁ) ⟶ ExactPairing.endMon V (Vᘁ) :=
    Mon.Hom.mk' φ hφ.one_hom hφ.mul_hom
  let eMon := internalEndMonIsoExactPairingEndMon V (Vᘁ)
  let MEnd := internalEndMon
      (tensorLeftAdjunction V (Vᘁ) : actionLeft (FGModuleCat ℚ) (Vᘁ) ⊣ tensorLeft V)
  let ψEnd : End MEnd := End.of (eMon.hom ≫ φMon ≫ eMon.inv)
  refine ⟨1, ψEnd, fun heq ↦ ?_⟩
  have hhom : 𝟙 (V ⊗ Vᘁ) = φ := by
    have h1 := congrArg (fun k : End MEnd ↦ k.asHom.hom) heq
    have h1L : (1 : End MEnd).asHom.hom = 𝟙 (V ⊗ Vᘁ) := rfl
    have h1R : ψEnd.asHom.hom = 𝟙 (V ⊗ Vᘁ) ≫ φ ≫ 𝟙 (V ⊗ Vᘁ) := rfl
    rw [h1L, h1R, Category.id_comp, Category.comp_id] at h1
    exact h1
  let π₁ : Module.Dual ℚ ↥V := LinearMap.fst ℚ ℚ ℚ
  let idMap : ↥(V ⊗ Vᘁ) →ₗ[ℚ] ↥(V ⊗ Vᘁ) := (𝟙 (V ⊗ Vᘁ) : V ⊗ Vᘁ ⟶ V ⊗ Vᘁ).hom.hom
  let φMap : ↥(V ⊗ Vᘁ) →ₗ[ℚ] ↥(V ⊗ Vᘁ) := φ.hom.hom
  let t₀ : TensorProduct ℚ ↥V ↥(Vᘁ) := ((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] π₁
  have hval : idMap t₀ = φMap t₀ :=
    LinearMap.congr_fun (congrArg (fun k : V ⊗ Vᘁ ⟶ V ⊗ Vᘁ ↦ k.hom.hom) hhom) t₀
  let proj₁ : ↥(Vᘁ) →ₗ[ℚ] ℚ :=
    { toFun := fun f : Module.Dual ℚ (ℚ × ℚ) ↦ f (1, 0), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  let evalTensor : TensorProduct ℚ ↥V ↥(Vᘁ) →ₗ[ℚ] ℚ :=
    TensorProduct.lift
      { toFun := fun v : ℚ × ℚ ↦ v.1 • proj₁
        map_add' := fun u v ↦ by ext f; exact add_mul u.1 v.1 (proj₁ f)
        map_smul' := fun c v ↦ by ext f; exact mul_assoc c v.1 (proj₁ f) }
  have heval : evalTensor (idMap t₀) = evalTensor (φMap t₀) := congrArg evalTensor hval
  have hid : idMap t₀ = t₀ := rfl
  have hL : evalTensor t₀ = 1 := by
    change (1 : ℚ) * (LinearMap.fst ℚ ℚ ℚ) (1, 0) = 1
    simp
  have hR : evalTensor (φMap t₀) = 0 := by
    have htmul : φMap t₀ =
        (s.hom.hom.hom ((1 : ℚ), (0 : ℚ))) ⊗ₜ[ℚ] ((rightAdjointMate s.inv).hom.hom π₁) := rfl
    rw [htmul]
    change (swapLin (1, 0)).1 * proj₁ ((rightAdjointMate s.inv).hom.hom π₁) = 0
    have hs1 : (swapLin (1, 0)).1 = 0 := rfl
    rw [hs1, zero_mul]
  rw [hid, hL, hR] at heval
  exact one_ne_zero heval

/-- Positive fullness witness in `FGModuleCat ℚ`: Ostrik's comparison functor associated to
`FGModuleCat.of ℚ (ℚ × ℚ)` paired with its right dual is full. -/
theorem full_ostrikComparison_ratProd_fgModuleCat :
    (ostrikComparison
      (tensorLeftAdjunction (FGModuleCat.of ℚ (ℚ × ℚ)) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ) :
        actionLeft (FGModuleCat ℚ) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ) ⊣
          tensorLeft (FGModuleCat.of ℚ (ℚ × ℚ)))).Full := by
  have : IsSplitEpi (ε_ (FGModuleCat.of ℚ (ℚ × ℚ)) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)) :=
    isSplitEpi_evaluation_ratProd_fgModuleCat
  exact ostrikComparison_tensorLeftAdjunction_full
    (FGModuleCat.of ℚ (ℚ × ℚ)) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)

/-- Positive faithfulness witness in `FGModuleCat ℚ`: Ostrik's comparison functor associated to
`FGModuleCat.of ℚ (ℚ × ℚ)` paired with its right dual is faithful. -/
theorem faithful_ostrikComparison_ratProd_fgModuleCat :
    (ostrikComparison
      (tensorLeftAdjunction (FGModuleCat.of ℚ (ℚ × ℚ)) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ) :
        actionLeft (FGModuleCat ℚ) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ) ⊣
          tensorLeft (FGModuleCat.of ℚ (ℚ × ℚ)))).Faithful := by
  have : IsSplitEpi (ε_ (FGModuleCat.of ℚ (ℚ × ℚ)) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)) :=
    isSplitEpi_evaluation_ratProd_fgModuleCat
  exact ostrikComparison_tensorLeftAdjunction_faithful
    (FGModuleCat.of ℚ (ℚ × ℚ)) ((FGModuleCat.of ℚ (ℚ × ℚ))ᘁ)

/-- Negative faithfulness witness in `FGModuleCat ℚ`: on `(0 : FGModuleCat ℚ)` (`exactPairingZero`),
Ostrik's comparison functor is not faithful, collapsing `0` and `𝟙 (𝟙_ (FGModuleCat ℚ))`. -/
theorem not_faithful_ostrikComparison_zero_fgModuleCat_rat :
    ¬ (ostrikComparison
      (tensorLeftAdjunction (0 : FGModuleCat ℚ) (0 : FGModuleCat ℚ) :
        actionLeft (FGModuleCat ℚ) (0 : FGModuleCat ℚ) ⊣
          tensorLeft (0 : FGModuleCat ℚ))).Faithful := by
  intro hF
  let adj0 : actionLeft (FGModuleCat ℚ) (0 : FGModuleCat ℚ) ⊣ tensorLeft (0 : FGModuleCat ℚ) :=
    tensorLeftAdjunction (0 : FGModuleCat ℚ) (0 : FGModuleCat ℚ)
  have h0id : 𝟙 (0 : FGModuleCat ℚ) = 0 := (isZero_zero (FGModuleCat ℚ)).eq_of_src _ _
  have hmap :
      (ostrikComparison adj0).map (0 : 𝟙_ (FGModuleCat ℚ) ⟶ 𝟙_ (FGModuleCat ℚ)) =
        (ostrikComparison adj0).map (𝟙 (𝟙_ (FGModuleCat ℚ))) := by
    apply _root_.CategoryTheory.Mod.hom_ext
    change (0 : FGModuleCat ℚ) ◁ (0 : 𝟙_ (FGModuleCat ℚ) ⟶ 𝟙_ (FGModuleCat ℚ)) =
      (0 : FGModuleCat ℚ) ◁ 𝟙 (𝟙_ (FGModuleCat ℚ))
    rw [← id_tensorHom (0 : FGModuleCat ℚ), ← id_tensorHom (0 : FGModuleCat ℚ),
      h0id, MonoidalPreadditive.zero_tensor, MonoidalPreadditive.zero_tensor]
  have heq : (0 : 𝟙_ (FGModuleCat ℚ) ⟶ 𝟙_ (FGModuleCat ℚ)) = 𝟙 (𝟙_ (FGModuleCat ℚ)) :=
    hF.map_injective hmap
  obtain ⟨f, g, hfg⟩ := nontrivial_end_unit_fgModuleCat_rat
  exact hfg (by rw [← Category.comp_id f, ← Category.comp_id g, ← heq, comp_zero, comp_zero])

end SeparationWitnesses

end PaperLib.CategoryTheory.MonoidalCategory.MonoidalRightAction
