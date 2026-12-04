module

public import PaperLib.CategoryTheory.Monad.Idempotent.Basic
public import PaperLib.CategoryTheory.Monad.Idempotent.ClosureOperator
public import PaperLib.CategoryTheory.Monad.Idempotent.Comonad
public import Mathlib.Tactic.TFAE
public import PaperLib.CategoryTheory.Monoidal.Idempotent
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.CategoryTheory.Monoidal.Mod.Tensor
public import TauCeti.CategoryTheory.Monoidal.Mon

/-!
# Idempotent Monoid Objects, Solid Modules, and Monoidal Localization

Building directly on `PaperLib.CategoryTheory.Monoidal.Idempotent`
(`CategoryTheory.IsIdempotentMonObj`, `CategoryTheory.isIdempotentMonObj_iff`,
`CategoryTheory.IsIdempotentMonObj.of_iso`, `CategoryTheory.MonObj.mon_hom_eq`,
`CategoryTheory.IsIdempotentMonObj.instIsCommMonObj`, `CategoryTheory.MonObj.IsLeftLocal`,
`CategoryTheory.instIsModHomOfIdempotent`, `CategoryTheory.Mod.fullyFaithfulForgetOfIdempotent`,
`CategoryTheory.Mod.equivLeftLocalSubcategory`) and
`PaperLib.CategoryTheory.Monad.Idempotent` (`CategoryTheory.Monad.IsIdempotent`), this module
develops the free-module monad bridge, scalar restriction, balanced tensor collapse, strong
monoidality of free localization, and multiplicative localization witnesses for idempotent monoid
objects in an arbitrary monoidal category `C`:

1. **Five-way characterization and free-module monad bridge**:
   `CategoryTheory.MonObj.isIdempotentMonObj_iff_freeModMonad_isIdempotent` and
   `CategoryTheory.MonObj.isIdempotentMonObj_tfae`, connecting `IsIdempotentMonObj A` with
   left/right unit insertions (`TauCeti.freeModι A A`, `MonObj.rightUnitι A`), their coincidence,
   and idempotence of the free-module monad `(TauCeti.freeModAdjunction A).toMonad`, together with
   `MonObj.mulIso` and epimorphicity `IsIdempotentMonObj.epi_one` in `Mon C`.
2. **Solid modules, reflectivity, and scalar restriction**:
   `ModObj.ofIsIsoFreeModι`, `ModObj.nonempty_iff_isIso_freeModι`,
   `ModObj.isLeftLocal_iff_freeModMonad_isLocalObj`, reflectivity of `Mod.forget A`
   (`Mod.instReflectiveForgetOfIsIdempotent`), and full faithfulness of scalar restriction
   `Mod.comap f` along any monoid morphism `f : A ⟶ B` into an idempotent monoid object
   (`Mod.fullyFaithfulComapOfIsIdempotent`).
3. **Balanced tensor collapse and strong monoidality of free localization**:
   `Mod.isIso_tensorπ`, `Mod.tensorπIso`, `Mod.freeModCoreMonoidal`, and
   `Mod.instMonoidalFreeMod` showing `M.X ⊗ N.X ≅ (M ⊗ N).X` and strong monoidality of
   `TauCeti.freeMod A : C ⥤ Mod C A` in braided monoidal categories with tensor-preserving
   coequalizers.
4. **Localization and polynomial separating witnesses in `ModuleCat R`**:
   `MonObj.isIdempotent_moduleCat_of_isLocalization`, `MonObj.isIdempotent_moduleCat_localization`,
   `MonObj.isIdempotent_moduleCat_rat`, and `MonObj.not_isIdempotent_moduleCat_polynomial`.

## Main declarations

- `CategoryTheory.MonObj.isIdempotentMonObj_iff_of_iso`,
  `CategoryTheory.Mon.isIdempotentMonObj_of_iso`,
  `CategoryTheory.Mon.isIdempotentMonObj_iff_of_iso`, `CategoryTheory.MonObj.rightUnitι`,
  `CategoryTheory.MonObj.isIdempotentMonObj_iff_freeModMonad_isIdempotent`,
  `CategoryTheory.MonObj.isIdempotentMonObj_tfae`, `CategoryTheory.MonObj.mulIso`,
  `CategoryTheory.IsIdempotentMonObj.epi_one`.
- `CategoryTheory.ModObj.ofIsIsoFreeModι`, `CategoryTheory.ModObj.nonempty_iff_isIso_freeModι`,
  `CategoryTheory.ModObj.isLeftLocal_iff_freeModMonad_isLocalObj`,
  `CategoryTheory.Mod.instReflectiveForgetOfIsIdempotent`,
  `CategoryTheory.Mod.fullyFaithfulComapOfIsIdempotent`.
- `CategoryTheory.Mod.isIso_tensorπ`, `CategoryTheory.Mod.tensorπIso`,
  `CategoryTheory.Mod.freeModCoreMonoidal`, `CategoryTheory.Mod.instMonoidalFreeMod`.
- `CategoryTheory.MonObj.isIdempotent_moduleCat_of_isLocalization`,
  `CategoryTheory.MonObj.isIdempotent_moduleCat_localization`,
  `CategoryTheory.MonObj.isIdempotent_moduleCat_rat`,
  `CategoryTheory.MonObj.not_isIdempotent_moduleCat_polynomial`.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory MonObj BraidedCategory Limits

/-! ### Idempotent monoid objects and transport across monoid isomorphisms -/

section IdempotentMonoid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Invariance of `IsIdempotentMonObj` across an isomorphism `e : A ≅ B` of monoid objects. -/
theorem MonObj.isIdempotentMonObj_iff_of_iso {A B : C} [MonObj A] [MonObj B]
    (e : A ≅ B) [IsMonHom e.hom] :
    IsIdempotentMonObj A ↔ IsIdempotentMonObj B :=
  ⟨fun _ ↦ IsIdempotentMonObj.of_iso e, fun _ ↦
    have : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
    IsIdempotentMonObj.of_iso e.symm⟩

/-- Transport of `IsIdempotentMonObj` along an isomorphism `e : A ≅ B` in `Mon C`. -/
theorem Mon.isIdempotentMonObj_of_iso {A B : Mon C} (e : A ≅ B) [IsIdempotentMonObj A.X] :
    IsIdempotentMonObj B.X := by
  let eX : A.X ≅ B.X := (Mon.forget C).mapIso e
  have : IsMonHom eX.hom := e.hom.isMonHom_hom
  exact IsIdempotentMonObj.of_iso eX

/-- Invariance of `IsIdempotentMonObj` across an isomorphism `e : A ≅ B` in `Mon C`. -/
theorem Mon.isIdempotentMonObj_iff_of_iso {A B : Mon C} (e : A ≅ B) :
    IsIdempotentMonObj A.X ↔ IsIdempotentMonObj B.X :=
  ⟨fun _ ↦ Mon.isIdempotentMonObj_of_iso e, fun _ ↦ Mon.isIdempotentMonObj_of_iso e.symm⟩

/-! ### Five-way characterization, free-module monad bridge, and epimorphic rigidity -/

/-- The right-unit insertion `ι_R := (ρ_ A).inv ≫ A ◁ η[A] : A ⟶ A ⊗ A` of a monoid object `A`.
Its left counterpart `ι_L = (λ_ A).inv ≫ η[A] ▷ A` is `TauCeti.freeModι A A`. -/
def MonObj.rightUnitι (A : C) [MonObj A] : A ⟶ A ⊗ A :=
  (ρ_ A).inv ≫ A ◁ η[A]

/-- Explicit formula for `MonObj.rightUnitι`. -/
theorem MonObj.rightUnitι_def (A : C) [MonObj A] :
    MonObj.rightUnitι A = (ρ_ A).inv ≫ A ◁ η[A] := rfl

/-- Right unitality of `A` expressed via `MonObj.rightUnitι`: `rightUnitι A ≫ μ[A] = 𝟙 A`. -/
@[reassoc (attr := simp), grind =]
theorem MonObj.rightUnitι_mul (A : C) [MonObj A] :
    MonObj.rightUnitι A ≫ μ[A] = 𝟙 A := by
  rw [MonObj.rightUnitι_def, Category.assoc, MonObj.mul_one, Iso.inv_hom_id]

/-- Left unitality of `A` expressed via `TauCeti.freeModι`: `freeModι A A ≫ μ[A] = 𝟙 A`. -/
@[reassoc (attr := simp), grind =]
theorem MonObj.freeModι_mul (A : C) [MonObj A] :
    TauCeti.freeModι A A ≫ μ[A] = 𝟙 A := by
  rw [TauCeti.freeModι_def, Category.assoc, MonObj.one_mul, Iso.inv_hom_id]

/-- Whiskering the unit on the right `η[A] ▷ A : 𝟙_ C ⊗ A ⟶ A ⊗ A` is an isomorphism if and only
if the left-unit insertion `TauCeti.freeModι A A : A ⟶ A ⊗ A` is an isomorphism. -/
theorem MonObj.isIso_whiskerRight_one_iff (A : C) [MonObj A] :
    IsIso (η[A] ▷ A) ↔ IsIso (TauCeti.freeModι A A) := by
  rw [TauCeti.freeModι_def, isIso_comp_left_iff]

/-- Whiskering the unit on the left `A ◁ η[A] : A ⊗ 𝟙_ C ⟶ A ⊗ A` is an isomorphism if and only
if the right-unit insertion `MonObj.rightUnitι A : A ⟶ A ⊗ A` is an isomorphism. -/
theorem MonObj.isIso_whiskerLeft_one_iff (A : C) [MonObj A] :
    IsIso (A ◁ η[A]) ↔ IsIso (MonObj.rightUnitι A) := by
  rw [MonObj.rightUnitι_def, isIso_comp_left_iff]

private lemma mul_comp_freeModι_eq_id_of_eq (A : C) [MonObj A]
    (h : TauCeti.freeModι A A = MonObj.rightUnitι A) :
    μ[A] ≫ TauCeti.freeModι A A = 𝟙 (A ⊗ A) := by
  have h1 : μ[A] ≫ TauCeti.freeModι A A =
      TauCeti.freeModι A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
    calc
      μ[A] ≫ TauCeti.freeModι A A
        = TauCeti.freeModι A (A ⊗ A) ≫ A ◁ μ[A] := TauCeti.freeModι_naturality A μ[A]
      _ = (TauCeti.freeModι A (A ⊗ A) ≫ (α_ A A A).inv) ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
            rw [Category.assoc, Iso.inv_hom_id_assoc]
      _ = TauCeti.freeModι A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by rw [TauCeti.freeModι_tensor]
  have htri : (ρ_ A).inv ▷ A ≫ (α_ A (𝟙_ C) A).hom = A ◁ (λ_ A).inv := by monoidal
  rw [h1, h, MonObj.rightUnitι_def, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    reassoc_of% htri, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← TauCeti.freeModι_def,
    MonObj.freeModι_mul, whiskerLeft_id]

/-- Explicit component formula for the multiplication natural transformation of the free-module
monad `(TauCeti.freeModAdjunction A).toMonad` on `C`: at `X : C`, its underlying morphism
`A ⊗ (A ⊗ X) ⟶ A ⊗ X` is `(α_ A A X).inv ≫ μ[A] ▷ X`. -/
theorem MonObj.freeModAdjunction_toMonad_μ_app (A X : C) [MonObj A] :
    (Mod.forget (D := C) A).map
        ((TauCeti.freeModAdjunction A).counit.app ((TauCeti.freeMod A).obj X)) =
      (α_ A A X).inv ≫ μ[A] ▷ X := by
  have hc := congrArg Mod.Hom.hom
    (TauCeti.freeModAdjunction_counit_app A ((TauCeti.freeMod A).obj X))
  have hd := TauCeti.freeModDesc_hom A ((TauCeti.freeMod A).obj X) (𝟙 (A ⊗ X))
  have hs := TauCeti.freeMod_smul A X
  exact hc.trans (hd.trans (by rw [whiskerLeft_id, Category.id_comp]; exact hs))

/-- A monoid object `A` in `C` is idempotent if and only if its free-module monad
`(TauCeti.freeModAdjunction A).toMonad` on `C` is an idempotent monad. -/
theorem MonObj.isIdempotentMonObj_iff_freeModMonad_isIdempotent (A : C) [MonObj A] :
    IsIdempotentMonObj A ↔ (TauCeti.freeModAdjunction A).toMonad.IsIdempotent := by
  have hμIso : ∀ X : C,
      IsIso ((TauCeti.freeModAdjunction A).toMonad.μ.app X) ↔
        @IsIso C _ (A ⊗ (A ⊗ X)) (A ⊗ X) ((α_ A A X).inv ≫ μ[A] ▷ X) := fun X ↦ by
    change IsIso ((Mod.forget (D := C) A).map
      ((TauCeti.freeModAdjunction A).counit.app ((TauCeti.freeMod A).obj X))) ↔ _
    rw [MonObj.freeModAdjunction_toMonad_μ_app]
    exact ⟨fun ⟨g, h1, h2⟩ ↦ ⟨g, h1, h2⟩, fun ⟨g, h1, h2⟩ ↦ ⟨g, h1, h2⟩⟩
  rw [Monad.isIdempotent_iff_forall_isIso_μ_app]
  refine ⟨fun _ X ↦ (hμIso X).mpr inferInstance, fun h ↦ ?_⟩
  have hI : IsIso ((α_ A A (𝟙_ C)).inv ≫ μ[A] ▷ (𝟙_ C)) := (hμIso (𝟙_ C)).mp (h (𝟙_ C))
  rw [isIso_comp_left_iff] at hI
  have hμ : μ[A] = (ρ_ (A ⊗ A)).inv ≫ μ[A] ▷ (𝟙_ C) ≫ (ρ_ A).hom := by
    rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [isIdempotentMonObj_iff, hμ]
  infer_instance

/-- Five-way equivalence characterizing idempotent monoid objects `A` in a monoidal category `C`:
1. `IsIdempotentMonObj A` (`μ[A] : A ⊗ A ⟶ A` is an isomorphism);
2. the left-unit insertion `TauCeti.freeModι A A : A ⟶ A ⊗ A` is an isomorphism;
3. the right-unit insertion `MonObj.rightUnitι A : A ⟶ A ⊗ A` is an isomorphism;
4. the left-unit and right-unit insertions coincide (`TauCeti.freeModι A A = MonObj.rightUnitι A`);
5. the free-module monad `(TauCeti.freeModAdjunction A).toMonad` is an idempotent monad. -/
theorem MonObj.isIdempotentMonObj_tfae (A : C) [MonObj A] :
    List.TFAE [IsIdempotentMonObj A, IsIso (TauCeti.freeModι A A), IsIso (MonObj.rightUnitι A),
      TauCeti.freeModι A A = MonObj.rightUnitι A,
      (TauCeti.freeModAdjunction A).toMonad.IsIdempotent] := by
  tfae_have 1 → 2 := fun _ ↦ (MonObj.isIso_whiskerRight_one_iff A).mp inferInstance
  tfae_have 2 → 1 := fun _ ↦ by
    have : IsIso (TauCeti.freeModι A A ≫ μ[A]) := by rw [MonObj.freeModι_mul]; infer_instance
    exact ⟨IsIso.of_isIso_comp_left (TauCeti.freeModι A A) μ[A]⟩
  tfae_have 1 → 3 := fun _ ↦ (MonObj.isIso_whiskerLeft_one_iff A).mp inferInstance
  tfae_have 3 → 1 := fun _ ↦ by
    have : IsIso (MonObj.rightUnitι A ≫ μ[A]) := by rw [MonObj.rightUnitι_mul]; infer_instance
    exact ⟨IsIso.of_isIso_comp_left (MonObj.rightUnitι A) μ[A]⟩
  tfae_have 1 → 4 := fun _ ↦ by
    rw [TauCeti.freeModι_def, MonObj.rightUnitι_def]
    exact MonObj.leftUnitor_inv_one_whiskerRight_eq A
  tfae_have 4 → 1 := fun h ↦
    ⟨⟨⟨TauCeti.freeModι A A, mul_comp_freeModι_eq_id_of_eq A h, MonObj.freeModι_mul A⟩⟩⟩
  tfae_have 1 ↔ 5 := MonObj.isIdempotentMonObj_iff_freeModMonad_isIdempotent A
  tfae_finish

/-- For an idempotent monoid object `A`, the left-unit and right-unit insertions `A ⟶ A ⊗ A`
coincide. -/
theorem MonObj.freeModι_eq_rightUnitι (A : C) [MonObj A] [IsIdempotentMonObj A] :
    TauCeti.freeModι A A = MonObj.rightUnitι A := by
  rw [TauCeti.freeModι_def, MonObj.rightUnitι_def]
  exact MonObj.leftUnitor_inv_one_whiskerRight_eq A

/-- The categorical inverse `inv μ[A]` of multiplication on an idempotent monoid object `A` equals
`TauCeti.freeModι A A`. -/
@[simp, grind =]
theorem MonObj.inv_mul_eq_freeModι (A : C) [MonObj A] [IsIdempotentMonObj A] :
    inv μ[A] = TauCeti.freeModι A A := by
  rw [TauCeti.freeModι_def]
  exact (MonObj.leftUnitor_inv_one_whiskerRight A).symm

/-- The categorical inverse `inv μ[A]` of multiplication on an idempotent monoid object `A` also
equals `MonObj.rightUnitι A`. -/
theorem MonObj.inv_mul_eq_rightUnitι (A : C) [MonObj A] [IsIdempotentMonObj A] :
    inv μ[A] = MonObj.rightUnitι A :=
  (MonObj.rightUnitor_inv_whiskerLeft_one A).symm

/-- For an idempotent monoid object `A`, `μ[A] ≫ TauCeti.freeModι A A = 𝟙 (A ⊗ A)`. -/
@[reassoc, grind =]
theorem MonObj.mul_freeModι (A : C) [MonObj A] [IsIdempotentMonObj A] :
    μ[A] ≫ TauCeti.freeModι A A = 𝟙 (A ⊗ A) := by
  rw [← MonObj.inv_mul_eq_freeModι, IsIso.hom_inv_id]

/-- For an idempotent monoid object `A`, `μ[A] ≫ MonObj.rightUnitι A = 𝟙 (A ⊗ A)`. -/
@[reassoc (attr := simp), grind =]
theorem MonObj.mul_rightUnitι (A : C) [MonObj A] [IsIdempotentMonObj A] :
    μ[A] ≫ MonObj.rightUnitι A = 𝟙 (A ⊗ A) := by
  rw [← MonObj.inv_mul_eq_rightUnitι, IsIso.hom_inv_id]

/-- Explicit isomorphism `A ⊗ A ≅ A` for an idempotent monoid object `A`, with forward morphism
`μ[A]` and inverse `TauCeti.freeModι A A`. -/
@[simps]
def MonObj.mulIso (A : C) [MonObj A] [IsIdempotentMonObj A] : A ⊗ A ≅ A where
  hom := μ[A]
  inv := TauCeti.freeModι A A
  hom_inv_id := MonObj.mul_freeModι A
  inv_hom_id := MonObj.freeModι_mul A

/-- The unit morphism `η[A] : 𝟙_ C ⟶ A` of an idempotent monoid object `A` is an epimorphism in
`Mon C`. -/
instance IsIdempotentMonObj.epi_one (A : C) [MonObj A] [IsIdempotentMonObj A] :
    Epi (Mon.ofHom η[A] : Mon.mk (𝟙_ C) ⟶ Mon.mk A) where
  left_cancellation _ _ _ := Subsingleton.elim _ _

end IdempotentMonoid

/-! ### Solid modules, full faithfulness of forgetful and restriction functors, and local objects -/

section SolidModules

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For any left `A`-module `M`, precomposing scalar multiplication `γ[A, M]` with the generator
insertion `TauCeti.freeModι A M` yields the identity on `M`. -/
@[reassoc (attr := simp), grind =]
theorem ModObj.freeModι_smul (A M : C) [MonObj A] [ModObj A M] :
    TauCeti.freeModι A M ≫ γ[A, M] = 𝟙 M := by
  rw [TauCeti.freeModι_def, Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]

/-- When `A` is an idempotent monoid object, `γ[A, M] ≫ TauCeti.freeModι A M = 𝟙 (A ⊗ M)` for
every left `A`-module `M`. -/
@[reassoc, grind =]
theorem ModObj.smul_freeModι (A M : C) [MonObj A] [IsIdempotentMonObj A] [ModObj A M] :
    γ[A, M] ≫ TauCeti.freeModι A M = 𝟙 (A ⊗ M) := by
  rw [TauCeti.freeModι_def, ← Category.assoc, ← ModObj.inv_one_whiskerRight_eq A M,
    IsIso.inv_hom_id]
  rfl

/-- For any left module `M` over an idempotent monoid object `A`, the generator insertion
`TauCeti.freeModι A M : M ⟶ A ⊗ M` is an isomorphism with inverse `γ[A, M]`. -/
instance ModObj.isIso_freeModι (A M : C) [MonObj A] [IsIdempotentMonObj A] [ModObj A M] :
    IsIso (TauCeti.freeModι A M) := by
  rw [TauCeti.freeModι_def]
  infer_instance

/-- The inverse of `TauCeti.freeModι A M` on a left module `M` over an idempotent monoid object `A`
is the module action `γ[A, M]`. -/
@[simp, grind =]
theorem ModObj.inv_freeModι_eq_smul (A M : C) [MonObj A] [IsIdempotentMonObj A] [ModObj A M] :
    inv (TauCeti.freeModι A M) = γ[A, M] :=
  (IsIso.eq_inv_of_hom_inv_id (ModObj.freeModι_smul A M)).symm

/-- The inverse of `γ[A, M]` on a left module `M` over an idempotent monoid object `A` is
`TauCeti.freeModι A M`. -/
@[simp, grind =]
theorem ModObj.inv_smul_eq_freeModι (A M : C) [MonObj A] [IsIdempotentMonObj A] [ModObj A M] :
    inv γ[A, M] = TauCeti.freeModι A M :=
  (IsIso.eq_inv_of_hom_inv_id (ModObj.smul_freeModι A M)).symm

/-- Construct the unique left `A`-module structure on `M : C` over an idempotent monoid object `A`
from invertibility of the generator insertion `TauCeti.freeModι A M : M ⟶ A ⊗ M`, delegating to
`MonObj.IsLeftLocal.modObj`. -/
@[instance_reducible]
noncomputable def ModObj.ofIsIsoFreeModι (A M : C) [MonObj A] [IsIdempotentMonObj A]
    [IsIso (TauCeti.freeModι A M)] : ModObj A M :=
  (show MonObj.IsLeftLocal A M from by
    rwa [MonObj.isLeftLocal_iff, ← isIso_comp_left_iff (λ_ M).inv,
      ← TauCeti.freeModι_def]).modObj

/-- The action morphism of `ModObj.ofIsIsoFreeModι A M` equals `inv (TauCeti.freeModι A M)`. -/
@[simp]
theorem ModObj.ofIsIsoFreeModι_smul (A M : C) [MonObj A] [IsIdempotentMonObj A]
    [IsIso (TauCeti.freeModι A M)] :
    (ModObj.ofIsIsoFreeModι A M).smul = inv (TauCeti.freeModι A M) := by
  let _ : ModObj A M := ModObj.ofIsIsoFreeModι A M
  exact (ModObj.inv_freeModι_eq_smul A M).symm

/-- Over an idempotent monoid object `A`, an object `M : C` admits a left `A`-module structure if
and only if `TauCeti.freeModι A M : M ⟶ A ⊗ M` is an isomorphism. -/
theorem ModObj.nonempty_iff_isIso_freeModι (A M : C) [MonObj A] [IsIdempotentMonObj A] :
    Nonempty (ModObj A M) ↔ IsIso (TauCeti.freeModι A M) :=
  ⟨fun ⟨_⟩ ↦ inferInstance, fun _ ↦ ⟨ModObj.ofIsIsoFreeModι A M⟩⟩

/-- Lift an arbitrary morphism `g : M.X ⟶ N.X` in `C` to a morphism `M ⟶ N` in `Mod C A` when `A`
is idempotent. -/
def Mod.mkHomOfIsIdempotent (A : C) [MonObj A] [IsIdempotentMonObj A] {M N : Mod C A}
    (g : M.X ⟶ N.X) : M ⟶ N :=
  (Mod.fullyFaithfulForgetOfIdempotent A).preimage g

/-- The underlying morphism of `Mod.mkHomOfIsIdempotent A g` is `g`. -/
@[simp, grind =]
theorem Mod.mkHomOfIsIdempotent_hom (A : C) [MonObj A] [IsIdempotentMonObj A] {M N : Mod C A}
    (g : M.X ⟶ N.X) : (Mod.mkHomOfIsIdempotent A g).hom = g := rfl

/-- Lift an isomorphism `e : M.X ≅ N.X` in `C` to an isomorphism `M ≅ N` in `Mod C A` when `A` is
idempotent. -/
def Mod.mkIsoOfIsIdempotent (A : C) [MonObj A] [IsIdempotentMonObj A] {M N : Mod C A}
    (e : M.X ≅ N.X) : M ≅ N :=
  (Mod.fullyFaithfulForgetOfIdempotent A).preimageIso e

/-- Forward underlying morphism of `Mod.mkIsoOfIsIdempotent A e`. -/
@[simp, grind =]
theorem Mod.mkIsoOfIsIdempotent_hom_hom (A : C) [MonObj A] [IsIdempotentMonObj A] {M N : Mod C A}
    (e : M.X ≅ N.X) : (Mod.mkIsoOfIsIdempotent A e).hom.hom = e.hom := rfl

/-- Inverse underlying morphism of `Mod.mkIsoOfIsIdempotent A e`. -/
@[simp, grind =]
theorem Mod.mkIsoOfIsIdempotent_inv_hom (A : C) [MonObj A] [IsIdempotentMonObj A] {M N : Mod C A}
    (e : M.X ≅ N.X) : (Mod.mkIsoOfIsIdempotent A e).inv.hom = e.inv := rfl

/-- The forgetful functor `Mod.forget A : Mod C A ⥤ C` is faithful for any monoid object `A`. -/
instance Mod.instFaithfulForget (A : C) [MonObj A] : (Mod.forget (D := C) A).Faithful where
  map_injective h := Mod.Hom.ext h

/-- When `A` is an idempotent monoid object, the forgetful functor `Mod.forget A : Mod C A ⥤ C` is
reflective with left adjoint `TauCeti.freeMod A`. -/
instance Mod.instReflectiveForgetOfIsIdempotent (A : C) [MonObj A] [IsIdempotentMonObj A] :
    Reflective (Mod.forget (D := C) A) where
  L := TauCeti.freeMod A
  adj := TauCeti.freeModAdjunction A

/-- An object `M : C` is left `A`-local if and only if `TauCeti.freeModι A M : M ⟶ A ⊗ M` is an
isomorphism in `C`. -/
theorem ModObj.isLeftLocal_iff_isIso_freeModι (A M : C) [MonObj A] :
    MonObj.IsLeftLocal A M ↔ IsIso (TauCeti.freeModι A M) := by
  rw [MonObj.isLeftLocal_iff, TauCeti.freeModι_def, isIso_comp_left_iff]

/-- An object `M : C` is left `A`-local if and only if `M` is local for the free-module monad
`(TauCeti.freeModAdjunction A).toMonad`. -/
theorem ModObj.isLeftLocal_iff_freeModMonad_isLocalObj (A M : C) [MonObj A] :
    MonObj.IsLeftLocal A M ↔ (TauCeti.freeModAdjunction A).toMonad.isLocalObj M := by
  rw [ModObj.isLeftLocal_iff_isIso_freeModι, Monad.isLocalObj_iff, Adjunction.toMonad_η]
  have h : (TauCeti.freeModAdjunction A).unit.app M = TauCeti.freeModι A M :=
    TauCeti.freeModAdjunction_unit_app A M
  rw [h]
  exact Iff.rfl

/-- Scalar restriction `Mod.comap f : Mod C B ⥤ Mod C A` along any monoid homomorphism `f : A ⟶ B`
is faithful. -/
instance Mod.instFaithfulComap {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f] :
    (Mod.comap (D := C) f).Faithful where
  map_injective h := Mod.Hom.ext (congrArg (Mod.forget (D := C) A).map h)

/-- Scalar restriction `Mod.comap f : Mod C B ⥤ Mod C A` along any monoid homomorphism `f : A ⟶ B`
into an idempotent monoid object `B` is full. -/
instance Mod.instFullComapOfIsIdempotent {A B : C} [MonObj A] [MonObj B] [IsIdempotentMonObj B]
    (f : A ⟶ B) [IsMonHom f] : (Mod.comap (D := C) f).Full where
  map_surjective g := ⟨Mod.mkHomOfIsIdempotent B g.hom, rfl⟩

/-- Explicit `Functor.FullyFaithful` witness for scalar restriction `Mod.comap f` along any monoid
homomorphism `f : A ⟶ B` into an idempotent monoid object `B`. -/
@[simps]
def Mod.fullyFaithfulComapOfIsIdempotent {A B : C} [MonObj A] [MonObj B] [IsIdempotentMonObj B]
    (f : A ⟶ B) [IsMonHom f] : (Mod.comap (D := C) f).FullyFaithful where
  preimage g := Mod.mkHomOfIsIdempotent B g.hom
  map_preimage _ := rfl
  preimage_map _ := rfl

end SolidModules

/-! ### Balanced tensor collapse and strong monoidality of free localization -/

section BalancedTensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private lemma assoc_freeModι_eq (A X Y Z : C) [MonObj A] :
    A ◁ (α_ X Y Z).inv ≫
      (α_ A (X ⊗ Y) Z).inv ≫
      (A ⊗ (X ⊗ Y)) ◁ TauCeti.freeModι A Z ≫
      ((α_ A X Y).inv ≫ (A ⊗ X) ◁ TauCeti.freeModι A Y) ▷ (A ⊗ Z) =
    (α_ A X (Y ⊗ Z)).inv ≫
      (A ⊗ X) ◁ TauCeti.freeModι A (Y ⊗ Z) ≫
      (A ⊗ X) ◁ ((α_ A Y Z).inv ≫ (A ⊗ Y) ◁ TauCeti.freeModι A Z) ≫
      (α_ (A ⊗ X) (A ⊗ Y) (A ⊗ Z)).inv := by
  have hZ := TauCeti.freeModι_tensor A Y Z
  rw [← whiskerLeft_comp_assoc, ← Category.assoc (TauCeti.freeModι A (Y ⊗ Z)), hZ,
    whiskerLeft_comp_assoc,
    whisker_exchange ((α_ A X Y).inv ≫ (A ⊗ X) ◁ TauCeti.freeModι A Y)
      (TauCeti.freeModι A Z)]
  simp only [comp_whiskerRight, Category.assoc]
  have ha1 : (A ⊗ X) ◁ (A ⊗ Y) ◁ TauCeti.freeModι A Z ≫ (α_ (A ⊗ X) (A ⊗ Y) (A ⊗ Z)).inv =
      (α_ (A ⊗ X) (A ⊗ Y) Z).inv ≫ ((A ⊗ X) ⊗ A ⊗ Y) ◁ TauCeti.freeModι A Z :=
    associator_inv_naturality_right (A ⊗ X) (A ⊗ Y) (TauCeti.freeModι A Z)
  have ha2 : (A ⊗ X) ◁ TauCeti.freeModι A Y ▷ Z ≫ (α_ (A ⊗ X) (A ⊗ Y) Z).inv =
      (α_ (A ⊗ X) Y Z).inv ≫ ((A ⊗ X) ◁ TauCeti.freeModι A Y) ▷ Z :=
    associator_inv_naturality_middle (A ⊗ X) (TauCeti.freeModι A Y) Z
  rw [ha1, reassoc_of% ha2]
  have hpent : A ◁ (α_ X Y Z).inv ≫ (α_ A (X ⊗ Y) Z).inv ≫ (α_ A X Y).inv ▷ Z =
      (α_ A X (Y ⊗ Z)).inv ≫ (α_ (A ⊗ X) Y Z).inv := by monoidal
  simpa only [Category.assoc] using
    congrArg (· ≫ ((A ⊗ X) ◁ TauCeti.freeModι A Y) ▷ Z ≫
      ((A ⊗ X) ⊗ A ⊗ Y) ◁ TauCeti.freeModι A Z) hpent

private lemma left_unitality_freeMod_rep (A X : C) [MonObj A] :
    (α_ A (𝟙_ C) X).inv ≫ (A ⊗ 𝟙_ C) ◁ TauCeti.freeModι A X ≫
      (ρ_ A).hom ▷ (A ⊗ X) ≫ ((α_ A A X).inv ≫ μ[A] ▷ X) = A ◁ (λ_ X).hom := by
  have h1 := whisker_exchange (ρ_ A).hom (TauCeti.freeModι A X)
  have h2 : (α_ A (𝟙_ C) X).inv ≫ (ρ_ A).hom ▷ X = A ◁ (λ_ X).hom := by monoidal
  have h3 : A ◁ (λ_ X).hom ≫ A ◁ TauCeti.freeModι A X = A ◁ (η[A] ▷ X) := by
    rw [← whiskerLeft_comp, TauCeti.freeModι_def, Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((A ⊗ 𝟙_ C) ◁ TauCeti.freeModι A X), h1, Category.assoc,
    reassoc_of% h2, reassoc_of% h3, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight, MonObj.mul_one]
  monoidal

private lemma right_unitality_freeMod_rep [BraidedCategory C] (A X : C) [MonObj A] :
    (α_ A X (𝟙_ C)).inv ≫ (A ⊗ X) ◁ TauCeti.freeModι A (𝟙_ C) ≫
      (A ⊗ X) ◁ (ρ_ A).hom ≫ (β_ A (A ⊗ X)).inv ≫ ((α_ A A X).inv ≫ μ[A] ▷ X) =
    A ◁ (ρ_ X).hom := by
  have h1 : TauCeti.freeModι A (𝟙_ C) ≫ (ρ_ A).hom = η[A] := by
    rw [TauCeti.freeModι_def, Category.assoc, rightUnitor_naturality, ← unitors_equal,
      Iso.inv_hom_id_assoc]
  have hb : (β_ (𝟙_ C) (A ⊗ X)).inv = (ρ_ (A ⊗ X)).hom ≫ (λ_ (A ⊗ X)).inv := by
    rw [← cancel_epi (β_ (𝟙_ C) (A ⊗ X)).hom, Iso.hom_inv_id, braiding_tensorUnit_left,
      Category.assoc, ← Category.assoc (ρ_ (A ⊗ X)).inv, Iso.inv_hom_id, Category.id_comp,
      Iso.hom_inv_id]
  rw [← whiskerLeft_comp_assoc, h1, BraidedCategory.braiding_inv_naturality_right_assoc,
    hb, Category.assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight, MonObj.one_mul]
  monoidal

private lemma freeModι_braiding_eq_rightUnitor_whiskerLeft [BraidedCategory C] (A M : C)
    [MonObj A] :
    TauCeti.freeModι A M ≫ (β_ A M).hom = (ρ_ M).inv ≫ M ◁ η[A] := by
  rw [TauCeti.freeModι_def, Category.assoc, BraidedCategory.braiding_naturality_left,
    braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id_assoc]

private lemma rightUnitor_whiskerLeft_one_associator (A M N : C) [MonObj A] :
    ((ρ_ M).inv ≫ M ◁ η[A]) ▷ N ≫ (α_ M A N).hom = M ◁ TauCeti.freeModι A N := by
  have htri : (ρ_ M).inv ▷ N ≫ (α_ M (𝟙_ C) N).hom = M ◁ (λ_ N).inv := by monoidal
  rw [comp_whiskerRight_assoc, associator_naturality_middle, reassoc_of% htri,
    ← whiskerLeft_comp, TauCeti.freeModι_def]

variable [BraidedCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
  {A : C} [MonObj A] [IsIdempotentMonObj A]

/-- Collapse of the balanced tensor product over an idempotent monoid object `A` in a braided
monoidal category: for any left `A`-modules `M, N : Mod C A`, the balanced quotient map
`Mod.tensorπ M N : M.X ⊗ N.X ⟶ (M ⊗ N).X` is an isomorphism in `C`. -/
instance Mod.isIso_tensorπ (M N : Mod C A) : IsIso (Mod.tensorπ M N) := by
  let j : M.X ⊗ N.X ⟶ (M.X ⊗ A) ⊗ N.X := (TauCeti.freeModι A M.X ≫ (β_ A M.X).hom) ▷ N.X
  have : IsIso j := by dsimp [j]; infer_instance
  have hd0 : j ≫ ((β_ A M.X).inv ≫ γ[A, M.X]) ▷ N.X = 𝟙 (M.X ⊗ N.X) := by
    dsimp [j]
    rw [← comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, ModObj.freeModι_smul,
      id_whiskerRight]
  have hd1 : j ≫ (α_ M.X A N.X).hom ≫ M.X ◁ γ[A, N.X] = 𝟙 (M.X ⊗ N.X) := by
    dsimp [j]
    rw [freeModι_braiding_eq_rightUnitor_whiskerLeft,
      reassoc_of% (rightUnitor_whiskerLeft_one_associator A M.X N.X), ← whiskerLeft_comp,
      ModObj.freeModι_smul, whiskerLeft_id]
  have heq : ((β_ A M.X).inv ≫ γ[A, M.X]) ▷ N.X ≫ 𝟙 (M.X ⊗ N.X) =
      (α_ M.X A N.X).hom ≫ M.X ◁ γ[A, N.X] ≫ 𝟙 (M.X ⊗ N.X) := by
    rw [Category.comp_id, Category.comp_id, ← cancel_epi j, hd0, hd1]
  refine ⟨⟨Mod.tensorDesc (𝟙 (M.X ⊗ N.X)) heq, Mod.tensorπ_tensorDesc _ _, ?_⟩⟩
  apply Mod.tensor_hom_ext
  rw [Mod.tensorπ_tensorDesc_assoc, Category.id_comp, Category.comp_id]

/-- Canonical isomorphism `M.X ⊗ N.X ≅ (M ⊗ N).X` between the ambient tensor product and the
balanced tensor product of left `A`-modules over an idempotent monoid object `A` in a braided
monoidal category, whose forward morphism is `Mod.tensorπ M N`. -/
noncomputable def Mod.tensorπIso (M N : Mod C A) : M.X ⊗ N.X ≅ (M ⊗ N).X :=
  asIso (Mod.tensorπ M N)

/-- Forward morphism of `Mod.tensorπIso M N` is `Mod.tensorπ M N`. -/
@[simp, grind =]
theorem Mod.tensorπIso_hom (M N : Mod C A) :
    (Mod.tensorπIso M N).hom = Mod.tensorπ M N := rfl

/-- Right-inverse identity `Mod.tensorπ M N ≫ (Mod.tensorπIso M N).inv = 𝟙 (M.X ⊗ N.X)`. -/
@[reassoc (attr := simp), grind =]
theorem Mod.tensorπ_tensorπIso_inv (M N : Mod C A) :
    Mod.tensorπ M N ≫ (Mod.tensorπIso M N).inv = 𝟙 (M.X ⊗ N.X) :=
  (Mod.tensorπIso M N).hom_inv_id

/-- Left-inverse identity `(Mod.tensorπIso M N).inv ≫ Mod.tensorπ M N = 𝟙 (M ⊗ N).X`. -/
@[reassoc (attr := simp), grind =]
theorem Mod.tensorπIso_inv_tensorπ (M N : Mod C A) :
    (Mod.tensorπIso M N).inv ≫ Mod.tensorπ M N = 𝟙 (M ⊗ N).X :=
  (Mod.tensorπIso M N).inv_hom_id

end BalancedTensor
end CategoryTheory
end

public section
universe v u
namespace CategoryTheory
open MonoidalCategory MonObj BraidedCategory Limits
section FreeModMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
  {A : C} [MonObj A] [IsIdempotentMonObj A]

variable (A) in
/-- Strong monoidal core structure (`Functor.CoreMonoidal`) on the free localization functor
`TauCeti.freeMod A : C ⥤ Mod C A` for an idempotent monoid object `A` in a braided monoidal
category. -/
noncomputable def Mod.freeModCoreMonoidal : (TauCeti.freeMod A).CoreMonoidal := by
  have hInvIso : ∀ X Y : C,
      IsIso ((α_ A X Y).inv ≫ (A ⊗ X) ◁ TauCeti.freeModι A Y) := fun X Y ↦ by
    let _ : ModObj A (A ⊗ X) := TauCeti.freeModObj A X
    rw [← rightUnitor_whiskerLeft_one_associator A (A ⊗ X) Y,
      ← freeModι_braiding_eq_rightUnitor_whiskerLeft]
    infer_instance
  let εIso : 𝟙_ (Mod C A) ≅ (TauCeti.freeMod A).obj (𝟙_ C) :=
    Mod.mkIsoOfIsIdempotent A (ρ_ A).symm
  let μIso : ∀ X Y : C,
      (TauCeti.freeMod A).obj X ⊗ (TauCeti.freeMod A).obj Y ≅
        (TauCeti.freeMod A).obj (X ⊗ Y) := fun X Y ↦ by
    have := hInvIso X Y
    exact Mod.mkIsoOfIsIdempotent A
      ((Mod.tensorπIso ((TauCeti.freeMod A).obj X) ((TauCeti.freeMod A).obj Y)).symm ≪≫
        (asIso ((α_ A X Y).inv ≫ (A ⊗ X) ◁ TauCeti.freeModι A Y)).symm)
  refine
    { εIso := εIso
      μIso := μIso
      μIso_hom_natural_left := ?_
      μIso_hom_natural_right := ?_
      associativity := ?_
      left_unitality := ?_
      right_unitality := ?_ }
  · intro X Y f Z
    rw [← cancel_epi (μIso X Z).inv, Iso.inv_hom_id_assoc, ← Category.assoc,
      ← Iso.eq_comp_inv]
    apply Mod.hom_ext
    simp only [μIso, Mod.comp_hom', Mod.mkIsoOfIsIdempotent_inv_hom, Iso.trans_inv, Iso.symm_inv,
      Mod.tensorπIso_hom, asIso_hom, Category.assoc, Mod.tensorπ_whiskerRight_hom]
    have hm1 : ((TauCeti.freeMod A).map f).hom = A ◁ f := rfl
    have hm2 : ((TauCeti.freeMod A).map (f ▷ Z)).hom = A ◁ (f ▷ Z) := rfl
    rw [hm1, hm2]
    have hcore : (α_ A X Z).inv ≫ (A ⊗ X) ◁ TauCeti.freeModι A Z ≫ (A ◁ f) ▷ (A ⊗ Z) =
        A ◁ (f ▷ Z) ≫ (α_ A Y Z).inv ≫ (A ⊗ Y) ◁ TauCeti.freeModι A Z := by
      rw [whisker_exchange, associator_inv_naturality_middle_assoc]
    simpa only [Category.assoc] using
      congrArg (· ≫ Mod.tensorπ ((TauCeti.freeMod A).obj Y) ((TauCeti.freeMod A).obj Z)) hcore
  · intro X Y Z f
    rw [← cancel_epi (μIso Z X).inv, Iso.inv_hom_id_assoc, ← Category.assoc,
      ← Iso.eq_comp_inv]
    apply Mod.hom_ext
    simp only [μIso, Mod.comp_hom', Mod.mkIsoOfIsIdempotent_inv_hom, Iso.trans_inv, Iso.symm_inv,
      Mod.tensorπIso_hom, asIso_hom, Category.assoc, Mod.tensorπ_whiskerLeft_hom]
    have hm1 : ((TauCeti.freeMod A).map f).hom = A ◁ f := rfl
    have hm2 : ((TauCeti.freeMod A).map (Z ◁ f)).hom = A ◁ (Z ◁ f) := rfl
    rw [hm1, hm2]
    have hn : f ≫ TauCeti.freeModι A Y = TauCeti.freeModι A X ≫ A ◁ f :=
      TauCeti.freeModι_naturality A f
    have hcore : (α_ A Z X).inv ≫ (A ⊗ Z) ◁ TauCeti.freeModι A X ≫ (A ⊗ Z) ◁ (A ◁ f) =
        A ◁ (Z ◁ f) ≫ (α_ A Z Y).inv ≫ (A ⊗ Z) ◁ TauCeti.freeModι A Y := by
      rw [associator_inv_naturality_right_assoc, ← whiskerLeft_comp, ← hn, whiskerLeft_comp]
    simpa only [Category.assoc] using
      congrArg (· ≫ Mod.tensorπ ((TauCeti.freeMod A).obj Z) ((TauCeti.freeMod A).obj Y)) hcore
  · intro X Y Z
    let FX := (TauCeti.freeMod A).obj X
    let FY := (TauCeti.freeMod A).obj Y
    let FZ := (TauCeti.freeMod A).obj Z
    let lhsIso : (FX ⊗ FY) ⊗ FZ ≅ (TauCeti.freeMod A).obj (X ⊗ Y ⊗ Z) :=
      (μIso X Y ⊗ᵢ Iso.refl _) ≪≫ μIso (X ⊗ Y) Z ≪≫ (TauCeti.freeMod A).mapIso (α_ X Y Z)
    let rhsIso : (FX ⊗ FY) ⊗ FZ ≅ (TauCeti.freeMod A).obj (X ⊗ Y ⊗ Z) :=
      α_ FX FY FZ ≪≫ (Iso.refl _ ⊗ᵢ μIso Y Z) ≪≫ μIso X (Y ⊗ Z)
    have hInv : lhsIso.inv = rhsIso.inv := by
      apply Mod.hom_ext
      simp only [lhsIso, rhsIso, Iso.trans_inv, tensorIso_inv, Iso.refl_inv,
        Functor.mapIso_inv, tensorHom_id, id_tensorHom, Mod.comp_hom', Category.assoc]
      have hμInv : ∀ U V : C, (μIso U V).inv.hom =
          (α_ A U V).inv ≫ (A ⊗ U) ◁ TauCeti.freeModι A V ≫
            Mod.tensorπ ((TauCeti.freeMod A).obj U) ((TauCeti.freeMod A).obj V) :=
        fun U V ↦ Category.assoc _ _ _
      have hwR := Mod.tensorπ_whiskerRight_hom (μIso X Y).inv FZ
      have hwL := Mod.tensorπ_whiskerLeft_hom FX (μIso Y Z).inv
      have hassoc := Mod.tensorπ_associator_inv_hom FX FY FZ
      rw [hμInv (X ⊗ Y) Z, hμInv X (Y ⊗ Z), Category.assoc, Category.assoc, hwR,
        Category.assoc, Category.assoc, reassoc_of% hwL,
        hμInv X Y, hμInv Y Z, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
        comp_whiskerRight_assoc, comp_whiskerRight_assoc, hassoc]
      have hmap : ((TauCeti.freeMod A).map (α_ X Y Z).inv).hom = A ◁ (α_ X Y Z).inv := rfl
      rw [hmap]
      have ha := congrArg (· ≫ Mod.tensorπ FX FY ▷ FZ.X ≫ Mod.tensorπ (FX ⊗ FY) FZ)
        (assoc_freeModι_eq A X Y Z)
      simpa only [FX, FY, FZ, comp_whiskerRight, whiskerLeft_comp, Category.assoc] using ha
    have hHom : lhsIso.hom = rhsIso.hom := by
      rw [← cancel_epi lhsIso.inv, lhsIso.inv_hom_id, hInv, rhsIso.inv_hom_id]
    simpa [lhsIso, rhsIso, FX, FY, FZ] using hHom
  · intro X
    rw [← cancel_epi ((μIso (𝟙_ C) X).inv ≫ (εIso.inv ▷ (TauCeti.freeMod A).obj X))]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight_assoc,
      εIso.inv_hom_id, id_whiskerRight, Category.id_comp]
    apply Mod.hom_ext
    simp only [μIso, Mod.comp_hom', Mod.mkIsoOfIsIdempotent_inv_hom, Iso.trans_inv, Iso.symm_inv,
      Mod.tensorπIso_hom, asIso_hom, Category.assoc, Mod.tensorπ_whiskerRight_hom_assoc,
      Mod.tensorπ_leftUnitor_hom_hom]
    have he : εIso.inv.hom = (ρ_ A).hom := rfl
    have hm : ((TauCeti.freeMod A).map (λ_ X).hom).hom = A ◁ (λ_ X).hom := rfl
    rw [he, hm, TauCeti.freeMod_smul]
    exact left_unitality_freeMod_rep A X
  · intro X
    rw [← cancel_epi ((μIso X (𝟙_ C)).inv ≫ ((TauCeti.freeMod A).obj X ◁ εIso.inv))]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      εIso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    apply Mod.hom_ext
    simp only [μIso, Mod.comp_hom', Mod.mkIsoOfIsIdempotent_inv_hom, Iso.trans_inv, Iso.symm_inv,
      Mod.tensorπIso_hom, asIso_hom, Category.assoc, Mod.tensorπ_whiskerLeft_hom_assoc,
      Mod.tensorπ_rightUnitor_hom_hom]
    have he : εIso.inv.hom = (ρ_ A).hom := rfl
    have hm : ((TauCeti.freeMod A).map (ρ_ X).hom).hom = A ◁ (ρ_ X).hom := rfl
    rw [he, hm, TauCeti.freeMod_smul]
    exact right_unitality_freeMod_rep A X

variable (A) in
/-- For an idempotent monoid object `A` in a braided monoidal category, the free-module
localization functor `TauCeti.freeMod A : C ⥤ Mod C A` is strong monoidal. -/
noncomputable instance Mod.instMonoidalFreeMod : (TauCeti.freeMod A).Monoidal :=
  (Mod.freeModCoreMonoidal A).toMonoidal

end FreeModMonoidal

/-! ### Localization positive witnesses and polynomial negative witnesses in `ModuleCat R` -/

section ModuleCatWitnesses

open scoped TensorProduct Polynomial

/-- Canonical `MonObj` structure on `ModuleCat.of R A` induced by an `R`-algebra structure on `A`
via `ModuleCat.MonModuleEquivalenceAlgebra.inverseObj`. -/
noncomputable abbrev Mod.monObjModuleCatOfAlgebra {R : Type u} [CommRing R] (A : Type u)
    [Ring A] [Algebra R A] : MonObj (ModuleCat.of R A) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of R A)

attribute [local instance] Mod.monObjModuleCatOfAlgebra

private lemma moduleCat_freeModι_apply {R : Type u} [CommRing R] (A : Type u)
    [Ring A] [Algebra R A] (x : A) :
    (TauCeti.freeModι (ModuleCat.of R A) (ModuleCat.of R A)).hom x = (1 : A) ⊗ₜ[R] x := by
  rw [TauCeti.freeModι_def, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply]
  change algebraMap R A 1 ⊗ₜ[R] x = 1 ⊗ₜ[R] x
  rw [map_one]

private lemma moduleCat_rightUnitι_apply {R : Type u} [CommRing R] (A : Type u)
    [Ring A] [Algebra R A] (x : A) :
    (MonObj.rightUnitι (ModuleCat.of R A)).hom x = x ⊗ₜ[R] (1 : A) := by
  rw [MonObj.rightUnitι_def, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply]
  change x ⊗ₜ[R] algebraMap R A 1 = x ⊗ₜ[R] 1
  rw [map_one]

/-- Any `R`-algebra `L` satisfying `IsLocalization S L` at a multiplicative submonoid
`S : Submonoid R` is an idempotent monoid object in `(ModuleCat.{u} R, ⊗[R], R)`. -/
theorem MonObj.isIdempotent_moduleCat_of_isLocalization {R : Type u} [CommRing R]
    (S : Submonoid R) (L : Type u) [CommRing L] [Algebra R L] [IsLocalization S L] :
    IsIdempotentMonObj (ModuleCat.of R L) := by
  have heq : TauCeti.freeModι (ModuleCat.of R L) (ModuleCat.of R L) =
      MonObj.rightUnitι (ModuleCat.of R L) := by
    apply ModuleCat.hom_ext
    ext x
    rw [moduleCat_freeModι_apply L x, moduleCat_rightUnitι_apply L x]
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq S x
    have hs1 : (s : R) • IsLocalization.mk' L (1 : R) s = 1 := by
      rw [Algebra.smul_def, IsLocalization.mk'_spec', map_one]
    have hsr : (s : R) • IsLocalization.mk' L r s = algebraMap R L r := by
      rw [Algebra.smul_def, IsLocalization.mk'_spec']
    have hmk : IsLocalization.mk' L r s = r • IsLocalization.mk' L (1 : R) s := by
      rw [Algebra.smul_def, ← IsLocalization.mk'_one (M := S) L r, ← IsLocalization.mk'_mul,
        _root_.mul_one, _root_.one_mul]
    calc
      (1 : L) ⊗ₜ[R] IsLocalization.mk' L r s
        = (1 : L) ⊗ₜ[R] (r • IsLocalization.mk' L (1 : R) s) := by rw [hmk]
      _ = (r • (1 : L)) ⊗ₜ[R] IsLocalization.mk' L (1 : R) s :=
            (TensorProduct.smul_tmul r _ _).symm
      _ = ((s : R) • IsLocalization.mk' L r s) ⊗ₜ[R] IsLocalization.mk' L (1 : R) s := by
            rw [hsr, Algebra.smul_def, _root_.mul_one]
      _ = IsLocalization.mk' L r s ⊗ₜ[R] ((s : R) • IsLocalization.mk' L (1 : R) s) :=
            TensorProduct.smul_tmul (s : R) _ _
      _ = IsLocalization.mk' L r s ⊗ₜ[R] (1 : L) := by rw [hs1]
  exact ⟨⟨⟨TauCeti.freeModι (ModuleCat.of R L) (ModuleCat.of R L),
    mul_comp_freeModι_eq_id_of_eq (ModuleCat.of R L) heq,
    MonObj.freeModι_mul (ModuleCat.of R L)⟩⟩⟩

/-- For any commutative ring `R` and multiplicative submonoid `S : Submonoid R`, the localized
algebra `Localization S` viewed as a monoid object in `ModuleCat.{u} R` is idempotent. -/
theorem MonObj.isIdempotent_moduleCat_localization {R : Type u} [CommRing R] (S : Submonoid R) :
    IsIdempotentMonObj (ModuleCat.of R (Localization S)) :=
  MonObj.isIdempotent_moduleCat_of_isLocalization S (Localization S)

/-- The rational numbers `ℚ`, viewed as a monoid object in `ModuleCat.{0} ℤ` (abelian groups under
`⊗[ℤ]`), form a nontrivial idempotent monoid object. -/
theorem MonObj.isIdempotent_moduleCat_rat : IsIdempotentMonObj (ModuleCat.of ℤ ℚ) :=
  MonObj.isIdempotent_moduleCat_of_isLocalization (nonZeroDivisors ℤ) ℚ

/-- The unit morphism `η : ℤ ⟶ ℚ` in `ModuleCat.{0} ℤ` is not an isomorphism, witnessing that `ℚ`
is a genuinely non-unit idempotent monoid object in `ModuleCat.{0} ℤ`. -/
theorem MonObj.not_isIso_one_moduleCat_rat : ¬ IsIso η[ModuleCat.of ℤ ℚ] := by
  intro hIso
  let n : ℤ := (inv η[ModuleCat.of ℤ ℚ]).hom ((1 : ℚ) / 2)
  have h := congr($(ModuleCat.hom_ext_iff.mp (IsIso.inv_hom_id η[ModuleCat.of ℤ ℚ])) ((1 : ℚ) / 2))
  simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply] at h
  change algebraMap ℤ ℚ n = (1 : ℚ) / 2 at h
  have hq : (n : ℚ) = (1 : ℚ) / 2 := (eq_intCast (algebraMap ℤ ℚ) n).symm.trans h
  have h2 : (2 * n : ℤ) = 1 := by
    exact_mod_cast (show (2 * (n : ℚ) : ℚ) = 1 by rw [hq]; norm_num)
  omega

/-- Positive non-vacuity witness: there exists a nontrivial idempotent monoid object in
`ModuleCat.{0} ℤ` (namely `ℚ`) whose unit morphism from `𝟙_ (ModuleCat.{0} ℤ)` is not an
isomorphism. -/
theorem MonObj.exists_nontrivial_isIdempotent_monObj :
    ∃ A : Mon (ModuleCat.{0} ℤ), Nontrivial A.X ∧ IsIdempotentMonObj A.X ∧ ¬ IsIso η[A.X] :=
  ⟨Mon.mk (ModuleCat.of ℤ ℚ), inferInstance, MonObj.isIdempotent_moduleCat_rat,
    MonObj.not_isIso_one_moduleCat_rat⟩

/-- Over any nontrivial commutative ring `R`, the univariate polynomial algebra `R[X]` viewed as a
monoid object in `ModuleCat.{u} R` is not idempotent (`1 ⊗ₜ X ≠ X ⊗ₜ 1` in `R[X] ⊗[R] R[X]`). -/
theorem MonObj.not_isIdempotent_moduleCat_polynomial (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsIdempotentMonObj (ModuleCat.of R R[X]) := by
  intro hIdem
  have heq := MonObj.freeModι_eq_rightUnitι (ModuleCat.of R R[X])
  let φ : R[X] ⊗[R] R[X] →ₗ[R] R :=
    TensorProduct.lift <| LinearMap.mk₂ R (fun p q : R[X] ↦ p.coeff 1 * q.coeff 0)
      (fun p₁ p₂ q ↦ by rw [Polynomial.coeff_add, add_mul])
      (fun r p q ↦ by
        rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, _root_.mul_assoc, smul_eq_mul])
      (fun p q₁ q₂ ↦ by rw [Polynomial.coeff_add, mul_add])
      (fun r p q ↦ by
        rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_left_comm, smul_eq_mul])
  have heval := congrArg (fun f : ModuleCat.of R R[X] ⟶
      ModuleCat.of R R[X] ⊗ ModuleCat.of R R[X] ↦ φ (f.hom Polynomial.X)) heq
  dsimp only at heval
  rw [moduleCat_freeModι_apply R[X] Polynomial.X,
    moduleCat_rightUnitι_apply R[X] Polynomial.X] at heval
  change (1 : R[X]).coeff 1 * (Polynomial.X : R[X]).coeff 0 =
    (Polynomial.X : R[X]).coeff 1 * (1 : R[X]).coeff 0 at heval
  simp at heval

/-- Negative non-tautology witness: over any nontrivial commutative ring `R`, there exists a
nontrivial monoid object in `ModuleCat.{u} R` (namely `R[X]`) that is not idempotent. -/
theorem MonObj.exists_nontrivial_not_isIdempotent_monObj (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ A : Mon (ModuleCat.{u} R), Nontrivial A.X ∧ ¬ IsIdempotentMonObj A.X :=
  ⟨Mon.mk (ModuleCat.of R R[X]), inferInstance, MonObj.not_isIdempotent_moduleCat_polynomial R⟩

end ModuleCatWitnesses

end CategoryTheory
