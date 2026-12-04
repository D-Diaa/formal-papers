module

public import PaperLib.AlgebraicGeometry.AdicThickeningSystem.CoherentModule
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Quasicoherent

/-!
# Symmetric Monoidal Structure and Monoidal Pullback on Coherent Formal Modules

Without any Noetherian hypothesis on adic thickening systems `𝔛` and `𝔜`, the category
`CoherentFormalModule 𝔛` carries a canonical symmetric monoidal structure given levelwise by the
structure sheaf `𝟙_ (𝔛.X n).Modules` and tensor product of `𝒪_{X n}`-modules, and contravariant
pullback `CoherentFormalModule.pullback f` along any morphism `f : 𝔛 ⟶ 𝔜` (not necessarily adic)
is strong symmetric monoidal.

## Main declarations
- `TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule`: `unitObj`,
  `tensorTransitionIso`, `tensorObj`, `braidingIso`, `instMonoidalCategory`,
  `instSymmetricCategory`, `pullbackUnitIso`, `pullbackTensorIso`, `instOplaxMonoidalPullback`,
  `instMonoidalPullback`, `instBraidedPullback`, `not_isZero_unitObj_ofScheme`,
  `not_isZero_unitObj_spf`.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory Limits AlgebraicGeometry
open Functor.LaxMonoidal Functor.OplaxMonoidal
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AdicThickeningSystem

universe u

namespace TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule

local notation:max f "^*" => Scheme.Modules.pullback f
local notation "pbComp" => Scheme.Modules.pullbackComp
local notation "pbCongr" => Scheme.Modules.pullbackCongr

/-! ### Part 1: Structure/unit formal module and levelwise tensor product -/

section UnitAndTensor

variable {𝔛 : AdicThickeningSystem.{u}}

/-- The unit coherent formal module `𝒪_𝔛` on an adic thickening system `𝔛`, whose `n`-th level is
the structure-sheaf unit `𝟙_ (𝔛.X n).Modules` equipped with `Scheme.Modules.pullbackObjUnitIso`. -/
@[expose] noncomputable def unitObj (𝔛 : AdicThickeningSystem.{u}) : CoherentFormalModule 𝔛 where
  obj n := 𝟙_ (𝔛.X n).Modules
  isFinitePresentation n :=
    (TauCeti.SheafOfModules.isMonoidal_isFinitePresentation (R := (𝔛.X n).sheaf)).prop_unit
  transitionIso n := Scheme.Modules.pullbackObjUnitIso (𝔛.ι n)

/-- Explicit structural unfolding of `unitObj`. -/
theorem unitObj_def (𝔛 : AdicThickeningSystem.{u}) : unitObj 𝔛 =
    ⟨fun n ↦ 𝟙_ (𝔛.X n).Modules,
      fun n ↦
        (TauCeti.SheafOfModules.isMonoidal_isFinitePresentation (R := (𝔛.X n).sheaf)).prop_unit,
      fun n ↦ Scheme.Modules.pullbackObjUnitIso (𝔛.ι n)⟩ := rfl

@[simp, grind =] theorem unitObj_obj (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    (unitObj 𝔛).obj n = 𝟙_ (𝔛.X n).Modules := rfl

@[simp, grind =] theorem unitObj_transitionIso (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    (unitObj 𝔛).transitionIso n = Scheme.Modules.pullbackObjUnitIso (𝔛.ι n) := rfl

/-- The reduction isomorphism for the levelwise tensor product `M.obj n ⊗ N.obj n`, combining the
invertible oplax tensor comparison of `(𝔛.ι n)^*` on quasi-coherent modules with
`tensorIso (M.transitionIso n) (N.transitionIso n)`. -/
noncomputable def tensorTransitionIso (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (𝔛.ι n)^*.obj (M.obj (n + 1) ⊗ N.obj (n + 1)) ≅ M.obj n ⊗ N.obj n :=
  have : (M.obj (n + 1)).IsQuasicoherent :=
    SheafOfModules.instIsQuasicoherentOfIsFinitePresentation (M.obj (n + 1))
  asIso (δ (𝔛.ι n)^* (M.obj (n + 1)) (N.obj (n + 1))) ≪≫
    tensorIso (M.transitionIso n) (N.transitionIso n)

/-- Explicit formula for `tensorTransitionIso`. -/
theorem tensorTransitionIso_def (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    tensorTransitionIso M N n =
      (have : (M.obj (n + 1)).IsQuasicoherent :=
        SheafOfModules.instIsQuasicoherentOfIsFinitePresentation (M.obj (n + 1))
      asIso (δ (𝔛.ι n)^* (M.obj (n + 1)) (N.obj (n + 1))) ≪≫
        tensorIso (M.transitionIso n) (N.transitionIso n)) := by
  rw [tensorTransitionIso]

@[simp, grind =] theorem tensorTransitionIso_hom (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (tensorTransitionIso M N n).hom =
      δ (𝔛.ι n)^* (M.obj (n + 1)) (N.obj (n + 1)) ≫
        ((M.transitionIso n).hom ⊗ₘ (N.transitionIso n).hom) := by
  rw [tensorTransitionIso]; rfl

/-- The levelwise tensor product of two coherent formal modules on `𝔛`. -/
@[expose] noncomputable def tensorObj (M N : CoherentFormalModule 𝔛) : CoherentFormalModule 𝔛 where
  obj n := M.obj n ⊗ N.obj n
  isFinitePresentation n :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := (𝔛.X n).sheaf)
  transitionIso := tensorTransitionIso M N

/-- Explicit structural unfolding of `tensorObj`. -/
theorem tensorObj_def (M N : CoherentFormalModule 𝔛) : tensorObj M N =
    ⟨fun n ↦ M.obj n ⊗ N.obj n,
      fun n ↦ TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := (𝔛.X n).sheaf),
      tensorTransitionIso M N⟩ := rfl

@[simp, grind =] theorem tensorObj_obj (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (tensorObj M N).obj n = M.obj n ⊗ N.obj n := rfl

@[simp, grind =] theorem tensorObj_transitionIso (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (tensorObj M N).transitionIso n = tensorTransitionIso M N n := rfl

/-! ### Part 2: Symmetric monoidal category structure on `CoherentFormalModule 𝔛` -/

/-- Naturality of `tensorTransitionIso` with respect to levelwise tensor products of morphisms. -/
theorem tensorHom_naturality {M₁ N₁ M₂ N₂ : CoherentFormalModule 𝔛}
    (f : M₁ ⟶ N₁) (g : M₂ ⟶ N₂) (n : ℕ) :
    (𝔛.ι n)^*.map (f.app (n + 1) ⊗ₘ g.app (n + 1)) ≫ (tensorTransitionIso N₁ N₂ n).hom =
      (tensorTransitionIso M₁ M₂ n).hom ≫ (f.app n ⊗ₘ g.app n) := by
  rw [tensorTransitionIso_hom, tensorTransitionIso_hom,
    ← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom,
    f.naturality, g.naturality, ← tensorHom_comp_tensorHom, Category.assoc]

/-- Naturality of `tensorTransitionIso` under left whiskering. -/
theorem whiskerLeft_naturality (M : CoherentFormalModule 𝔛)
    {N₁ N₂ : CoherentFormalModule 𝔛} (g : N₁ ⟶ N₂) (n : ℕ) :
    (𝔛.ι n)^*.map (M.obj (n + 1) ◁ g.app (n + 1)) ≫ (tensorTransitionIso M N₂ n).hom =
      (tensorTransitionIso M N₁ n).hom ≫ (M.obj n ◁ g.app n) := by
  rw [← id_tensorHom, ← id_tensorHom]
  exact tensorHom_naturality (𝟙 M) g n

/-- Naturality of `tensorTransitionIso` under right whiskering. -/
theorem whiskerRight_naturality {M₁ M₂ : CoherentFormalModule 𝔛}
    (f : M₁ ⟶ M₂) (N : CoherentFormalModule 𝔛) (n : ℕ) :
    (𝔛.ι n)^*.map (f.app (n + 1) ▷ N.obj (n + 1)) ≫ (tensorTransitionIso M₂ N n).hom =
      (tensorTransitionIso M₁ N n).hom ≫ (f.app n ▷ N.obj n) := by
  rw [← tensorHom_id, ← tensorHom_id]
  exact tensorHom_naturality f (𝟙 N) n

/-- Compatibility of `tensorTransitionIso` with the levelwise associator isomorphisms. -/
theorem associator_naturality_transition (L M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (𝔛.ι n)^*.map (α_ (L.obj (n + 1)) (M.obj (n + 1)) (N.obj (n + 1))).hom ≫
        (tensorTransitionIso L (tensorObj M N) n).hom =
      (tensorTransitionIso (tensorObj L M) N n).hom ≫ (α_ (L.obj n) (M.obj n) (N.obj n)).hom := by
  change (𝔛.ι n)^*.map (α_ (L.obj (n + 1)) (M.obj (n + 1)) (N.obj (n + 1))).hom ≫
      (δ (𝔛.ι n)^* (L.obj (n + 1)) (M.obj (n + 1) ⊗ N.obj (n + 1)) ≫
        ((L.transitionIso n).hom ⊗ₘ
          (δ (𝔛.ι n)^* (M.obj (n + 1)) (N.obj (n + 1)) ≫
            ((M.transitionIso n).hom ⊗ₘ (N.transitionIso n).hom)))) =
    (δ (𝔛.ι n)^* (L.obj (n + 1) ⊗ M.obj (n + 1)) (N.obj (n + 1)) ≫
        ((δ (𝔛.ι n)^* (L.obj (n + 1)) (M.obj (n + 1)) ≫
            ((L.transitionIso n).hom ⊗ₘ (M.transitionIso n).hom)) ⊗ₘ
          (N.transitionIso n).hom)) ≫
      (α_ (L.obj n) (M.obj n) (N.obj n)).hom
  have hR : ((L.transitionIso n).hom ⊗ₘ
        (δ (𝔛.ι n)^* (M.obj (n + 1)) (N.obj (n + 1)) ≫
          ((M.transitionIso n).hom ⊗ₘ (N.transitionIso n).hom))) =
      ((𝔛.ι n)^*.obj (L.obj (n + 1)) ◁ δ (𝔛.ι n)^* (M.obj (n + 1)) (N.obj (n + 1))) ≫
        ((L.transitionIso n).hom ⊗ₘ ((M.transitionIso n).hom ⊗ₘ (N.transitionIso n).hom)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have hL : ((δ (𝔛.ι n)^* (L.obj (n + 1)) (M.obj (n + 1)) ≫
          ((L.transitionIso n).hom ⊗ₘ (M.transitionIso n).hom)) ⊗ₘ (N.transitionIso n).hom) =
      (δ (𝔛.ι n)^* (L.obj (n + 1)) (M.obj (n + 1)) ▷ (𝔛.ι n)^*.obj (N.obj (n + 1))) ≫
        (((L.transitionIso n).hom ⊗ₘ (M.transitionIso n).hom) ⊗ₘ (N.transitionIso n).hom) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [hR, hL]
  simp only [Category.assoc]
  rw [← Functor.OplaxMonoidal.associativity_assoc, MonoidalCategory.associator_naturality]

/-- Compatibility of `tensorTransitionIso` with the levelwise left unitor isomorphisms. -/
theorem leftUnitor_naturality_transition (M : CoherentFormalModule 𝔛) (n : ℕ) :
    (𝔛.ι n)^*.map (λ_ (M.obj (n + 1))).hom ≫ (M.transitionIso n).hom =
      (tensorTransitionIso (unitObj 𝔛) M n).hom ≫ (λ_ (M.obj n)).hom := by
  change (𝔛.ι n)^*.map (λ_ (M.obj (n + 1))).hom ≫ (M.transitionIso n).hom =
    (δ (𝔛.ι n)^* (𝟙_ (𝔛.X (n + 1)).Modules) (M.obj (n + 1)) ≫
      ((Scheme.Modules.pullbackObjUnitIso (𝔛.ι n)).hom ⊗ₘ (M.transitionIso n).hom)) ≫
    (λ_ (M.obj n)).hom
  rw [← Scheme.Modules.pullback_η, ← Functor.OplaxMonoidal.left_unitality_hom_assoc,
    Category.assoc, tensorHom_def, Category.assoc, MonoidalCategory.leftUnitor_naturality]

/-- Compatibility of `tensorTransitionIso` with the levelwise right unitor isomorphisms. -/
theorem rightUnitor_naturality_transition (M : CoherentFormalModule 𝔛) (n : ℕ) :
    (𝔛.ι n)^*.map (ρ_ (M.obj (n + 1))).hom ≫ (M.transitionIso n).hom =
      (tensorTransitionIso M (unitObj 𝔛) n).hom ≫ (ρ_ (M.obj n)).hom := by
  change (𝔛.ι n)^*.map (ρ_ (M.obj (n + 1))).hom ≫ (M.transitionIso n).hom =
    (δ (𝔛.ι n)^* (M.obj (n + 1)) (𝟙_ (𝔛.X (n + 1)).Modules) ≫
      ((M.transitionIso n).hom ⊗ₘ (Scheme.Modules.pullbackObjUnitIso (𝔛.ι n)).hom)) ≫
    (ρ_ (M.obj n)).hom
  rw [← Scheme.Modules.pullback_η, ← Functor.OplaxMonoidal.right_unitality_hom_assoc,
    Category.assoc, tensorHom_def', Category.assoc, MonoidalCategory.rightUnitor_naturality]

/-- Levelwise monoidal category data on `CoherentFormalModule 𝔛`. -/
noncomputable instance instMonoidalCategoryStruct (𝔛 : AdicThickeningSystem.{u}) :
    MonoidalCategoryStruct (CoherentFormalModule 𝔛) where
  tensorObj := tensorObj
  whiskerLeft M _ _ g := ⟨fun n ↦ M.obj n ◁ g.app n, whiskerLeft_naturality M g⟩
  whiskerRight f N := ⟨fun n ↦ f.app n ▷ N.obj n, whiskerRight_naturality f N⟩
  tensorHom f g := ⟨fun n ↦ f.app n ⊗ₘ g.app n, tensorHom_naturality f g⟩
  tensorUnit := unitObj 𝔛
  associator L M N :=
    isoMk (fun n ↦ α_ (L.obj n) (M.obj n) (N.obj n)) (associator_naturality_transition L M N)
  leftUnitor M :=
    isoMk (fun n ↦ λ_ (M.obj n)) (leftUnitor_naturality_transition M)
  rightUnitor M :=
    isoMk (fun n ↦ ρ_ (M.obj n)) (rightUnitor_naturality_transition M)

@[simp, grind =] theorem tensorUnit_obj (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    (𝟙_ (CoherentFormalModule 𝔛)).obj n = 𝟙_ (𝔛.X n).Modules := rfl

@[simp, grind =] theorem tensorUnit_transitionIso (𝔛 : AdicThickeningSystem.{u}) (n : ℕ) :
    (𝟙_ (CoherentFormalModule 𝔛)).transitionIso n = Scheme.Modules.pullbackObjUnitIso (𝔛.ι n) := rfl

@[simp, grind =] theorem tensor_obj (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (M ⊗ N).obj n = M.obj n ⊗ N.obj n := rfl

@[simp, grind =] theorem tensor_transitionIso (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (M ⊗ N).transitionIso n = tensorTransitionIso M N n := rfl

@[simp, grind =] theorem tensorHom_app {M₁ N₁ M₂ N₂ : CoherentFormalModule 𝔛}
    (f : M₁ ⟶ N₁) (g : M₂ ⟶ N₂) (n : ℕ) : (f ⊗ₘ g).app n = f.app n ⊗ₘ g.app n := rfl

@[simp, grind =] theorem whiskerLeft_app (M : CoherentFormalModule 𝔛)
    {N₁ N₂ : CoherentFormalModule 𝔛} (g : N₁ ⟶ N₂) (n : ℕ) :
    (M ◁ g).app n = M.obj n ◁ g.app n := rfl

@[simp, grind =] theorem whiskerRight_app {M₁ M₂ : CoherentFormalModule 𝔛}
    (f : M₁ ⟶ M₂) (N : CoherentFormalModule 𝔛) (n : ℕ) :
    (f ▷ N).app n = f.app n ▷ N.obj n := rfl

@[simp, grind =] theorem associator_hom_app (L M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (α_ L M N).hom.app n = (α_ (L.obj n) (M.obj n) (N.obj n)).hom :=
  isoMk_hom_app _ _ n

@[simp, grind =] theorem associator_inv_app (L M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (α_ L M N).inv.app n = (α_ (L.obj n) (M.obj n) (N.obj n)).inv :=
  isoMk_inv_app _ _ n

@[simp, grind =] theorem leftUnitor_hom_app (M : CoherentFormalModule 𝔛) (n : ℕ) :
    (λ_ M).hom.app n = (λ_ (M.obj n)).hom :=
  isoMk_hom_app _ _ n

@[simp, grind =] theorem leftUnitor_inv_app (M : CoherentFormalModule 𝔛) (n : ℕ) :
    (λ_ M).inv.app n = (λ_ (M.obj n)).inv :=
  isoMk_inv_app _ _ n

@[simp, grind =] theorem rightUnitor_hom_app (M : CoherentFormalModule 𝔛) (n : ℕ) :
    (ρ_ M).hom.app n = (ρ_ (M.obj n)).hom :=
  isoMk_hom_app _ _ n

@[simp, grind =] theorem rightUnitor_inv_app (M : CoherentFormalModule 𝔛) (n : ℕ) :
    (ρ_ M).inv.app n = (ρ_ (M.obj n)).inv :=
  isoMk_inv_app _ _ n

/-- `CoherentFormalModule 𝔛` is a monoidal category under levelwise tensor product and
structure-sheaf unit. -/
noncomputable instance instMonoidalCategory (𝔛 : AdicThickeningSystem.{u}) :
    MonoidalCategory (CoherentFormalModule 𝔛) where
  tensorHom_def f g := hom_ext fun n ↦ MonoidalCategory.tensorHom_def (f.app n) (g.app n)
  id_tensorHom_id M N := hom_ext fun n ↦ MonoidalCategory.id_tensorHom_id (M.obj n) (N.obj n)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    hom_ext fun n ↦ MonoidalCategory.tensorHom_comp_tensorHom (f₁.app n) (f₂.app n) (g₁.app n)
      (g₂.app n)
  whiskerLeft_id M N := hom_ext fun n ↦ MonoidalCategory.whiskerLeft_id (M.obj n) (N.obj n)
  id_whiskerRight M N := hom_ext fun n ↦ MonoidalCategory.id_whiskerRight (M.obj n) (N.obj n)
  associator_naturality f₁ f₂ f₃ := hom_ext fun n ↦ by
    simp only [comp_app, tensorHom_app, associator_hom_app]
    exact MonoidalCategory.associator_naturality (f₁.app n) (f₂.app n) (f₃.app n)
  leftUnitor_naturality f := hom_ext fun n ↦ by
    simp only [comp_app, whiskerLeft_app, tensorUnit_obj, leftUnitor_hom_app]
    exact MonoidalCategory.leftUnitor_naturality (f.app n)
  rightUnitor_naturality f := hom_ext fun n ↦ by
    simp only [comp_app, whiskerRight_app, tensorUnit_obj, rightUnitor_hom_app]
    exact MonoidalCategory.rightUnitor_naturality (f.app n)
  pentagon W X Y Z := hom_ext fun n ↦ by
    simp only [comp_app, whiskerRight_app, whiskerLeft_app, tensor_obj, associator_hom_app]
    exact MonoidalCategory.pentagon (W.obj n) (X.obj n) (Y.obj n) (Z.obj n)
  triangle X Y := hom_ext fun n ↦ by
    simp only [comp_app, whiskerLeft_app, whiskerRight_app, tensorUnit_obj, associator_hom_app,
      leftUnitor_hom_app, rightUnitor_hom_app]
    exact MonoidalCategory.triangle (X.obj n) (Y.obj n)

/-- Compatibility of `tensorTransitionIso` with the levelwise braiding isomorphisms. -/
theorem braiding_naturality_transition (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (𝔛.ι n)^*.map (β_ (M.obj (n + 1)) (N.obj (n + 1))).hom ≫ (tensorTransitionIso N M n).hom =
      (tensorTransitionIso M N n).hom ≫ (β_ (M.obj n) (N.obj n)).hom := by
  rw [tensorTransitionIso_hom, tensorTransitionIso_hom,
    Scheme.Modules.pullback_map_braiding_hom_comp_δ_assoc, Category.assoc,
    ← BraidedCategory.braiding_naturality]

/-- The levelwise symmetry isomorphism `M ⊗ N ≅ N ⊗ M` of coherent formal modules. -/
noncomputable def braidingIso (M N : CoherentFormalModule 𝔛) : M ⊗ N ≅ N ⊗ M :=
  isoMk (fun n ↦ β_ (M.obj n) (N.obj n)) (braiding_naturality_transition M N)

/-- Explicit characterization of `braidingIso` at level `n`. -/
@[simp, grind =] theorem braidingIso_hom_app (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (braidingIso M N).hom.app n = (β_ (M.obj n) (N.obj n)).hom :=
  isoMk_hom_app _ _ n

/-- Levelwise braiding on `CoherentFormalModule 𝔛`. -/
noncomputable instance instBraidedCategory (𝔛 : AdicThickeningSystem.{u}) :
    BraidedCategory (CoherentFormalModule 𝔛) where
  braiding := braidingIso
  braiding_naturality_right M _ _ f := hom_ext fun n ↦ by
    simp only [comp_app, whiskerLeft_app, whiskerRight_app, braidingIso_hom_app]
    exact BraidedCategory.braiding_naturality_right (M.obj n) (f.app n)
  braiding_naturality_left f N := hom_ext fun n ↦ by
    simp only [comp_app, whiskerLeft_app, whiskerRight_app, braidingIso_hom_app]
    exact BraidedCategory.braiding_naturality_left (f.app n) (N.obj n)
  hexagon_forward L M N := hom_ext fun n ↦ by
    simp only [comp_app, whiskerLeft_app, whiskerRight_app, braidingIso_hom_app, tensor_obj,
      associator_hom_app]
    exact BraidedCategory.hexagon_forward (L.obj n) (M.obj n) (N.obj n)
  hexagon_reverse L M N := hom_ext fun n ↦ by
    simp only [comp_app, whiskerLeft_app, whiskerRight_app, braidingIso_hom_app, tensor_obj,
      associator_inv_app]
    exact BraidedCategory.hexagon_reverse (L.obj n) (M.obj n) (N.obj n)

@[simp, grind =] theorem braiding_hom_app (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (β_ M N).hom.app n = (β_ (M.obj n) (N.obj n)).hom :=
  isoMk_hom_app _ _ n

@[simp, grind =] theorem braiding_inv_app (M N : CoherentFormalModule 𝔛) (n : ℕ) :
    (β_ M N).inv.app n = (β_ (M.obj n) (N.obj n)).inv :=
  isoMk_inv_app _ _ n

/-- `CoherentFormalModule 𝔛` is a symmetric monoidal category. -/
noncomputable instance instSymmetricCategory (𝔛 : AdicThickeningSystem.{u}) :
    SymmetricCategory (CoherentFormalModule 𝔛) where
  symmetry M N := hom_ext fun n ↦ by
    simp only [comp_app, id_app, tensor_obj, braiding_hom_app]
    exact SymmetricCategory.symmetry (M.obj n) (N.obj n)

end UnitAndTensor

/-! ### Part 3: Strong symmetric monoidal pullback along arbitrary morphisms -/

section MonoidalPullback

variable {𝔛 𝔜 : AdicThickeningSystem.{u}}

private lemma pullbackUnit_square {X₀ X₁ Y₀ Y₁ : Scheme.{u}}
    (i : X₀ ⟶ X₁) (j : Y₀ ⟶ Y₁) (f₀ : X₀ ⟶ Y₀) (f₁ : X₁ ⟶ Y₁) (hf : i ≫ f₁ = f₀ ≫ j) :
    i^*.map (Scheme.Modules.pullbackObjUnitIso f₁).hom ≫
        (Scheme.Modules.pullbackObjUnitIso i).hom =
      ((pbComp i f₁).hom.app (𝟙_ Y₁.Modules) ≫
        (pbCongr hf).hom.app (𝟙_ Y₁.Modules) ≫
        (pbComp f₀ j).inv.app (𝟙_ Y₁.Modules) ≫
        f₀^*.map (Scheme.Modules.pullbackObjUnitIso j).hom) ≫
        (Scheme.Modules.pullbackObjUnitIso f₀).hom := by
  simp only [Category.assoc]
  rw [Scheme.Modules.pullbackObjUnitIso_comp, Scheme.Modules.pullbackObjUnitIso_congr hf,
    ← Scheme.Modules.pullbackObjUnitIso_comp, Iso.hom_inv_id_app_assoc]

private lemma pullbackTensor_square {X₀ X₁ Y₀ Y₁ : Scheme.{u}}
    (i : X₀ ⟶ X₁) (j : Y₀ ⟶ Y₁) (f₀ : X₀ ⟶ Y₀) (f₁ : X₁ ⟶ Y₁) (hf : i ≫ f₁ = f₀ ≫ j)
    {M₁ N₁ : Y₁.Modules} {M₀ N₀ : Y₀.Modules}
    (τM : j^*.obj M₁ ⟶ M₀) (τN : j^*.obj N₁ ⟶ N₀) :
    i^*.map (δ f₁^* M₁ N₁) ≫ δ i^* (f₁^*.obj M₁) (f₁^*.obj N₁) ≫
        (((pbComp i f₁).hom.app M₁ ≫ (pbCongr hf).hom.app M₁ ≫
            (pbComp f₀ j).inv.app M₁ ≫ f₀^*.map τM) ⊗ₘ
          ((pbComp i f₁).hom.app N₁ ≫ (pbCongr hf).hom.app N₁ ≫
            (pbComp f₀ j).inv.app N₁ ≫ f₀^*.map τN)) =
      ((pbComp i f₁).hom.app (M₁ ⊗ N₁) ≫ (pbCongr hf).hom.app (M₁ ⊗ N₁) ≫
          (pbComp f₀ j).inv.app (M₁ ⊗ N₁) ≫
          f₀^*.map (δ j^* M₁ N₁ ≫ (τM ⊗ₘ τN))) ≫
        δ f₀^* M₀ N₀ := by
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural]
  have hcomp : (pbComp f₀ j).inv.app (M₁ ⊗ N₁) ≫
      f₀^*.map (δ j^* M₁ N₁) ≫ δ f₀^* (j^*.obj M₁) (j^*.obj N₁) =
      δ (f₀ ≫ j)^* M₁ N₁ ≫
        ((pbComp f₀ j).inv.app M₁ ⊗ₘ (pbComp f₀ j).inv.app N₁) := by
    rw [Scheme.Modules.pullback_comp_δ, Category.assoc, Category.assoc, Category.assoc,
      tensorHom_comp_tensorHom, Iso.hom_inv_id_app, Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]
    rw [id_tensorHom_id, Category.comp_id]
  rw [reassoc_of% hcomp,
    Scheme.Modules.pullbackCongr_hom_app_comp_δ_assoc (f := i ≫ f₁) (f' := f₀ ≫ j) hf,
    TauCeti.AlgebraicGeometry.pullbackComp_hom_app_comp_δ_assoc]
  simp only [tensorHom_comp_tensorHom]

/-- Canonical unit isomorphism `(pullback f).obj (𝟙_ (CoherentFormalModule 𝔜)) ≅
𝟙_ (CoherentFormalModule 𝔛)` for any morphism `f : 𝔛 ⟶ 𝔜` of adic thickening systems. -/
noncomputable def pullbackUnitIso (f : 𝔛 ⟶ 𝔜) :
    (pullback f).obj (𝟙_ (CoherentFormalModule 𝔜)) ≅ 𝟙_ (CoherentFormalModule 𝔛) :=
  isoMk (fun n ↦ Scheme.Modules.pullbackObjUnitIso (f.app n)) fun n ↦
    pullbackUnit_square (𝔛.ι n) (𝔜.ι n) (f.app n) (f.app (n + 1)) (f.naturality n)

/-- Explicit characterization of `pullbackUnitIso` at level `n`. -/
@[simp, grind =] theorem pullbackUnitIso_hom_app (f : 𝔛 ⟶ 𝔜) (n : ℕ) :
    (pullbackUnitIso f).hom.app n = (Scheme.Modules.pullbackObjUnitIso (f.app n)).hom :=
  isoMk_hom_app _ _ n

@[simp, grind =] theorem pullbackUnitIso_inv_app (f : 𝔛 ⟶ 𝔜) (n : ℕ) :
    (pullbackUnitIso f).inv.app n = (Scheme.Modules.pullbackObjUnitIso (f.app n)).inv :=
  isoMk_inv_app _ _ n

private noncomputable def pullbackTensorLevelIso (f : 𝔛 ⟶ 𝔜)
    (M N : CoherentFormalModule 𝔜) (n : ℕ) :
    ((pullback f).obj (M ⊗ N)).obj n ≅ ((pullback f).obj M ⊗ (pullback f).obj N).obj n :=
  have : (M.obj n).IsQuasicoherent :=
    SheafOfModules.instIsQuasicoherentOfIsFinitePresentation (M.obj n)
  @asIso _ _ _ _ (δ (f.app n)^* (M.obj n) (N.obj n))
    (Scheme.Modules.isIso_pullback_δ_of_isQuasicoherent (f.app n) (M.obj n) (N.obj n))

/-- Canonical tensor comparison isomorphism `(pullback f).obj (M ⊗ N) ≅
(pullback f).obj M ⊗ (pullback f).obj N` for any morphism `f : 𝔛 ⟶ 𝔜` of adic thickening systems. -/
noncomputable def pullbackTensorIso (f : 𝔛 ⟶ 𝔜) (M N : CoherentFormalModule 𝔜) :
    (pullback f).obj (M ⊗ N) ≅ (pullback f).obj M ⊗ (pullback f).obj N :=
  isoMk (pullbackTensorLevelIso f M N) fun n ↦ by
    change (𝔛.ι n)^*.map (δ (f.app (n + 1))^* (M.obj (n + 1)) (N.obj (n + 1))) ≫
        (tensorTransitionIso ((pullback f).obj M) ((pullback f).obj N) n).hom =
      (pullbackTransitionIso f (M ⊗ N) n).hom ≫ δ (f.app n)^* (M.obj n) (N.obj n)
    rw [tensorTransitionIso_hom]
    exact pullbackTensor_square (𝔛.ι n) (𝔜.ι n) (f.app n) (f.app (n + 1)) (f.naturality n)
      (M.transitionIso n).hom (N.transitionIso n).hom

/-- Explicit characterization of `pullbackTensorIso` at level `n`. -/
@[simp, grind =] theorem pullbackTensorIso_hom_app (f : 𝔛 ⟶ 𝔜)
    (M N : CoherentFormalModule 𝔜) (n : ℕ) :
    (pullbackTensorIso f M N).hom.app n = δ (f.app n)^* (M.obj n) (N.obj n) :=
  isoMk_hom_app (pullbackTensorLevelIso f M N) _ n

@[simp, grind =] theorem pullbackTensorIso_inv_app (f : 𝔛 ⟶ 𝔜)
    (M N : CoherentFormalModule 𝔜) (n : ℕ) :
    (pullbackTensorIso f M N).inv.app n =
      (have : (M.obj n).IsQuasicoherent :=
        SheafOfModules.instIsQuasicoherentOfIsFinitePresentation (M.obj n)
      @inv _ _ _ _ (δ (f.app n)^* (M.obj n) (N.obj n))
        (Scheme.Modules.isIso_pullback_δ_of_isQuasicoherent (f.app n) (M.obj n) (N.obj n))) :=
  isoMk_inv_app (pullbackTensorLevelIso f M N) _ n

/-- Pullback of coherent formal modules along any `f : 𝔛 ⟶ 𝔜` is oplax monoidal, with unit and
tensor comparisons `pullbackUnitIso` and `pullbackTensorIso`. -/
noncomputable instance instOplaxMonoidalPullback (f : 𝔛 ⟶ 𝔜) :
    (pullback f).OplaxMonoidal where
  η := (pullbackUnitIso f).hom
  δ M N := (pullbackTensorIso f M N).hom
  δ_natural_left φ M := hom_ext fun n ↦ by
    simp only [comp_app, whiskerRight_app, pullback_map_app, pullbackTensorIso_hom_app]
    exact Functor.OplaxMonoidal.δ_natural_left (f.app n)^* (φ.app n) (M.obj n)
  δ_natural_right M φ := hom_ext fun n ↦ by
    simp only [comp_app, whiskerLeft_app, pullback_map_app, pullbackTensorIso_hom_app]
    exact Functor.OplaxMonoidal.δ_natural_right (f.app n)^* (M.obj n) (φ.app n)
  oplax_associativity L M N := hom_ext fun n ↦ by
    simp only [comp_app, whiskerRight_app, whiskerLeft_app, pullback_map_app,
      tensor_obj, associator_hom_app, pullbackTensorIso_hom_app]
    exact Functor.OplaxMonoidal.oplax_associativity (f.app n)^* (L.obj n) (M.obj n) (N.obj n)
  oplax_left_unitality M := hom_ext fun n ↦ by
    simp only [comp_app, whiskerRight_app, pullback_map_app, tensorUnit_obj,
      leftUnitor_inv_app, pullbackTensorIso_hom_app, pullbackUnitIso_hom_app,
      ← Scheme.Modules.pullback_η]
    exact Functor.OplaxMonoidal.oplax_left_unitality (f.app n)^* (M.obj n)
  oplax_right_unitality M := hom_ext fun n ↦ by
    simp only [comp_app, whiskerLeft_app, pullback_map_app, tensorUnit_obj,
      rightUnitor_inv_app, pullbackTensorIso_hom_app, pullbackUnitIso_hom_app,
      ← Scheme.Modules.pullback_η]
    exact Functor.OplaxMonoidal.oplax_right_unitality (f.app n)^* (M.obj n)

/-- Pullback of coherent formal modules along any `f : 𝔛 ⟶ 𝔜` is strong monoidal. -/
noncomputable instance instMonoidalPullback (f : 𝔛 ⟶ 𝔜) : (pullback f).Monoidal := by
  have : IsIso (η (pullback f)) := inferInstanceAs (IsIso (pullbackUnitIso f).hom)
  have (M N : CoherentFormalModule 𝔜) : IsIso (δ (pullback f) M N) :=
    inferInstanceAs (IsIso (pullbackTensorIso f M N).hom)
  exact Functor.Monoidal.ofOplaxMonoidal (pullback f)

@[simp, grind =] theorem pullback_η_app (f : 𝔛 ⟶ 𝔜) (n : ℕ) :
    (η (pullback f)).app n = (Scheme.Modules.pullbackObjUnitIso (f.app n)).hom :=
  pullbackUnitIso_hom_app f n

@[simp, grind =] theorem pullback_δ_app (f : 𝔛 ⟶ 𝔜) (M N : CoherentFormalModule 𝔜) (n : ℕ) :
    (δ (pullback f) M N).app n = δ (f.app n)^* (M.obj n) (N.obj n) :=
  pullbackTensorIso_hom_app f M N n

/-- The forward unit comparison of `pullback f` is `(pullbackUnitIso f).inv`. -/
theorem pullback_ε_eq (f : 𝔛 ⟶ 𝔜) : ε (pullback f) = (pullbackUnitIso f).inv := by
  refine (Iso.comp_hom_eq_id (pullbackUnitIso f)).mp ?_
  exact Functor.Monoidal.ε_η (pullback f)

/-- The forward tensor comparison of `pullback f` is `(pullbackTensorIso f M N).inv`. -/
theorem pullback_μ_eq (f : 𝔛 ⟶ 𝔜) (M N : CoherentFormalModule 𝔜) :
    μ (pullback f) M N = (pullbackTensorIso f M N).inv := by
  refine (Iso.comp_hom_eq_id (pullbackTensorIso f M N)).mp ?_
  exact Functor.Monoidal.μ_δ (pullback f) M N

@[simp, grind =] theorem pullback_ε_app (f : 𝔛 ⟶ 𝔜) (n : ℕ) :
    (ε (pullback f)).app n = (Scheme.Modules.pullbackObjUnitIso (f.app n)).inv := by
  rw [pullback_ε_eq, pullbackUnitIso_inv_app]

@[simp, grind =] theorem pullback_μ_app (f : 𝔛 ⟶ 𝔜) (M N : CoherentFormalModule 𝔜) (n : ℕ) :
    (μ (pullback f) M N).app n =
      (have : (M.obj n).IsQuasicoherent :=
        SheafOfModules.instIsQuasicoherentOfIsFinitePresentation (M.obj n)
      @inv _ _ _ _ (δ (f.app n)^* (M.obj n) (N.obj n))
        (Scheme.Modules.isIso_pullback_δ_of_isQuasicoherent (f.app n) (M.obj n) (N.obj n))) := by
  rw [pullback_μ_eq, pullbackTensorIso_inv_app]

/-- Pullback of coherent formal modules along any `f : 𝔛 ⟶ 𝔜` is strong symmetric monoidal. -/
noncomputable instance instBraidedPullback (f : 𝔛 ⟶ 𝔜) : (pullback f).Braided where
  braided M N := by
    rw [← cancel_epi (δ (pullback f) M N), Functor.Monoidal.δ_μ_assoc,
      ← cancel_mono (δ (pullback f) N M), Category.assoc, Category.assoc,
      Functor.Monoidal.μ_δ, Category.comp_id]
    refine hom_ext fun n ↦ ?_
    simp only [comp_app, pullback_map_app, braiding_hom_app, pullback_δ_app]
    exact Scheme.Modules.pullback_map_braiding_hom_comp_δ (f.app n) (M.obj n) (N.obj n)

end MonoidalPullback

/-! ### Part 4: Non-vacuity witnesses on nontrivial carriers -/

section NonVacuity

private lemma not_isZero_unit_spec (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsZero (𝟙_ (Spec (CommRingCat.of R)).Modules) := by
  intro hunit
  let S := Spec (CommRingCat.of R)
  have hsmul : Scheme.Modules.globalSectionsSmul (𝟙_ S.Modules) (1 : Γ(S, ⊤)) =
      Scheme.Modules.globalSectionsSmul (𝟙_ S.Modules) (0 : Γ(S, ⊤)) := by
    rw [Scheme.Modules.globalSectionsSmul_one, Scheme.Modules.globalSectionsSmul_zero]
    exact hunit.eq_of_src _ _
  have happ := congrArg (fun f : 𝟙_ S.Modules ⟶ 𝟙_ S.Modules ↦
    (Scheme.Modules.Hom.app f (⊤ : S.Opens)) (1 : Γ(S, ⊤))) hsmul
  simp only [Scheme.Modules.globalSectionsSmul_app, map_one, map_zero] at happ
  have h10 : ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (1 : R)) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv (0 : R) := by rw [map_one, map_zero]; exact happ
  exact one_ne_zero ((ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv).1 h10)

/-- Non-vacuity witness: over any nontrivial commutative ring `R`, the monoidal unit of coherent
formal modules on the constant system `AdicThickeningSystem.ofScheme.obj (Spec R)` is nonzero. -/
theorem not_isZero_unitObj_ofScheme (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsZero (𝟙_ (CoherentFormalModule
      (AdicThickeningSystem.ofScheme.obj (Spec (CommRingCat.of R))))) := fun h ↦
  not_isZero_unit_spec R ((isZero_iff_forall_isZero_obj _).mp h 0)

/-- Non-vacuity witness: for any ideal `I` in a commutative ring `R` with nontrivial quotient
`R ⧸ I`, the monoidal unit of coherent formal modules on `AdicThickeningSystem.spf I` is nonzero. -/
theorem not_isZero_unitObj_spf (R : Type u) [CommRing R] (I : Ideal R) [Nontrivial (R ⧸ I)] :
    ¬ IsZero (𝟙_ (CoherentFormalModule (AdicThickeningSystem.spf I))) := fun h ↦
  have : Nontrivial (R ⧸ I ^ 1) := (Ideal.quotEquivOfEq (pow_one I)).symm.injective.nontrivial
  not_isZero_unit_spec (R ⧸ I ^ 1) ((isZero_iff_forall_isZero_obj _).mp h 0)

end NonVacuity

end TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule

end
