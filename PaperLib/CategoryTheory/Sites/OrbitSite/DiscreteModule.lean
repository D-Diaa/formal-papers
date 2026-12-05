module

public import PaperLib.CategoryTheory.Sites.OrbitSite.DiscreteRing
public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import TauCeti.CategoryTheory.Sites.CommRingCat

import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Discrete Skew-Group Modules and Artin's Equivalence on the Orbit Site

This module develops discrete modules over the skew group ring $A * G$
(`SkewMonoidAlgebra A G`), the category `CategoryTheory.DiscreteSkewModCat` of discrete
$AG$-modules, the ring sheaf `CategoryTheory.OrbitSite.ringSheaf` on $(\mathcal{O}_G,
J_{\mathrm{at}})$, and Artin's equivalence (`CategoryTheory.discreteSkewModEquivSheafOfModules`)
between `DiscreteSkewModCat G A` and `SheafOfModules (OrbitSite.ringSheaf G ℋ A)`:

It establishes `CategoryTheory.IsDiscreteSkewModule`, semilinear $G$-action constructors,
the fixed-submodule functor `discreteSkewModToSheafOfModules`, the directed colimit functor
`sheafOfModulesToDiscreteSkewMod` via `SkewOrbitColimit`, Artin's equivalence
`discreteSkewModEquivSheafOfModules`, and a nontrivial swap witness.

## Main declarations

- `CategoryTheory.IsDiscreteSkewModule`, `CategoryTheory.isDiscreteSkewModule_iff`,
  `SkewMonoidAlgebra.inducedModule`, `SkewMonoidAlgebra.inducedDistribMulAction`,
  `SkewMonoidAlgebra.moduleOfSemilinear`, `SkewMonoidAlgebra.fixedSubgroup`.
- `CategoryTheory.DiscreteSkewModCat`, `CategoryTheory.OrbitSite.ringSheaf`,
  `CategoryTheory.SkewOrbitColimit`, `CategoryTheory.discreteSkewModToSheafOfModules`,
  `CategoryTheory.sheafOfModulesToDiscreteSkewMod`,
  `CategoryTheory.discreteSkewModEquivSheafOfModules`.
- `CategoryTheory.exists_nontrivial_discreteSkewMod_swap`.
-/

@[expose] public section

universe w v v₁ v₂ u u₁ u₂

namespace CategoryTheory

open Opposite

/-! ### 1. Discrete `SkewMonoidAlgebra A G`-Modules -/

section IsDiscreteSkewModule

/-- A module `V` over the skew group ring `SkewMonoidAlgebra A G` is *discrete* if for every
`v : V`, the stabilizer `{g : G | SkewMonoidAlgebra.single g 1 • v = v}` is open in `G`. -/
class IsDiscreteSkewModule (G A V : Type*) [Group G] [TopologicalSpace G]
    [CommRing A] [MulSemiringAction G A] [AddCommGroup V]
    [Module (SkewMonoidAlgebra A G) V] : Prop where
  /-- The stabilizer of each vector under `G` embedded via `single · 1` is open in `G`. -/
  isOpen_stabilizer : ∀ v : V, IsOpen {g : G | SkewMonoidAlgebra.single g (1 : A) • v = v}

/-- Unfolding characterization of `CategoryTheory.IsDiscreteSkewModule`. -/
@[grind =]
theorem isDiscreteSkewModule_iff (G A V : Type*) [Group G] [TopologicalSpace G]
    [CommRing A] [MulSemiringAction G A] [AddCommGroup V]
    [Module (SkewMonoidAlgebra A G) V] :
    IsDiscreteSkewModule G A V ↔
      ∀ v : V, IsOpen {g : G | SkewMonoidAlgebra.single g (1 : A) • v = v} :=
  ⟨fun h ↦ h.isOpen_stabilizer, fun h ↦ ⟨h⟩⟩

/-- Under a discrete topology on `G`, every `SkewMonoidAlgebra A G`-module is discrete. -/
instance instIsDiscreteSkewModuleOfDiscreteTopology (G A V : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [CommRing A] [MulSemiringAction G A] [AddCommGroup V]
    [Module (SkewMonoidAlgebra A G) V] :
    IsDiscreteSkewModule G A V where
  isOpen_stabilizer _ := isOpen_discrete _

/-- Under a discrete skew module and cofinal open subgroups `ℋ`, every `v : V` is fixed by some
`H : OrbitObj G ℋ`. -/
theorem IsDiscreteSkewModule.exists_le_stabilizer {G : Type u} [Group G] [TopologicalSpace G]
    {ℋ : Set (Subgroup G)} [IsCofinalOpenSubgroups ℋ] {A V : Type*} [CommRing A]
    [MulSemiringAction G A] [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V]
    [hV : IsDiscreteSkewModule G A V] (v : V) :
    ∃ H : OrbitObj G ℋ, ∀ h ∈ H.subgroup, SkewMonoidAlgebra.single h (1 : A) • v = v := by
  let stab : Subgroup G :=
    { carrier := {g : G | SkewMonoidAlgebra.single g (1 : A) • v = v}
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
        change SkewMonoidAlgebra.single (g₁ * g₂) (1 : A) • v = v
        have hmul : SkewMonoidAlgebra.single (g₁ * g₂) (1 : A) =
            SkewMonoidAlgebra.single g₁ (1 : A) * SkewMonoidAlgebra.single g₂ (1 : A) := by
          rw [SkewMonoidAlgebra.single_mul_single, smul_one, mul_one]
        rw [hmul, mul_smul, h₂, h₁]
      one_mem' := by
        change SkewMonoidAlgebra.single (1 : G) (1 : A) • v = v
        rw [← SkewMonoidAlgebra.one_def, one_smul]
      inv_mem' := fun {g} hg ↦ by
        change SkewMonoidAlgebra.single g⁻¹ (1 : A) • v = v
        have hinv : SkewMonoidAlgebra.single g⁻¹ (1 : A) *
            SkewMonoidAlgebra.single g (1 : A) = 1 := by
          rw [SkewMonoidAlgebra.single_mul_single, smul_one, mul_one, inv_mul_cancel,
            ← SkewMonoidAlgebra.one_def]
        calc SkewMonoidAlgebra.single g⁻¹ (1 : A) • v
            = SkewMonoidAlgebra.single g⁻¹ (1 : A) • (SkewMonoidAlgebra.single g (1 : A) • v) := by
                rw [hg]
          _ = (SkewMonoidAlgebra.single g⁻¹ (1 : A) *
                SkewMonoidAlgebra.single g (1 : A)) • v := (mul_smul _ _ _).symm
          _ = v := by rw [hinv, one_smul] }
  obtain ⟨H, hH⟩ := OrbitObj.exists_le_of_isOpen (ℋ := ℋ) stab (hV.isOpen_stabilizer v)
  exact ⟨H, fun h hh ↦ hH hh⟩

end IsDiscreteSkewModule

end CategoryTheory

namespace SkewMonoidAlgebra

section InducedAndConverse

/-- Induced `A`-module structure on a `SkewMonoidAlgebra A G`-module via `singleOneRingHom`. -/
@[instance_reducible]
noncomputable def inducedModule (G A V : Type*) [Monoid G] [Semiring A] [MulSemiringAction G A]
    [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V] : Module A V :=
  Module.compHom V (SkewMonoidAlgebra.singleOneRingHom : A →+* SkewMonoidAlgebra A G)

/-- Induced distributive `G`-action on a `SkewMonoidAlgebra A G`-module via `single · 1`. -/
@[instance_reducible]
noncomputable def inducedDistribMulAction (G A V : Type*) [Monoid G] [Semiring A]
    [MulSemiringAction G A] [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V] :
    DistribMulAction G V :=
  DistribMulAction.compHom V (SkewMonoidAlgebra.of A G)

/-- Scalar action of `inducedModule G A V` is `single 1 a • v`. -/
@[simp]
theorem inducedModule_smul (G A V : Type*) [Monoid G] [Semiring A] [MulSemiringAction G A]
    [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V] (a : A) (v : V) :
    (let _ := inducedModule G A V; a • v) = SkewMonoidAlgebra.single (1 : G) a • v := rfl

/-- Scalar action of `inducedDistribMulAction G A V` is `single g 1 • v`. -/
@[simp]
theorem inducedDistribMulAction_smul (G A V : Type*) [Monoid G] [Semiring A]
    [MulSemiringAction G A] [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V]
    (g : G) (v : V) :
    (let _ := inducedDistribMulAction G A V; g • v) =
      SkewMonoidAlgebra.single g (1 : A) • v := rfl

/-- Semilinearity relation `g • (a • v) = (g • a) • (g • v)` in any `SkewMonoidAlgebra A G`-module.
-/
theorem single_smul_single_one_smul {G A V : Type*} [Monoid G] [Semiring A] [MulSemiringAction G A]
    [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V] (g : G) (a : A) (v : V) :
    SkewMonoidAlgebra.single g (1 : A) • (SkewMonoidAlgebra.single (1 : G) a • v) =
      SkewMonoidAlgebra.single (1 : G) (g • a) • (SkewMonoidAlgebra.single g (1 : A) • v) := by
  rw [← mul_smul, ← mul_smul, single_mul_single, single_mul_single]
  simp only [mul_one, one_mul, smul_one]

private theorem single_smul_eq {G A V : Type*} [Monoid G] [Semiring A] [MulSemiringAction G A]
    [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V] (g : G) (a : A) (v : V) :
    SkewMonoidAlgebra.single g a • v =
      SkewMonoidAlgebra.single (1 : G) a • (SkewMonoidAlgebra.single g (1 : A) • v) := by
  rw [← mul_smul, single_mul_single, one_mul, one_smul, mul_one]

/-- Under `inducedDistribMulAction G A V`, `IsDiscreteSkewModule G A V` is equivalent to
`CategoryTheory.IsDiscreteAction G V`. -/
theorem isDiscreteSkewModule_iff_isDiscreteAction (G : Type u) (A V : Type*) [Group G]
    [TopologicalSpace G] [CommRing A] [MulSemiringAction G A] [AddCommGroup V]
    [Module (SkewMonoidAlgebra A G) V] :
    let _ := inducedDistribMulAction G A V
    CategoryTheory.IsDiscreteSkewModule G A V ↔ CategoryTheory.IsDiscreteAction G V := by
  dsimp only
  let _ := inducedDistribMulAction G A V
  rw [CategoryTheory.isDiscreteSkewModule_iff, CategoryTheory.isDiscreteAction_iff]
  rfl

/-- Converse constructor equipping an `A`-module `V` with a semilinear `DistribMulAction G V`
(`g • (a • v) = (g • a) • (g • v)`) with a `Module (SkewMonoidAlgebra A G) V` structure. -/
@[instance_reducible]
noncomputable def moduleOfSemilinear (G A V : Type*) [Monoid G] [Semiring A] [MulSemiringAction G A]
    [AddCommGroup V] [Module A V] [DistribMulAction G V]
    (h : ∀ (g : G) (a : A) (v : V), g • (a • v) = (g • a) • (g • v)) :
    Module (SkewMonoidAlgebra A G) V :=
  Module.compHom V
    (SkewMonoidAlgebra.liftNCRingHom (Module.toModuleEnd ℤ V)
      (DistribMulAction.toModuleEnd ℤ V) fun {a y} ↦
      LinearMap.ext fun v ↦ (h y a v).symm)

/-- Action of `single g a` under `SkewMonoidAlgebra.moduleOfSemilinear`. -/
@[simp]
theorem moduleOfSemilinear_single_smul (G A V : Type*) [Monoid G] [Semiring A]
    [MulSemiringAction G A] [AddCommGroup V] [Module A V] [DistribMulAction G V]
    (h : ∀ (g : G) (a : A) (v : V), g • (a • v) = (g • a) • (g • v))
    (g : G) (a : A) (v : V) :
    (moduleOfSemilinear G A V h).smul (SkewMonoidAlgebra.single g a) v = a • (g • v) := by
  change (SkewMonoidAlgebra.liftNCRingHom (Module.toModuleEnd ℤ V : A →+* Module.End ℤ V)
      (DistribMulAction.toModuleEnd ℤ V)
      (fun {x y} ↦ LinearMap.ext fun w ↦ (h y x w).symm) (SkewMonoidAlgebra.single g a)) v =
    a • (g • v)
  change (SkewMonoidAlgebra.liftNC
      ((Module.toModuleEnd ℤ V : A →+* Module.End ℤ V) : A →+ Module.End ℤ V)
      (DistribMulAction.toModuleEnd ℤ V) (SkewMonoidAlgebra.single g a)) v = a • (g • v)
  rw [SkewMonoidAlgebra.liftNC_single]
  rfl

/-- If `V` carries an `A`-module and a semilinear discrete `G`-action, then `moduleOfSemilinear`
yields a discrete skew module. -/
theorem isDiscreteSkewModule_of_semilinear (G : Type u) (A V : Type*) [Group G] [TopologicalSpace G]
    [CommRing A] [MulSemiringAction G A] [AddCommGroup V] [Module A V] [DistribMulAction G V]
    [hdisc : CategoryTheory.IsDiscreteAction G V]
    (h : ∀ (g : G) (a : A) (v : V), g • (a • v) = (g • a) • (g • v)) :
    let _ := moduleOfSemilinear G A V h
    CategoryTheory.IsDiscreteSkewModule G A V := by
  dsimp only
  let _ := moduleOfSemilinear G A V h
  rw [CategoryTheory.isDiscreteSkewModule_iff]
  intro v
  have heq : {g : G | SkewMonoidAlgebra.single g (1 : A) • v = v} =
      (MulAction.stabilizer G v : Set G) := by
    ext g
    change (moduleOfSemilinear G A V h).smul (SkewMonoidAlgebra.single g (1 : A)) v = v ↔
      g • v = v
    rw [moduleOfSemilinear_single_smul, one_smul]
  rw [heq]
  exact hdisc.isOpen_stabilizer v

/-- Lift an additive homomorphism preserving `single 1 a • ·` and `single g 1 • ·` to a
`SkewMonoidAlgebra A G`-linear map. -/
def linearMapOfSemilinear {G A V W : Type*} [Monoid G] [Semiring A] [MulSemiringAction G A]
    [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V]
    [AddCommGroup W] [Module (SkewMonoidAlgebra A G) W]
    (f : V →+ W)
    (ha : ∀ (a : A) (v : V), f (SkewMonoidAlgebra.single (1 : G) a • v) =
      SkewMonoidAlgebra.single (1 : G) a • f v)
    (hg : ∀ (g : G) (v : V), f (SkewMonoidAlgebra.single g (1 : A) • v) =
      SkewMonoidAlgebra.single g (1 : A) • f v) :
    V →ₗ[SkewMonoidAlgebra A G] W where
  toFun := f
  map_add' := f.map_add
  map_smul' r v := by
    induction r using SkewMonoidAlgebra.induction_on with
    | zero => simp
    | add r₁ r₂ ih₁ ih₂ => simp [add_smul, ih₁, ih₂]
    | single g a =>
      simp only [RingHom.id_apply]
      rw [SkewMonoidAlgebra.single_smul_eq, ha, hg, ← SkewMonoidAlgebra.single_smul_eq]

/-- Evaluating `linearMapOfSemilinear` on `v : V`. -/
@[simp]
theorem linearMapOfSemilinear_apply {G A V W : Type*} [Monoid G] [Semiring A]
    [MulSemiringAction G A] [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V]
    [AddCommGroup W] [Module (SkewMonoidAlgebra A G) W]
    (f : V →+ W)
    (ha : ∀ (a : A) (v : V), f (SkewMonoidAlgebra.single (1 : G) a • v) =
      SkewMonoidAlgebra.single (1 : G) a • f v)
    (hg : ∀ (g : G) (v : V), f (SkewMonoidAlgebra.single g (1 : A) • v) =
      SkewMonoidAlgebra.single g (1 : A) • f v) (v : V) :
    linearMapOfSemilinear f ha hg v = f v := rfl

section FixedSubgroup

/-- The `H`-fixed additive subgroup `V^H` of a `SkewMonoidAlgebra A G`-module `V`. -/
def fixedSubgroup (G A V : Type*) [Group G] [Semiring A] [MulSemiringAction G A]
    [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V] (H : Subgroup G) : AddSubgroup V where
  carrier := {v : V | ∀ h ∈ H, SkewMonoidAlgebra.single h (1 : A) • v = v}
  zero_mem' _ _ := smul_zero _
  add_mem' {v₁ v₂} hv₁ hv₂ h hh := by rw [smul_add, hv₁ h hh, hv₂ h hh]
  neg_mem' {v} hv h hh := by rw [smul_neg, hv h hh]

/-- Membership criterion for `SkewMonoidAlgebra.fixedSubgroup`. -/
@[simp]
theorem mem_fixedSubgroup_iff {G A V : Type*} [Group G] [Semiring A] [MulSemiringAction G A]
    [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V] {H : Subgroup G} {v : V} :
    v ∈ fixedSubgroup G A V H ↔ ∀ h ∈ H, SkewMonoidAlgebra.single h (1 : A) • v = v :=
  Iff.rfl

/-- `V^H` carries a canonical `A^H`-module structure via `(a, v) ↦ single 1 a • v`. -/
noncomputable instance instModuleFixedSubgroup (G A V : Type*) [Group G] [Ring A]
    [MulSemiringAction G A] [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V] (H : Subgroup G) :
    Module (FixedPoints.subring A H) (fixedSubgroup G A V H) where
  smul a v :=
    ⟨SkewMonoidAlgebra.single (1 : G) a.1 • v.1, fun h hh ↦ by
      have ha : h • a.1 = a.1 := a.2 ⟨h, hh⟩
      rw [single_smul_single_one_smul, ha, v.2 h hh]⟩
  one_smul v := Subtype.ext <| by
    change SkewMonoidAlgebra.single (1 : G) (1 : A) • v.1 = v.1
    rw [← SkewMonoidAlgebra.one_def, one_smul]
  mul_smul a b v := Subtype.ext <| by
    change SkewMonoidAlgebra.single (1 : G) (a.1 * b.1) • v.1 =
      SkewMonoidAlgebra.single (1 : G) a.1 • (SkewMonoidAlgebra.single (1 : G) b.1 • v.1)
    rw [← mul_smul, single_mul_single, mul_one, one_smul]
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul a b v := Subtype.ext <| by
    change SkewMonoidAlgebra.single (1 : G) (a.1 + b.1) • v.1 =
      SkewMonoidAlgebra.single (1 : G) a.1 • v.1 + SkewMonoidAlgebra.single (1 : G) b.1 • v.1
    rw [single_add, add_smul]
  zero_smul v := Subtype.ext <| by
    change SkewMonoidAlgebra.single (1 : G) (0 : A) • v.1 = 0
    rw [SkewMonoidAlgebra.single_zero, zero_smul]

/-- Underlying vector of `a • v` in `fixedSubgroup G A V H` is `single 1 a.1 • v.1`. -/
@[simp]
theorem coe_smul_fixedSubgroup {G A V : Type*} [Group G] [Ring A] [MulSemiringAction G A]
    [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V] {H : Subgroup G}
    (a : FixedPoints.subring A H) (v : fixedSubgroup G A V H) :
    ((a • v : fixedSubgroup G A V H) : V) = SkewMonoidAlgebra.single (1 : G) a.1 • v.1 := rfl

end FixedSubgroup

end InducedAndConverse

end SkewMonoidAlgebra

namespace CategoryTheory

open Opposite

/-! ### 2. The Category `DiscreteSkewModCat` and the Structure Ring Sheaf -/

section DiscreteSkewModCat

/-- The category of discrete modules over the skew group ring `SkewMonoidAlgebra A G`. -/
structure DiscreteSkewModCat (G : Type u) [Group G] [TopologicalSpace G]
    (A : Type u) [CommRing A] [MulSemiringAction G A] where
  _mkInternal ::
  /-- Underlying abelian group carrier. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module (SkewMonoidAlgebra A G) carrier]
  [isDiscrete : IsDiscreteSkewModule G A carrier]

attribute [instance] DiscreteSkewModCat.addCommGroup DiscreteSkewModCat.module
  DiscreteSkewModCat.isDiscrete

initialize_simps_projections DiscreteSkewModCat (-addCommGroup, -module)

namespace DiscreteSkewModCat

variable {G : Type u} [Group G] [TopologicalSpace G] {A : Type u} [CommRing A]
  [MulSemiringAction G A]

instance : CoeSort (DiscreteSkewModCat G A) (Type u) := ⟨DiscreteSkewModCat.carrier⟩

attribute [coe] DiscreteSkewModCat.carrier

/-- Construct an object in `DiscreteSkewModCat G A`. -/
abbrev of (V : Type u) [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V]
    [IsDiscreteSkewModule G A V] : DiscreteSkewModCat G A := ⟨V⟩

theorem coe_of (V : Type u) [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V]
    [IsDiscreteSkewModule G A V] : ((of V : DiscreteSkewModCat G A) : Type u) = V := rfl

theorem of_carrier (V : DiscreteSkewModCat G A) : (of V : DiscreteSkewModCat G A) = V := rfl

/-- Construct an object in `DiscreteSkewModCat G A` from a semilinear discrete `G`-action on an
`A`-module. -/
noncomputable def ofSemilinear (V : Type u) [AddCommGroup V] [Module A V] [DistribMulAction G V]
    [IsDiscreteAction G V]
    (h : ∀ (g : G) (a : A) (v : V), g • (a • v) = (g • a) • (g • v)) : DiscreteSkewModCat G A :=
  let _ : Module (SkewMonoidAlgebra A G) V := SkewMonoidAlgebra.moduleOfSemilinear G A V h
  let _ : IsDiscreteSkewModule G A V := SkewMonoidAlgebra.isDiscreteSkewModule_of_semilinear G A V h
  ⟨V⟩

/-- Morphisms in `DiscreteSkewModCat G A` are `SkewMonoidAlgebra A G`-linear maps. -/
@[ext]
structure Hom (V W : DiscreteSkewModCat G A) where
  _mkInternal ::
  /-- Underlying `SkewMonoidAlgebra A G`-linear map. -/
  hom' : V →ₗ[SkewMonoidAlgebra A G] W

noncomputable instance instCategory : Category (DiscreteSkewModCat G A) where
  Hom V W := Hom V W
  id _ := ⟨LinearMap.id⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

noncomputable instance instConcreteCategory :
    ConcreteCategory.{u} (DiscreteSkewModCat G A) (fun V W ↦ V →ₗ[SkewMonoidAlgebra A G] W) where
  hom := Hom.hom'
  ofHom f := ⟨f⟩

/-- Underlying `SkewMonoidAlgebra A G`-linear map of a morphism in `DiscreteSkewModCat G A`. -/
noncomputable abbrev Hom.hom {V W : DiscreteSkewModCat G A} (f : Hom V W) :
    V →ₗ[SkewMonoidAlgebra A G] W := ConcreteCategory.hom (C := DiscreteSkewModCat G A) f

/-- Lift a `SkewMonoidAlgebra A G`-linear map to a morphism in `DiscreteSkewModCat G A`. -/
noncomputable abbrev ofHom {V W : Type u} [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V]
    [IsDiscreteSkewModule G A V] [AddCommGroup W] [Module (SkewMonoidAlgebra A G) W]
    [IsDiscreteSkewModule G A W] (f : V →ₗ[SkewMonoidAlgebra A G] W) :
    (of V : DiscreteSkewModCat G A) ⟶ of W :=
  ConcreteCategory.ofHom (C := DiscreteSkewModCat G A) f

@[simp] theorem hom_id {V : DiscreteSkewModCat G A} : (𝟙 V : V ⟶ V).hom = LinearMap.id := rfl

theorem id_apply (V : DiscreteSkewModCat G A) (v : V) : (𝟙 V : V ⟶ V) v = v := by simp

@[simp] theorem hom_comp {V W Z : DiscreteSkewModCat G A} (f : V ⟶ W) (g : W ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

theorem comp_apply {V W Z : DiscreteSkewModCat G A} (f : V ⟶ W) (g : W ⟶ Z) (v : V) :
    (f ≫ g) v = g (f v) := by simp

@[ext] theorem hom_ext {V W : DiscreteSkewModCat G A} {f g : V ⟶ W} (hf : f.hom = g.hom) :
    f = g := Hom.ext hf

@[simp] theorem hom_ofHom {V W : Type u} [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V]
    [IsDiscreteSkewModule G A V] [AddCommGroup W] [Module (SkewMonoidAlgebra A G) W]
    [IsDiscreteSkewModule G A W] (f : V →ₗ[SkewMonoidAlgebra A G] W) :
    (ofHom (G := G) (A := A) f).hom = f := rfl

@[simp] theorem ofHom_hom {V W : DiscreteSkewModCat G A} (f : V ⟶ W) : ofHom f.hom = f := rfl

@[simp] theorem ofHom_id {V : Type u} [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V]
    [IsDiscreteSkewModule G A V] :
    ofHom (G := G) (A := A) LinearMap.id = 𝟙 (of V : DiscreteSkewModCat G A) := rfl

@[simp] theorem ofHom_comp {V W Z : Type u} [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V]
    [IsDiscreteSkewModule G A V] [AddCommGroup W] [Module (SkewMonoidAlgebra A G) W]
    [IsDiscreteSkewModule G A W] [AddCommGroup Z] [Module (SkewMonoidAlgebra A G) Z]
    [IsDiscreteSkewModule G A Z] (f : V →ₗ[SkewMonoidAlgebra A G] W)
    (g : W →ₗ[SkewMonoidAlgebra A G] Z) :
    ofHom (G := G) (A := A) (g.comp f) =
      ofHom (G := G) (A := A) f ≫ ofHom (G := G) (A := A) g := rfl

theorem ofHom_apply {V W : Type u} [AddCommGroup V] [Module (SkewMonoidAlgebra A G) V]
    [IsDiscreteSkewModule G A V] [AddCommGroup W] [Module (SkewMonoidAlgebra A G) W]
    [IsDiscreteSkewModule G A W] (f : V →ₗ[SkewMonoidAlgebra A G] W) (v : V) :
    ofHom (G := G) (A := A) f v = f v := rfl

noncomputable instance instInhabited : Inhabited (DiscreteSkewModCat G A) :=
  let _ : IsDiscreteSkewModule G A PUnit :=
    ⟨fun _ ↦ by
      have huniv : {g : G | SkewMonoidAlgebra.single g (1 : A) • (PUnit.unit : PUnit) =
          PUnit.unit} = Set.univ := Set.eq_univ_of_forall fun _ ↦ rfl
      rw [huniv]; exact isOpen_univ⟩
  ⟨⟨PUnit⟩⟩

/-- Construct an isomorphism in `DiscreteSkewModCat G A` from a `SkewMonoidAlgebra A G`-linear
equivalence. -/
noncomputable def isoOfLinearEquiv {V W : Type u} [AddCommGroup V]
    [Module (SkewMonoidAlgebra A G) V] [IsDiscreteSkewModule G A V] [AddCommGroup W]
    [Module (SkewMonoidAlgebra A G) W] [IsDiscreteSkewModule G A W]
    (e : V ≃ₗ[SkewMonoidAlgebra A G] W) :
    (of V : DiscreteSkewModCat G A) ≅ of W where
  hom := ofHom e.toLinearMap
  inv := ofHom e.symm.toLinearMap
  hom_inv_id := by ext x; change e.symm (e x) = x; simp
  inv_hom_id := by ext x; change e (e.symm x) = x; simp

end DiscreteSkewModCat

end DiscreteSkewModCat

namespace OrbitSite

section RingSheaf

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (ℋ : Set (Subgroup G)) [IsCofinalOpenSubgroups ℋ]

/-- The structure sheaf `G/H ↦ A^H` valued in `RingCat.{u}` on the atomic orbit site
`(OrbitObj G ℋ, OrbitObj.atomicTopology G ℋ)`. -/
noncomputable def ringSheaf (A : Type u) [CommRing A] [MulSemiringAction G A] :
    Sheaf (OrbitObj.atomicTopology G ℋ) RingCat.{u} :=
  (sheafCompose (OrbitObj.atomicTopology G ℋ)
    (forget₂ CommRingCat.{u} RingCat.{u})).obj (commRingSheaf G ℋ A)

/-- Object value of `OrbitSite.ringSheaf G ℋ A` at `op H` is `RingCat.of (A^H)`. -/
@[grind =]
theorem ringSheaf_obj_obj (A : Type u) [CommRing A] [MulSemiringAction G A]
    (H : OrbitObj G ℋ) :
    (ringSheaf G ℋ A).obj.obj (op H) = RingCat.of (FixedPoints.subring A H.subgroup) := rfl

/-- Evaluation of `(ringSheaf G ℋ A).obj.map (OrbitObj.ofConj g hg).op` on `a`. -/
@[simp]
theorem coe_ringSheaf_map_ofConj {A : Type u} [CommRing A] [MulSemiringAction G A]
    {H K : OrbitObj G ℋ} (g : G) (hg : ∀ h ∈ H.subgroup, g * h * g⁻¹ ∈ K.subgroup)
    (a : (ringSheaf G ℋ A).obj.obj (op K)) :
    ((ringSheaf G ℋ A).obj.map (OrbitObj.ofConj g hg).op a).1 = g⁻¹ • a.1 :=
  coe_commRingPresheaf_map_ofConj G ℋ g hg a

/-- Evaluation of `(ringSheaf G ℋ A).obj.map (OrbitObj.inclHom h).op` on `a`. -/
@[simp]
theorem coe_ringSheaf_map_inclHom {A : Type u} [CommRing A] [MulSemiringAction G A]
    {H K : OrbitObj G ℋ} (h : H.subgroup ≤ K.subgroup)
    (a : (ringSheaf G ℋ A).obj.obj (op K)) :
    ((ringSheaf G ℋ A).obj.map (OrbitObj.inclHom h).op a).1 = a.1 :=
  coe_commRingPresheaf_map_inclHom G ℋ h a

end RingSheaf

end OrbitSite

/-! ### 3. Directed Colimits of Sheaves of Modules over `OrbitSite.ringSheaf` -/

section SkewOrbitColimit

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ℋ : Set (Subgroup G)} [IsCofinalOpenSubgroups ℋ]
  {A : Type u} [CommRing A] [MulSemiringAction G A]

/-- Directed colimit of a `SheafOfModules (OrbitSite.ringSheaf G ℋ A)` carrying a discrete
`SkewMonoidAlgebra A G`-module structure. -/
structure SkewOrbitColimit
    (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) : Type u where
  /-- Construct an element of `SkewOrbitColimit ℳ` from an `OrbitColimit` element. -/
  of ::
  /-- Underlying element in the set-theoretic directed colimit of `ℳ.val.presheaf`. -/
  val : OrbitColimit (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u})

namespace SkewOrbitColimit

/-- Extensionality for `SkewOrbitColimit ℳ`. -/
@[ext]
theorem ext {ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)}
    {x y : SkewOrbitColimit ℳ} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- Canonical insertion `ℳ(G/H) → SkewOrbitColimit ℳ`. -/
noncomputable def mk {ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)} (H : OrbitObj G ℋ)
    (v : ℳ.val.obj (op H)) : SkewOrbitColimit ℳ :=
  ⟨OrbitColimit.mk (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}) H v⟩

/-- Induction principle for `SkewOrbitColimit ℳ`. -/
theorem induction_on {ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)}
    {motive : SkewOrbitColimit ℳ → Prop} (x : SkewOrbitColimit ℳ)
    (h : ∀ (H : OrbitObj G ℋ) (v : ℳ.val.obj (op H)), motive (mk H v)) :
    motive x := by
  rcases x with ⟨u⟩
  induction u using OrbitColimit.induction_on with | h H v => exact h H v

/-- Restricting along `inclHom` does not change the element in `SkewOrbitColimit ℳ`. -/
@[grind =]
theorem mk_inclHom {ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)} {L H : OrbitObj G ℋ}
    (h : L.subgroup ≤ H.subgroup) (v : ℳ.val.obj (op H)) :
    mk L (ℳ.val.restrictₛₗ (OrbitObj.inclHom h).op v) = mk H v :=
  ext (OrbitColimit.mk_inclHom (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}) h v)

/-- Common subgroup representative for two elements of `SkewOrbitColimit ℳ`. -/
theorem exists_rep_pair {ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)}
    (x y : SkewOrbitColimit ℳ) :
    ∃ (L : OrbitObj G ℋ) (u v : ℳ.val.obj (op L)), x = mk L u ∧ y = mk L v := by
  obtain ⟨L, u, v, hx, hy⟩ :=
    OrbitColimit.exists_rep_pair (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}) x.val y.val
  exact ⟨L, u, v, ext hx, ext hy⟩

/-- Common subgroup representative for three elements of `SkewOrbitColimit ℳ`. -/
theorem exists_rep_triple {ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)}
    (x y z : SkewOrbitColimit ℳ) :
    ∃ (L : OrbitObj G ℋ) (u v w : ℳ.val.obj (op L)),
      x = mk L u ∧ y = mk L v ∧ z = mk L w := by
  obtain ⟨L, u, v, w, hx, hy, hz⟩ :=
    OrbitColimit.exists_rep_triple (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}) x.val y.val z.val
  exact ⟨L, u, v, w, ext hx, ext hy, ext hz⟩

private theorem add_compat (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A))
    {L H : OrbitObj G ℋ} (h : L.subgroup ≤ H.subgroup) (u v : ℳ.val.obj (op H)) :
    (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}).map (OrbitObj.inclHom h).op (u + v) =
      (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}).map (OrbitObj.inclHom h).op u +
        (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}).map (OrbitObj.inclHom h).op v :=
  map_add (ℳ.val.presheaf.map (OrbitObj.inclHom h).op).hom u v

private theorem neg_compat (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A))
    {L H : OrbitObj G ℋ} (h : L.subgroup ≤ H.subgroup) (v : ℳ.val.obj (op H)) :
    (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}).map (OrbitObj.inclHom h).op (-v) =
      -((ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}).map (OrbitObj.inclHom h).op v) :=
  map_neg (ℳ.val.presheaf.map (OrbitObj.inclHom h).op).hom v

noncomputable instance instZero (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) :
    Zero (SkewOrbitColimit ℳ) :=
  ⟨⟨OrbitColimit.const (P := ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}) (fun _ ↦ 0)⟩⟩

noncomputable instance instAdd (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) :
    Add (SkewOrbitColimit ℳ) := ⟨fun x y ↦ ⟨OrbitColimit.lift₂ (fun _ u v ↦ u + v) x.val y.val⟩⟩

noncomputable instance instNeg (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) :
    Neg (SkewOrbitColimit ℳ) where
  neg x := ⟨OrbitColimit.lift (fun H v ↦ OrbitColimit.mk _ H (-v))
    (fun {L H} h v ↦ by
      change OrbitColimit.mk (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}) L
          (-((ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}).map (OrbitObj.inclHom h).op v)) =
        OrbitColimit.mk (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}) H (-v)
      rw [← neg_compat ℳ h v]
      exact OrbitColimit.mk_inclHom (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}) h (-v)) x.val⟩

@[simp] theorem mk_zero {ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)} (H : OrbitObj G ℋ) :
    mk H (0 : ℳ.val.obj (op H)) = 0 :=
  ext (OrbitColimit.const_eq_mk (P := ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}) (fun _ ↦ 0)
    (fun {_ _} h ↦ map_zero (ℳ.val.presheaf.map (OrbitObj.inclHom h).op).hom) H).symm

@[simp] theorem mk_add {ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)} (H : OrbitObj G ℋ)
    (u v : ℳ.val.obj (op H)) : mk H (u + v) = mk H u + mk H v :=
  ext (OrbitColimit.lift₂_mk (P := ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u})
    (fun _ u v ↦ u + v) (add_compat ℳ) H u v).symm

@[simp] theorem mk_neg {ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)} (H : OrbitObj G ℋ)
    (v : ℳ.val.obj (op H)) : mk H (-v) = -mk H v := rfl

noncomputable instance instAddCommGroup (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) :
    AddCommGroup (SkewOrbitColimit ℳ) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by
    obtain ⟨L, u, v, w, rfl, rfl, rfl⟩ := exists_rep_triple x y z; simp only [← mk_add, add_assoc]
  zero_add x := by
    induction x using induction_on with | h H v => rw [← mk_zero H, ← mk_add, zero_add]
  add_zero x := by
    induction x using induction_on with | h H v => rw [← mk_zero H, ← mk_add, add_zero]
  neg_add_cancel x := by
    induction x using induction_on with | h H v => rw [← mk_neg, ← mk_add, neg_add_cancel, mk_zero]
  add_comm x y := by
    obtain ⟨L, u, v, rfl, rfl⟩ := exists_rep_pair x y; simp only [← mk_add, add_comm]

/-- Auxiliary `G`-scalar action on `SkewOrbitColimit ℳ` inherited from `OrbitColimit`. -/
noncomputable def gSmul {ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)}
    (g : G) (x : SkewOrbitColimit ℳ) : SkewOrbitColimit ℳ := ⟨g • x.val⟩

/-- Formula for `gSmul g (mk H v)`. -/
theorem gSmul_mk {ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)} (g : G)
    {H L : OrbitObj G ℋ} (hg : ∀ l ∈ L.subgroup, g⁻¹ * l * (g⁻¹)⁻¹ ∈ H.subgroup)
    (v : ℳ.val.obj (op H)) :
    gSmul g (mk H v) = mk L (ℳ.val.restrictₛₗ (OrbitObj.ofConj g⁻¹ hg).op v) :=
  ext (OrbitColimit.smul_mk (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}) g hg v)

/-- Auxiliary `G`-action on `SkewOrbitColimit ℳ` inherited from `OrbitColimit`. -/
@[instance_reducible]
noncomputable def gDistribAction (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) :
    DistribMulAction G (SkewOrbitColimit ℳ) where
  smul := gSmul
  one_smul x := ext (one_smul G x.val)
  mul_smul g₁ g₂ x := ext (mul_smul g₁ g₂ x.val)
  smul_zero g := by
    let H := Classical.arbitrary (OrbitObj G ℋ)
    obtain ⟨L, hg⟩ := OrbitObj.exists_le_conj_inv_mem H g
    change gSmul g (0 : SkewOrbitColimit ℳ) = 0
    conv_lhs => rw [← mk_zero H]
    rw [gSmul_mk g hg, map_zero, mk_zero]
  smul_add g x y := by
    obtain ⟨H, u, v, rfl, rfl⟩ := exists_rep_pair x y
    obtain ⟨L, hg⟩ := OrbitObj.exists_le_conj_inv_mem H g
    change gSmul g (mk H u + mk H v) = gSmul g (mk H u) + gSmul g (mk H v)
    rw [← mk_add, gSmul_mk g hg, map_add, mk_add, gSmul_mk g hg, gSmul_mk g hg]

/-- `SkewOrbitColimit.mk H` is injective for any sheaf of modules `ℳ`. -/
theorem mk_injective (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) (H : OrbitObj G ℋ) :
    Function.Injective (mk (ℳ := ℳ) H) := by
  have hPt : Presieve.IsSheaf (OrbitObj.atomicTopology G ℋ)
      (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}) := by
    rw [← isSheaf_iff_isSheaf_of_type]
    exact Presheaf.isSheaf_comp_of_isSheaf (OrbitObj.atomicTopology G ℋ)
      ℳ.val.presheaf (forget _) ℳ.isSheaf
  intro u v h
  exact OrbitColimit.mk_injective hPt H (congrArg val h)

/-- Underlying map on `SkewOrbitColimit` induced by `f : ℳ₁ ⟶ ℳ₂`. -/
noncomputable def mapFun {ℳ₁ ℳ₂ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)}
    (f : ℳ₁ ⟶ ℳ₂) (x : SkewOrbitColimit ℳ₁) : SkewOrbitColimit ℳ₂ :=
  ⟨OrbitColimit.map (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map f.val)
    (forget AddCommGrpCat.{u})) x.val⟩

@[simp]
theorem mapFun_mk {ℳ₁ ℳ₂ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)}
    (f : ℳ₁ ⟶ ℳ₂) (H : OrbitObj G ℋ) (v : ℳ₁.val.obj (op H)) :
    mapFun f (mk H v) = mk H (f.val.app (op H) v) := rfl

section DiscreteA

variable [IsDiscreteAction G A]

/-- Coerce `a ∈ FixedPoints.subring A H.subgroup` into `(OrbitSite.ringSheaf G ℋ A).obj.obj (op H)`.
-/
noncomputable def toRingSheafObj {H : OrbitObj G ℋ} (a : FixedPoints.subring A H.subgroup) :
    (OrbitSite.ringSheaf G ℋ A).obj.obj (op H) := a

/-- Scalar action of `a ∈ A^H` on `v : ℳ.val.obj (op H)` via `OrbitSite.ringSheaf`. -/
noncomputable def rSmul {ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)} {H : OrbitObj G ℋ}
    (a : FixedPoints.subring A H.subgroup) (v : ℳ.val.obj (op H)) : ℳ.val.obj (op H) :=
  toRingSheafObj a • v

/-- Auxiliary representative action of `a : A` on a pair `⟨H, v⟩` in `SkewOrbitColimit`. -/
noncomputable def smulAAux (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) (a : A)
    (p : Σ H : OrbitObj G ℋ, (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}).obj (op H)) :
    SkewOrbitColimit ℳ :=
  let hK := IsDiscreteAction.exists_mem_fixedPoints (ℋ := ℋ) a
  let hL := OrbitObj.exists_le_inf p.1 hK.choose
  let aL : FixedPoints.subring A hL.choose.subgroup :=
    ⟨a, fun ⟨l, hl⟩ ↦ hK.choose_spec ⟨l, (hL.choose_spec.trans inf_le_right) hl⟩⟩
  mk hL.choose (rSmul aL (ℳ.val.restrictₛₗ (OrbitObj.inclHom (hL.choose_spec.trans inf_le_left)).op
    p.2))

private theorem smulAAux_eq (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) (a : A)
    {H L : OrbitObj G ℋ} (hLH : L.subgroup ≤ H.subgroup)
    (haL : a ∈ FixedPoints.subring A L.subgroup) (v : ℳ.val.obj (op H)) :
    smulAAux ℳ a ⟨H, v⟩ =
      mk L (rSmul ⟨a, haL⟩ (ℳ.val.restrictₛₗ (OrbitObj.inclHom hLH).op v)) := by
  let K := (IsDiscreteAction.exists_mem_fixedPoints (ℋ := ℋ) a).choose
  let L₀ := (OrbitObj.exists_le_inf H K).choose
  let hL₀H : L₀.subgroup ≤ H.subgroup := (OrbitObj.exists_le_inf H K).choose_spec.trans inf_le_left
  let a₀ : FixedPoints.subring A L₀.subgroup :=
    ⟨a, fun ⟨l, hl⟩ ↦ (IsDiscreteAction.exists_mem_fixedPoints (ℋ := ℋ) a).choose_spec
      ⟨l, ((OrbitObj.exists_le_inf H K).choose_spec.trans inf_le_right) hl⟩⟩
  obtain ⟨M, hM⟩ := OrbitObj.exists_le_inf L₀ L
  have k₁ : M.subgroup ≤ L₀.subgroup := hM.trans inf_le_left
  have k₂ : M.subgroup ≤ L.subgroup := hM.trans inf_le_right
  apply ext
  refine (OrbitColimit.mk_eq_mk_iff _).mpr ⟨M, k₁, k₂, ?_⟩
  change ℳ.val.restrictₛₗ (OrbitObj.inclHom k₁).op
      (toRingSheafObj a₀ • ℳ.val.restrictₛₗ (OrbitObj.inclHom hL₀H).op v) =
    ℳ.val.restrictₛₗ (OrbitObj.inclHom k₂).op
      (toRingSheafObj ⟨a, haL⟩ • ℳ.val.restrictₛₗ (OrbitObj.inclHom hLH).op v)
  rw [map_smulₛₗ, map_smulₛₗ]
  have haM : (OrbitSite.ringSheaf G ℋ A).obj.map (OrbitObj.inclHom k₁).op (toRingSheafObj a₀) =
      (OrbitSite.ringSheaf G ℋ A).obj.map (OrbitObj.inclHom k₂).op (toRingSheafObj ⟨a, haL⟩) := by
    apply Subtype.ext
    rw [OrbitSite.coe_ringSheaf_map_inclHom, OrbitSite.coe_ringSheaf_map_inclHom]; rfl
  have hvM : ℳ.val.restrictₛₗ (OrbitObj.inclHom k₁).op
        (ℳ.val.restrictₛₗ (OrbitObj.inclHom hL₀H).op v) =
      ℳ.val.restrictₛₗ (OrbitObj.inclHom k₂).op
        (ℳ.val.restrictₛₗ (OrbitObj.inclHom hLH).op v) := by
    change ℳ.val.map (OrbitObj.inclHom k₁).op (ℳ.val.map (OrbitObj.inclHom hL₀H).op v) =
      ℳ.val.map (OrbitObj.inclHom k₂).op (ℳ.val.map (OrbitObj.inclHom hLH).op v)
    rw [← PresheafOfModules.map_comp_apply, ← op_comp, OrbitObj.inclHom_comp,
      ← PresheafOfModules.map_comp_apply, ← op_comp, OrbitObj.inclHom_comp]
  change ((OrbitSite.ringSheaf G ℋ A).obj.map (OrbitObj.inclHom k₁).op (toRingSheafObj a₀)) • _ =
    ((OrbitSite.ringSheaf G ℋ A).obj.map (OrbitObj.inclHom k₂).op (toRingSheafObj ⟨a, haL⟩)) • _
  rw [haM, hvM]

theorem smulAAux_congr (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) (a : A)
    {p₁ p₂ : Σ H : OrbitObj G ℋ, (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}).obj (op H)}
    (h : orbitColimitRel (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}) p₁ p₂) :
    smulAAux ℳ a p₁ = smulAAux ℳ a p₂ := by
  rcases p₁ with ⟨H₁, v₁⟩; rcases p₂ with ⟨H₂, v₂⟩
  obtain ⟨M₀, h₁, h₂, heq⟩ := h
  obtain ⟨K, haK⟩ := IsDiscreteAction.exists_mem_fixedPoints (ℋ := ℋ) a
  obtain ⟨L, hL⟩ := OrbitObj.exists_le_inf M₀ K
  have hLM₀ : L.subgroup ≤ M₀.subgroup := hL.trans inf_le_left
  have haL : a ∈ FixedPoints.subring A L.subgroup :=
    fun ⟨l, hl⟩ ↦ haK ⟨l, (hL.trans inf_le_right) hl⟩
  rw [smulAAux_eq ℳ a (hLM₀.trans h₁) haL v₁, smulAAux_eq ℳ a (hLM₀.trans h₂) haL v₂]
  have hv : ℳ.val.restrictₛₗ (OrbitObj.inclHom (hLM₀.trans h₁)).op v₁ =
      ℳ.val.restrictₛₗ (OrbitObj.inclHom (hLM₀.trans h₂)).op v₂ := by
    let v₁' : ℳ.val.obj (op H₁) := v₁
    let v₂' : ℳ.val.obj (op H₂) := v₂
    have hcomp : ℳ.val.map (OrbitObj.inclHom hLM₀).op (ℳ.val.map (OrbitObj.inclHom h₁).op v₁') =
        ℳ.val.map (OrbitObj.inclHom hLM₀).op (ℳ.val.map (OrbitObj.inclHom h₂).op v₂') :=
      congrArg (ℳ.val.map (OrbitObj.inclHom hLM₀).op) heq
    rw [← PresheafOfModules.map_comp_apply, ← op_comp, OrbitObj.inclHom_comp,
      ← PresheafOfModules.map_comp_apply, ← op_comp, OrbitObj.inclHom_comp] at hcomp
    exact hcomp
  rw [hv]

/-- Action of `A` on `SkewOrbitColimit ℳ` lifting the levelwise `A^H`-module structures. -/
noncomputable def smulA (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) (a : A)
    (x : SkewOrbitColimit ℳ) : SkewOrbitColimit ℳ :=
  _root_.Quotient.lift (smulAAux ℳ a) (fun _ _ h ↦ smulAAux_congr ℳ a h) x.val

/-- Formula for `smulA ℳ a (mk H v)` when `a` is fixed by `H.subgroup`. -/
theorem smulA_mk (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) (a : A)
    {H : OrbitObj G ℋ} (ha : a ∈ FixedPoints.subring A H.subgroup) (v : ℳ.val.obj (op H)) :
    smulA ℳ a (mk H v) = mk H (rSmul ⟨a, ha⟩ v) := by
  change smulAAux ℳ a ⟨H, v⟩ = _
  rw [smulAAux_eq ℳ a le_rfl ha v]
  have hid : ℳ.val.restrictₛₗ (OrbitObj.inclHom (le_refl H.subgroup)).op v = v := by
    change ℳ.val.map (OrbitObj.inclHom le_rfl).op v = v
    rw [OrbitObj.inclHom_refl, op_id, ℳ.val.map_id]; rfl
  rw [hid]

omit [IsTopologicalGroup G] in
private theorem exists_le_fixed_pair (H : OrbitObj G ℋ) (a b : A) :
    ∃ L : OrbitObj G ℋ, L.subgroup ≤ H.subgroup ∧
      a ∈ FixedPoints.subring A L.subgroup ∧ b ∈ FixedPoints.subring A L.subgroup := by
  obtain ⟨Ka, ha⟩ := IsDiscreteAction.exists_mem_fixedPoints (ℋ := ℋ) a
  obtain ⟨Kb, hb⟩ := IsDiscreteAction.exists_mem_fixedPoints (ℋ := ℋ) b
  obtain ⟨L₁, hL₁⟩ := OrbitObj.exists_le_inf Ka Kb
  obtain ⟨L, hL⟩ := OrbitObj.exists_le_inf H L₁
  have hLL₁ : L.subgroup ≤ L₁.subgroup := hL.trans inf_le_right
  exact ⟨L, hL.trans inf_le_left,
    fun ⟨l, hl⟩ ↦ ha ⟨l, (hLL₁.trans (hL₁.trans inf_le_left)) hl⟩,
    fun ⟨l, hl⟩ ↦ hb ⟨l, (hLL₁.trans (hL₁.trans inf_le_right)) hl⟩⟩

/-- `A`-module structure on `SkewOrbitColimit ℳ`. -/
@[instance_reducible]
noncomputable def moduleA (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) :
    Module A (SkewOrbitColimit ℳ) where
  smul := smulA ℳ
  one_smul x := by
    induction x using induction_on with
    | h H v =>
      change smulA ℳ 1 (mk H v) = mk H v
      rw [smulA_mk ℳ 1 (FixedPoints.subring A H.subgroup).one_mem v]
      exact congrArg (mk H) (one_smul ((OrbitSite.ringSheaf G ℋ A).obj.obj (op H)) v)
  mul_smul a b x := by
    induction x using induction_on with
    | h H v =>
      obtain ⟨L, hLH, haL, hbL⟩ := exists_le_fixed_pair H a b
      rw [← mk_inclHom hLH v]
      change smulA ℳ (a * b) (mk L _) = smulA ℳ a (smulA ℳ b (mk L _))
      rw [smulA_mk ℳ (a * b) ((FixedPoints.subring A L.subgroup).mul_mem haL hbL),
        smulA_mk ℳ b hbL, smulA_mk ℳ a haL]
      exact congrArg (mk L) (mul_smul (toRingSheafObj ⟨a, haL⟩) (toRingSheafObj ⟨b, hbL⟩) _)
  smul_zero a := by
    obtain ⟨H, ha⟩ := IsDiscreteAction.exists_mem_fixedPoints (ℋ := ℋ) a
    change smulA ℳ a 0 = 0
    conv_lhs => rw [← mk_zero H]
    rw [smulA_mk ℳ a ha 0]
    exact (congrArg (mk H) (smul_zero (toRingSheafObj ⟨a, ha⟩))).trans (mk_zero H)
  smul_add a x y := by
    obtain ⟨H, u, v, rfl, rfl⟩ := exists_rep_pair x y
    obtain ⟨L, hLH, haL, -⟩ := exists_le_fixed_pair H a a
    rw [← mk_inclHom hLH u, ← mk_inclHom hLH v, ← mk_add]
    change smulA ℳ a (mk L _) = smulA ℳ a (mk L _) + smulA ℳ a (mk L _)
    rw [smulA_mk ℳ a haL, smulA_mk ℳ a haL, smulA_mk ℳ a haL]
    exact (congrArg (mk L) (smul_add (toRingSheafObj ⟨a, haL⟩) _ _)).trans (mk_add L _ _)
  add_smul a b x := by
    induction x using induction_on with
    | h H v =>
      obtain ⟨L, hLH, haL, hbL⟩ := exists_le_fixed_pair H a b
      rw [← mk_inclHom hLH v]
      change smulA ℳ (a + b) (mk L _) = smulA ℳ a (mk L _) + smulA ℳ b (mk L _)
      rw [smulA_mk ℳ (a + b) ((FixedPoints.subring A L.subgroup).add_mem haL hbL),
        smulA_mk ℳ a haL, smulA_mk ℳ b hbL]
      exact (congrArg (mk L) (add_smul (toRingSheafObj ⟨a, haL⟩) (toRingSheafObj ⟨b, hbL⟩) _)).trans
        (mk_add L _ _)
  zero_smul x := by
    induction x using induction_on with
    | h H v =>
      change smulA ℳ 0 (mk H v) = 0
      rw [smulA_mk ℳ 0 (FixedPoints.subring A H.subgroup).zero_mem v]
      exact (congrArg (mk H) (zero_smul ((OrbitSite.ringSheaf G ℋ A).obj.obj (op H)) v)).trans
        (mk_zero H)

/-- Semilinearity of `gDistribAction ℳ` over `moduleA ℳ`. -/
theorem gDistribAction_semilinear (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A))
    (g : G) (a : A) (x : SkewOrbitColimit ℳ) :
    (gDistribAction ℳ).smul g ((moduleA ℳ).smul a x) =
      (moduleA ℳ).smul (g • a) ((gDistribAction ℳ).smul g x) := by
  induction x using induction_on with
  | h H v =>
    obtain ⟨L₁, hL₁H, ha₁, -⟩ := exists_le_fixed_pair H a a
    obtain ⟨L₂, hg⟩ := OrbitObj.exists_le_conj_inv_mem L₁ g
    have hga₂ : g • a ∈ FixedPoints.subring A L₂.subgroup := by
      rintro ⟨l, hl⟩
      have hfix := ha₁ ⟨g⁻¹ * l * (g⁻¹)⁻¹, hg l hl⟩
      simp only [Subgroup.smul_def, inv_inv] at hfix
      calc (l : G) • (g • a) = (l * g) • a := (mul_smul l g a).symm
        _ = (g * (g⁻¹ * l * g)) • a := by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
        _ = g • ((g⁻¹ * l * g) • a) := mul_smul g _ a
        _ = g • a := by rw [hfix]
    rw [← mk_inclHom hL₁H v]
    change gSmul g (smulA ℳ a (mk L₁ _)) = smulA ℳ (g • a) (gSmul g (mk L₁ _))
    rw [smulA_mk ℳ a ha₁, gSmul_mk g hg, gSmul_mk g hg, smulA_mk ℳ (g • a) hga₂]
    refine congrArg (mk L₂) ?_
    change ℳ.val.restrictₛₗ (OrbitObj.ofConj g⁻¹ hg).op (toRingSheafObj ⟨a, ha₁⟩ • _) =
      toRingSheafObj ⟨g • a, hga₂⟩ • _
    rw [map_smulₛₗ]
    have hring : (OrbitSite.ringSheaf G ℋ A).obj.map (OrbitObj.ofConj g⁻¹ hg).op
        (toRingSheafObj ⟨a, ha₁⟩) = toRingSheafObj ⟨g • a, hga₂⟩ := by
      apply Subtype.ext; rw [OrbitSite.coe_ringSheaf_map_ofConj, inv_inv]; rfl
    change ((OrbitSite.ringSheaf G ℋ A).obj.map (OrbitObj.ofConj g⁻¹ hg).op
        (toRingSheafObj ⟨a, ha₁⟩)) • _ = _
    rw [hring]

/-- Canonical `SkewMonoidAlgebra A G`-module structure on `SkewOrbitColimit ℳ`. -/
noncomputable instance instModule (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) :
    Module (SkewMonoidAlgebra A G) (SkewOrbitColimit ℳ) :=
  let _ : Module A (SkewOrbitColimit ℳ) := moduleA ℳ
  let _ : DistribMulAction G (SkewOrbitColimit ℳ) := gDistribAction ℳ
  SkewMonoidAlgebra.moduleOfSemilinear G A (SkewOrbitColimit ℳ) (gDistribAction_semilinear ℳ)

/-- Action of `single g 1` on `SkewOrbitColimit.mk H v`. -/
theorem single_smul_one_mk {ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)} (g : G)
    {H L : OrbitObj G ℋ} (hg : ∀ l ∈ L.subgroup, g⁻¹ * l * (g⁻¹)⁻¹ ∈ H.subgroup)
    (v : ℳ.val.obj (op H)) :
    SkewMonoidAlgebra.single g (1 : A) • mk H v =
      mk L (ℳ.val.restrictₛₗ (OrbitObj.ofConj g⁻¹ hg).op v) := by
  let _ : Module A (SkewOrbitColimit ℳ) := moduleA ℳ
  let _ : DistribMulAction G (SkewOrbitColimit ℳ) := gDistribAction ℳ
  change (SkewMonoidAlgebra.moduleOfSemilinear G A (SkewOrbitColimit ℳ)
    (gDistribAction_semilinear ℳ)).smul (SkewMonoidAlgebra.single g (1 : A)) (mk H v) = _
  rw [SkewMonoidAlgebra.moduleOfSemilinear_single_smul, one_smul]
  exact gSmul_mk g hg v

/-- Action of `single 1 a` on `SkewOrbitColimit.mk H v` when `a ∈ A^H`. -/
theorem single_one_smul_mk {ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)} (a : A)
    {H : OrbitObj G ℋ} (ha : a ∈ FixedPoints.subring A H.subgroup) (v : ℳ.val.obj (op H)) :
    SkewMonoidAlgebra.single (1 : G) a • mk H v = mk H (rSmul ⟨a, ha⟩ v) := by
  let _ : Module A (SkewOrbitColimit ℳ) := moduleA ℳ
  let _ : DistribMulAction G (SkewOrbitColimit ℳ) := gDistribAction ℳ
  change (SkewMonoidAlgebra.moduleOfSemilinear G A (SkewOrbitColimit ℳ)
    (gDistribAction_semilinear ℳ)).smul (SkewMonoidAlgebra.single (1 : G) a) (mk H v) = _
  rw [SkewMonoidAlgebra.moduleOfSemilinear_single_smul, one_smul]
  exact smulA_mk ℳ a ha v

/-- Every `h ∈ H.subgroup` fixes `SkewOrbitColimit.mk H v` under `single h 1 • ·`. -/
theorem single_smul_one_mk_of_mem {ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)}
    {H : OrbitObj G ℋ} {h : G} (hh : h ∈ H.subgroup) (v : ℳ.val.obj (op H)) :
    SkewMonoidAlgebra.single h (1 : A) • mk H v = mk H v := by
  let _ : Module A (SkewOrbitColimit ℳ) := moduleA ℳ
  let _ : DistribMulAction G (SkewOrbitColimit ℳ) := gDistribAction ℳ
  change (SkewMonoidAlgebra.moduleOfSemilinear G A (SkewOrbitColimit ℳ)
    (gDistribAction_semilinear ℳ)).smul (SkewMonoidAlgebra.single h (1 : A)) (mk H v) = mk H v
  rw [SkewMonoidAlgebra.moduleOfSemilinear_single_smul, one_smul]
  exact ext (OrbitColimit.smul_mk_of_mem (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}) hh v)

/-- `SkewOrbitColimit ℳ` is a discrete `SkewMonoidAlgebra A G`-module. -/
instance instIsDiscreteSkewModule (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) :
    IsDiscreteSkewModule G A (SkewOrbitColimit ℳ) := by
  let _ : Module A (SkewOrbitColimit ℳ) := moduleA ℳ
  let _ : DistribMulAction G (SkewOrbitColimit ℳ) := gDistribAction ℳ
  let _ : IsDiscreteAction G (SkewOrbitColimit ℳ) :=
    ⟨fun x ↦ by
      have hstab : (MulAction.stabilizer G x : Set G) = (MulAction.stabilizer G x.val : Set G) := by
        ext g
        simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
        exact SkewOrbitColimit.ext_iff (x := gSmul g x) (y := x)
      rw [hstab]
      exact IsDiscreteAction.isOpen_stabilizer x.val⟩
  exact SkewMonoidAlgebra.isDiscreteSkewModule_of_semilinear G A (SkewOrbitColimit ℳ)
    (gDistribAction_semilinear ℳ)

/-- `SkewOrbitColimit.mk H v` lies in `SkewMonoidAlgebra.fixedSubgroup G A _ H.subgroup`. -/
theorem mk_mem_fixedSubgroup {ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)} (H : OrbitObj G ℋ)
    (v : ℳ.val.obj (op H)) :
    mk H v ∈ SkewMonoidAlgebra.fixedSubgroup G A (SkewOrbitColimit ℳ) H.subgroup := fun _ hh ↦
  single_smul_one_mk_of_mem hh v

/-- Every element of `fixedSubgroup G A (SkewOrbitColimit ℳ) H.subgroup` is represented at level
`H`. -/
theorem exists_mk_eq_of_mem_fixedSubgroup
    (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) (H : OrbitObj G ℋ)
    {x : SkewOrbitColimit ℳ}
    (hx : x ∈ SkewMonoidAlgebra.fixedSubgroup G A (SkewOrbitColimit ℳ) H.subgroup) :
    ∃ v : ℳ.val.obj (op H), mk H v = x := by
  have hPt : Presieve.IsSheaf (OrbitObj.atomicTopology G ℋ)
      (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u}) := by
    rw [← isSheaf_iff_isSheaf_of_type]
    exact Presheaf.isSheaf_comp_of_isSheaf (OrbitObj.atomicTopology G ℋ)
      ℳ.val.presheaf (forget _) ℳ.isSheaf
  have hx' : x.val ∈ MulAction.fixedPoints H.subgroup
      (OrbitColimit (ℳ.val.presheaf ⋙ forget AddCommGrpCat.{u})) := by
    rintro ⟨h, hh⟩
    have hsmul := congrArg val (hx h hh)
    let _ : Module A (SkewOrbitColimit ℳ) := moduleA ℳ
    let _ : DistribMulAction G (SkewOrbitColimit ℳ) := gDistribAction ℳ
    change ((SkewMonoidAlgebra.moduleOfSemilinear G A (SkewOrbitColimit ℳ)
      (gDistribAction_semilinear ℳ)).smul (SkewMonoidAlgebra.single h (1 : A)) x).val = x.val
      at hsmul
    rw [SkewMonoidAlgebra.moduleOfSemilinear_single_smul, one_smul] at hsmul
    exact hsmul
  obtain ⟨v, hv⟩ := OrbitColimit.exists_mk_eq_of_mem_fixedPoints hPt H hx'
  exact ⟨v, ext hv⟩

/-- Functorial `SkewMonoidAlgebra A G`-linear map induced by `f : ℳ₁ ⟶ ℳ₂`. -/
noncomputable def map {ℳ₁ ℳ₂ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)} (f : ℳ₁ ⟶ ℳ₂) :
    SkewOrbitColimit ℳ₁ →ₗ[SkewMonoidAlgebra A G] SkewOrbitColimit ℳ₂ :=
  let g : SkewOrbitColimit ℳ₁ →+ SkewOrbitColimit ℳ₂ :=
    { toFun := mapFun f
      map_zero' := by
        let H := Classical.arbitrary (OrbitObj G ℋ)
        rw [← mk_zero H, mapFun_mk, map_zero, mk_zero]
      map_add' := fun x y ↦ by
        obtain ⟨H, u, v, rfl, rfl⟩ := exists_rep_pair x y
        rw [← mk_add, mapFun_mk, mapFun_mk, mapFun_mk, map_add, mk_add] }
  SkewMonoidAlgebra.linearMapOfSemilinear g
    (fun a x ↦ by
      induction x using induction_on with
      | h H v =>
        obtain ⟨L, hLH, haL, -⟩ := exists_le_fixed_pair H a a
        rw [← mk_inclHom hLH v, single_one_smul_mk a haL]
        change mapFun f (mk L _) = SkewMonoidAlgebra.single (1 : G) a • mapFun f (mk L _)
        rw [mapFun_mk, mapFun_mk, single_one_smul_mk a haL]
        exact congrArg (mk L) ((f.val.app (op L)).hom.map_smul (toRingSheafObj ⟨a, haL⟩) _))
    (fun s x ↦ by
      induction x using induction_on with
      | h H v =>
        obtain ⟨L, hs⟩ := OrbitObj.exists_le_conj_inv_mem H s
        rw [single_smul_one_mk s hs v]
        change mapFun f (mk L _) = SkewMonoidAlgebra.single s (1 : A) • mapFun f (mk H v)
        rw [mapFun_mk, mapFun_mk, single_smul_one_mk s hs]
        exact congrArg (mk L)
          (PresheafOfModules.naturality_apply f.val (OrbitObj.ofConj s⁻¹ hs).op v))

/-- Evaluating `SkewOrbitColimit.map f` on `mk H v`. -/
@[simp]
theorem map_mk {ℳ₁ ℳ₂ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)} (f : ℳ₁ ⟶ ℳ₂)
    (H : OrbitObj G ℋ) (v : ℳ₁.val.obj (op H)) :
    map f (mk H v) = mk H (f.val.app (op H) v) := rfl

end DiscreteA

end SkewOrbitColimit

end SkewOrbitColimit

/-! ### 4. Artin's Equivalence for Discrete `AG`-Modules -/

section SkewFixedPresheaf

variable (G : Type u) [Group G] [TopologicalSpace G] (ℋ : Set (Subgroup G))
  (A : Type u) [CommRing A] [MulSemiringAction G A]

/-- Restriction homomorphism `V^K →+ V^H` induced by `φ : H ⟶ K` in `OrbitObj G ℋ`. -/
noncomputable def fixedModMap (V : DiscreteSkewModCat.{u} G A) {H K : OrbitObj G ℋ} (φ : H ⟶ K) :
    SkewMonoidAlgebra.fixedSubgroup G A V K.subgroup →+
      SkewMonoidAlgebra.fixedSubgroup G A V H.subgroup where
  toFun v :=
    let _ := SkewMonoidAlgebra.inducedDistribMulAction G A V
    let v' : MulAction.fixedPoints K.subgroup (V : Type u) := ⟨v.1, fun ⟨k, hk⟩ ↦ v.2 k hk⟩
    ⟨OrbitObj.cosetSmulVal (φ ((1 : G) : G ⧸ H.subgroup)) v',
      fun h hh ↦ OrbitObj.cosetSmulVal_apply_one_mem_fixedPoints φ v' ⟨h, hh⟩⟩
  map_zero' := Subtype.ext <| by
    obtain ⟨g, _, rfl⟩ := OrbitObj.exists_ofConj_eq φ
    let _ := SkewMonoidAlgebra.inducedDistribMulAction G A V; simp [smul_zero]
  map_add' _ _ := Subtype.ext <| by
    obtain ⟨g, _, rfl⟩ := OrbitObj.exists_ofConj_eq φ
    let _ := SkewMonoidAlgebra.inducedDistribMulAction G A V; simp [smul_add]

/-- Underlying value of `fixedModMap` along `OrbitObj.ofConj g hg` is `single g⁻¹ 1 • v.1`. -/
@[simp]
theorem coe_fixedModMap_ofConj (V : DiscreteSkewModCat.{u} G A) {H K : OrbitObj G ℋ} (g : G)
    (hg : ∀ h ∈ H.subgroup, g * h * g⁻¹ ∈ K.subgroup)
    (v : SkewMonoidAlgebra.fixedSubgroup G A V K.subgroup) :
    (fixedModMap G ℋ A V (OrbitObj.ofConj g hg) v).1 =
      SkewMonoidAlgebra.single g⁻¹ (1 : A) • v.1 := by
  let _ := SkewMonoidAlgebra.inducedDistribMulAction G A V
  let v' : MulAction.fixedPoints K.subgroup (V : Type u) := ⟨v.1, fun ⟨k, hk⟩ ↦ v.2 k hk⟩
  change OrbitObj.cosetSmulVal (OrbitObj.ofConj g hg ((1 : G) : G ⧸ H.subgroup)) v' = _
  simp only [OrbitObj.ofConj_mk, one_mul, OrbitObj.cosetSmulVal_mk]; rfl

/-- Underlying value of `fixedModMap` along `OrbitObj.inclHom h` is `v.1`. -/
@[simp]
theorem coe_fixedModMap_inclHom (V : DiscreteSkewModCat.{u} G A) {H K : OrbitObj G ℋ}
    (h : H.subgroup ≤ K.subgroup) (v : SkewMonoidAlgebra.fixedSubgroup G A V K.subgroup) :
    (fixedModMap G ℋ A V (OrbitObj.inclHom h) v).1 = v.1 := by
  let _ := SkewMonoidAlgebra.inducedDistribMulAction G A V
  let v' : MulAction.fixedPoints K.subgroup (V : Type u) := ⟨v.1, fun ⟨k, hk⟩ ↦ v.2 k hk⟩
  change OrbitObj.cosetSmulVal (OrbitObj.inclHom h ((1 : G) : G ⧸ H.subgroup)) v' = v.1
  simp [v']

/-- Presheaf of abelian groups `G/H ↦ V^H` associated to `V : DiscreteSkewModCat G A`. -/
noncomputable def skewFixedPresheaf (V : DiscreteSkewModCat.{u} G A) :
    (OrbitObj G ℋ)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj H := AddCommGrpCat.of (SkewMonoidAlgebra.fixedSubgroup G A V H.unop.subgroup)
  map f := AddCommGrpCat.ofHom (fixedModMap G ℋ A V f.unop)
  map_id H := by
    ext v
    let _ := SkewMonoidAlgebra.inducedDistribMulAction G A V
    let v' : MulAction.fixedPoints H.unop.subgroup (V : Type u) := ⟨v.1, fun ⟨h, hh⟩ ↦ v.2 h hh⟩
    change OrbitObj.cosetSmulVal ((𝟙 H.unop : H.unop ⟶ H.unop) ((1 : G) : G ⧸ _)) v' = v.1
    rw [OrbitObj.id_apply, OrbitObj.cosetSmulVal_mk, one_smul]
  map_comp {H K L} f₁ f₂ := by
    ext v
    let _ := SkewMonoidAlgebra.inducedDistribMulAction G A V
    let v' : MulAction.fixedPoints H.unop.subgroup (V : Type u) := ⟨v.1, fun ⟨h, hh⟩ ↦ v.2 h hh⟩
    change OrbitObj.cosetSmulVal ((f₂.unop ≫ f₁.unop) ((1 : G) : G ⧸ _)) v' =
      OrbitObj.cosetSmulVal (f₂.unop ((1 : G) : G ⧸ _))
        ⟨OrbitObj.cosetSmulVal (f₁.unop ((1 : G) : G ⧸ _)) v',
          OrbitObj.cosetSmulVal_apply_one_mem_fixedPoints f₁.unop v'⟩
    exact OrbitObj.cosetSmulVal_comp f₂.unop f₁.unop v'

/-- Evaluation of `(skewFixedPresheaf G ℋ A V).map (OrbitObj.ofConj g hg).op` on `v`. -/
@[simp]
theorem coe_skewFixedPresheaf_map_ofConj (V : DiscreteSkewModCat.{u} G A) {H K : OrbitObj G ℋ}
    (g : G) (hg : ∀ h ∈ H.subgroup, g * h * g⁻¹ ∈ K.subgroup)
    (v : (skewFixedPresheaf G ℋ A V).obj (op K)) :
    ((skewFixedPresheaf G ℋ A V).map (OrbitObj.ofConj g hg).op v).1 =
      SkewMonoidAlgebra.single g⁻¹ (1 : A) • v.1 :=
  coe_fixedModMap_ofConj G ℋ A V g hg v

/-- Evaluation of `(skewFixedPresheaf G ℋ A V).map (OrbitObj.inclHom h).op` on `v`. -/
@[simp]
theorem coe_skewFixedPresheaf_map_inclHom (V : DiscreteSkewModCat.{u} G A) {H K : OrbitObj G ℋ}
    (h : H.subgroup ≤ K.subgroup) (v : (skewFixedPresheaf G ℋ A V).obj (op K)) :
    ((skewFixedPresheaf G ℋ A V).map (OrbitObj.inclHom h).op v).1 = v.1 :=
  coe_fixedModMap_inclHom G ℋ A V h v

end SkewFixedPresheaf

section ModuleEquivalence

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (ℋ : Set (Subgroup G)) [IsCofinalOpenSubgroups ℋ]
  (A : Type u) [CommRing A] [MulSemiringAction G A]

/-- The presheaf `skewFixedPresheaf G ℋ A V` is a sheaf for `OrbitObj.atomicTopology G ℋ`. -/
theorem isSheaf_skewFixedPresheaf (V : DiscreteSkewModCat.{u} G A) :
    Presheaf.IsSheaf (OrbitObj.atomicTopology G ℋ) (skewFixedPresheaf G ℋ A V) := by
  rw [OrbitObj.atomicTopology_def, Presheaf.isSheaf_atomic_iff_addCommGrpCat]
  let _ := SkewMonoidAlgebra.inducedDistribMulAction G A V
  intro H K f
  obtain ⟨g, hg, rfl⟩ := OrbitObj.exists_ofConj_eq f
  constructor
  · intro v₁ v₂ heq
    apply Subtype.ext
    have hval := congrArg Subtype.val heq
    rw [coe_skewFixedPresheaf_map_ofConj, coe_skewFixedPresheaf_map_ofConj] at hval
    exact smul_left_cancel g⁻¹ hval
  · intro y hy
    have hfixed : SkewMonoidAlgebra.single g (1 : A) • y.1 ∈
        SkewMonoidAlgebra.fixedSubgroup G A V K.subgroup := by
      intro k hk
      let t := g⁻¹ * k⁻¹ * g
      have htopen := IsCofinalOpenSubgroups.isOpen_map_conj
        (IsCofinalOpenSubgroups.isOpen_mem H.subgroup H.mem) t⁻¹
      obtain ⟨W, hW⟩ := OrbitObj.exists_le_of_isOpen (ℋ := ℋ)
        (H.subgroup ⊓ H.subgroup.map (MulAut.conj t⁻¹).toMonoidHom)
        ((IsCofinalOpenSubgroups.isOpen_mem H.subgroup H.mem).inter htopen)
      have ht : ∀ w ∈ W.subgroup, t * w * t⁻¹ ∈ H.subgroup := by
        intro w hw
        obtain ⟨h, hh, heq⟩ := Subgroup.mem_map.mp (hW hw).2
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at heq
        rw [← heq]; simpa [mul_assoc] using hh
      let u : W ⟶ H := OrbitObj.inclHom (hW.trans inf_le_left)
      let v : W ⟶ H := OrbitObj.ofConj t ht
      have huv : u ≫ OrbitObj.ofConj g hg = v ≫ OrbitObj.ofConj g hg := by
        rw [OrbitObj.inclHom_comp_ofConj, OrbitObj.ofConj_comp, OrbitObj.ofConj_eq_iff]
        have hgt : g * (g * t)⁻¹ = k := by
          simp only [t, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
          rw [mul_inv_cancel_left]
        rwa [hgt]
      have hyuv := congrArg Subtype.val (hy u v huv)
      dsimp only [u, v] at hyuv
      rw [coe_skewFixedPresheaf_map_inclHom, coe_skewFixedPresheaf_map_ofConj] at hyuv
      have htinv : t⁻¹ = g⁻¹ * k * g := by simp [t, mul_inv_rev, mul_assoc]
      rw [htinv] at hyuv
      change y.1 = (g⁻¹ * k * g) • y.1 at hyuv
      change (k : G) • (g • y.1) = g • y.1
      calc (k : G) • (g • y.1) = (k * g) • y.1 := (mul_smul k g y.1).symm
        _ = (g * (g⁻¹ * k * g)) • y.1 := by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
        _ = g • ((g⁻¹ * k * g) • y.1) := mul_smul g _ _
        _ = g • y.1 := by rw [← hyuv]
    refine ⟨⟨SkewMonoidAlgebra.single g (1 : A) • y.1, hfixed⟩, Subtype.ext ?_⟩
    exact (coe_skewFixedPresheaf_map_ofConj G ℋ A V g hg
      ⟨SkewMonoidAlgebra.single g (1 : A) • y.1, hfixed⟩).trans (inv_smul_smul g y.1)

/-- Levelwise `A^H`-module instance on `(skewFixedPresheaf G ℋ A V).obj H`. -/
noncomputable instance instModuleSkewFixedPresheaf (V : DiscreteSkewModCat.{u} G A)
    (H : (OrbitObj G ℋ)ᵒᵖ) :
    Module ((OrbitSite.ringSheaf G ℋ A).obj.obj H) ((skewFixedPresheaf G ℋ A V).obj H) :=
  inferInstanceAs (Module (FixedPoints.subring A H.unop.subgroup)
    (SkewMonoidAlgebra.fixedSubgroup G A V H.unop.subgroup))

/-- Forward functor `DiscreteSkewModCat G A ⥤ SheafOfModules (OrbitSite.ringSheaf G ℋ A)`
sending `V` to the sheaf of modules `G/H ↦ V^H`. -/
noncomputable def discreteSkewModToSheafOfModules :
    DiscreteSkewModCat.{u} G A ⥤ SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A) where
  obj V :=
    { val :=
        PresheafOfModules.ofPresheaf (skewFixedPresheaf G ℋ A V)
          fun {H K} φ r v ↦ by
            obtain ⟨g, hg, hφ⟩ := OrbitObj.exists_ofConj_eq φ.unop
            have hφ' : φ = (OrbitObj.ofConj g hg).op := Quiver.Hom.unop_inj hφ
            subst hφ'
            let r' : FixedPoints.subring A H.unop.subgroup := r
            let v' : SkewMonoidAlgebra.fixedSubgroup G A V H.unop.subgroup := v
            apply Subtype.ext
            refine (coe_skewFixedPresheaf_map_ofConj G ℋ A V g hg (r' • v')).trans ?_
            refine (SkewMonoidAlgebra.single_smul_single_one_smul g⁻¹ r'.1 v'.1).trans ?_
            rw [← OrbitSite.coe_ringSheaf_map_ofConj G ℋ g hg r',
              ← coe_skewFixedPresheaf_map_ofConj G ℋ A V g hg v']
            rfl
      isSheaf := isSheaf_skewFixedPresheaf G ℋ A V }
  map {V W} f :=
    { val :=
        PresheafOfModules.homMk
          { app := fun H ↦ AddCommGrpCat.ofHom
              { toFun := fun v ↦ ⟨f v.1, fun h hh ↦ by
                  calc SkewMonoidAlgebra.single h (1 : A) • f v.1
                      = f (SkewMonoidAlgebra.single h (1 : A) • v.1) :=
                          (f.hom.map_smul _ v.1).symm
                    _ = f v.1 := congrArg f (v.2 h hh)⟩
                map_zero' := Subtype.ext (map_zero f.hom)
                map_add' := fun _ _ ↦ Subtype.ext (map_add f.hom _ _) }
            naturality := fun {H K} φ ↦ by
              ext v; apply Subtype.ext
              obtain ⟨g, hg, hφ⟩ := OrbitObj.exists_ofConj_eq φ.unop
              have hφ' : φ = (OrbitObj.ofConj g hg).op := Quiver.Hom.unop_inj hφ
              subst hφ'
              refine (congrArg f (coe_skewFixedPresheaf_map_ofConj G ℋ A V g hg v)).trans ?_
              refine (f.hom.map_smul (SkewMonoidAlgebra.single g⁻¹ (1 : A)) v.1).trans ?_
              exact (coe_skewFixedPresheaf_map_ofConj G ℋ A W g hg ⟨f v.1, _⟩).symm }
          fun H r v ↦ Subtype.ext <| by
            change f (SkewMonoidAlgebra.single (1 : G) r.1 • v.1) =
              SkewMonoidAlgebra.single (1 : G) r.1 • f v.1
            exact f.hom.map_smul _ v.1 }
  map_id V := by ext H v; apply Subtype.ext; rfl
  map_comp f g := by ext H v; apply Subtype.ext; rfl

/-- Evaluating `(discreteSkewModToSheafOfModules G ℋ A).map f` on `op H` and `v`. -/
@[simp]
theorem discreteSkewModToSheafOfModules_map_val_app_coe
    {V W : DiscreteSkewModCat.{u} G A} (f : V ⟶ W) (H : OrbitObj G ℋ)
    (v : SkewMonoidAlgebra.fixedSubgroup G A V H.subgroup) :
    (((discreteSkewModToSheafOfModules G ℋ A).map f).val.app (op H) v).1 = f v.1 := rfl

section BackwardAndEquiv

variable [IsDiscreteAction G A]

/-- Backward functor `SheafOfModules (OrbitSite.ringSheaf G ℋ A) ⥤ DiscreteSkewModCat G A`
taking the directed colimit over cofinal open subgroups. -/
noncomputable def sheafOfModulesToDiscreteSkewMod :
    SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A) ⥤ DiscreteSkewModCat.{u} G A where
  obj ℳ := DiscreteSkewModCat.of (SkewOrbitColimit ℳ)
  map f := DiscreteSkewModCat.ofHom (SkewOrbitColimit.map f)
  map_id ℳ := by
    ext x
    induction x using SkewOrbitColimit.induction_on with
    | h H v =>
      simp only [DiscreteSkewModCat.hom_id, LinearMap.id_apply, DiscreteSkewModCat.hom_ofHom,
        SkewOrbitColimit.map_mk]; rfl
  map_comp f g := by
    ext x
    induction x using SkewOrbitColimit.induction_on with
    | h H v =>
      simp only [DiscreteSkewModCat.hom_comp, DiscreteSkewModCat.hom_ofHom,
        LinearMap.comp_apply, SkewOrbitColimit.map_mk]; rfl

/-- Evaluating `(sheafOfModulesToDiscreteSkewMod G ℋ A).map f` on `SkewOrbitColimit.mk H v`. -/
@[simp]
theorem sheafOfModulesToDiscreteSkewMod_map_mk
    {ℳ₁ ℳ₂ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)} (f : ℳ₁ ⟶ ℳ₂)
    (H : OrbitObj G ℋ) (v : ℳ₁.val.obj (op H)) :
    (sheafOfModulesToDiscreteSkewMod G ℋ A).map f (SkewOrbitColimit.mk H v) =
      SkewOrbitColimit.mk H (f.val.app (op H) v) := rfl

/-- Canonical `SkewMonoidAlgebra A G`-linear evaluation `colim (V^H) →ₗ V`. -/
noncomputable def modUnitInvHom (V : DiscreteSkewModCat.{u} G A) :
    SkewOrbitColimit ((discreteSkewModToSheafOfModules G ℋ A).obj V) →ₗ[SkewMonoidAlgebra A G]
      V :=
  let g : SkewOrbitColimit ((discreteSkewModToSheafOfModules G ℋ A).obj V) →+ V :=
    { toFun := fun x ↦
        OrbitColimit.lift
          (fun (H : OrbitObj G ℋ) (v : SkewMonoidAlgebra.fixedSubgroup G A V H.subgroup) ↦ v.1)
          (fun {L H} h (v : SkewMonoidAlgebra.fixedSubgroup G A V H.subgroup) ↦
            coe_skewFixedPresheaf_map_inclHom G ℋ A V h v) x.val
      map_zero' := by
        let H := Classical.arbitrary (OrbitObj G ℋ); rw [← SkewOrbitColimit.mk_zero H]; rfl
      map_add' := fun x y ↦ by
        obtain ⟨H, u, v, rfl, rfl⟩ := SkewOrbitColimit.exists_rep_pair x y
        rw [← SkewOrbitColimit.mk_add]; rfl }
  SkewMonoidAlgebra.linearMapOfSemilinear g
    (fun a x ↦ by
      induction x using SkewOrbitColimit.induction_on with
      | h H v =>
        obtain ⟨K, ha⟩ := IsDiscreteAction.exists_mem_fixedPoints (ℋ := ℋ) a
        obtain ⟨L, hL⟩ := OrbitObj.exists_le_inf H K
        have hLH : L.subgroup ≤ H.subgroup := hL.trans inf_le_left
        have haL : a ∈ FixedPoints.subring A L.subgroup :=
          fun ⟨l, hl⟩ ↦ ha ⟨l, (hL.trans inf_le_right) hl⟩
        rw [← SkewOrbitColimit.mk_inclHom hLH v, SkewOrbitColimit.single_one_smul_mk a haL]; rfl)
    (fun s x ↦ by
      induction x using SkewOrbitColimit.induction_on with
      | h H v =>
        obtain ⟨L, hs⟩ := OrbitObj.exists_le_conj_inv_mem H s
        rw [SkewOrbitColimit.single_smul_one_mk s hs v]
        exact (coe_skewFixedPresheaf_map_ofConj G ℋ A V s⁻¹ hs
          (v : (skewFixedPresheaf G ℋ A V).obj (op H))).trans (by rw [inv_inv]; rfl))

/-- Evaluating `modUnitInvHom` on `SkewOrbitColimit.mk H v`. -/
theorem modUnitInvHom_mk (V : DiscreteSkewModCat.{u} G A) (H : OrbitObj G ℋ)
    (v : SkewMonoidAlgebra.fixedSubgroup G A V H.subgroup) :
    modUnitInvHom G ℋ A V (SkewOrbitColimit.mk H v) = v.1 := rfl

/-- `modUnitInvHom` is bijective when `V` is a discrete skew module. -/
theorem modUnitInvHom_bijective (V : DiscreteSkewModCat.{u} G A) :
    Function.Bijective (modUnitInvHom G ℋ A V) := by
  constructor
  · intro x y hxy
    obtain ⟨L, u, v, rfl, rfl⟩ := SkewOrbitColimit.exists_rep_pair x y
    let u' : SkewMonoidAlgebra.fixedSubgroup G A V L.subgroup := u
    let v' : SkewMonoidAlgebra.fixedSubgroup G A V L.subgroup := v
    exact congrArg (SkewOrbitColimit.mk L) (Subtype.ext (hxy : u'.1 = v'.1))
  · intro v
    obtain ⟨H, hv⟩ := IsDiscreteSkewModule.exists_le_stabilizer (ℋ := ℋ) (A := A) v
    let v' : ((discreteSkewModToSheafOfModules G ℋ A).obj V).val.obj (op H) := ⟨v, hv⟩
    exact ⟨SkewOrbitColimit.mk H v', rfl⟩

/-- Componentwise unit isomorphism `V ≅ ψ(φ(V))` in `DiscreteSkewModCat G A`. -/
noncomputable def discreteSkewModUnitApp (V : DiscreteSkewModCat.{u} G A) :
    V ≅ (sheafOfModulesToDiscreteSkewMod G ℋ A).obj
      ((discreteSkewModToSheafOfModules G ℋ A).obj V) :=
  let e : SkewOrbitColimit ((discreteSkewModToSheafOfModules G ℋ A).obj V) ≃ₗ[
      SkewMonoidAlgebra A G] V :=
    LinearEquiv.ofBijective (modUnitInvHom G ℋ A V) (modUnitInvHom_bijective G ℋ A V)
  DiscreteSkewModCat.isoOfLinearEquiv e.symm

private theorem discreteSkewModUnitApp_hom_mk (V : DiscreteSkewModCat.{u} G A) (H : OrbitObj G ℋ)
    (v : SkewMonoidAlgebra.fixedSubgroup G A V H.subgroup) :
    (discreteSkewModUnitApp G ℋ A V).hom v.1 = SkewOrbitColimit.mk H v := by
  apply (modUnitInvHom_bijective G ℋ A V).1
  have hcancel : modUnitInvHom G ℋ A V ((discreteSkewModUnitApp G ℋ A V).hom v.1) = v.1 :=
    (LinearEquiv.ofBijective (modUnitInvHom G ℋ A V)
      (modUnitInvHom_bijective G ℋ A V)).apply_symm_apply v.1
  rw [hcancel, modUnitInvHom_mk]

/-- Unit isomorphism $\mathrm{Id} \cong \psi \circ \phi$ for discrete skew-group modules. -/
noncomputable def discreteSkewModUnitIso :
    𝟭 (DiscreteSkewModCat.{u} G A) ≅
      discreteSkewModToSheafOfModules G ℋ A ⋙ sheafOfModulesToDiscreteSkewMod G ℋ A :=
  NatIso.ofComponents (discreteSkewModUnitApp G ℋ A) fun {V W} f ↦ by
    ext v
    let v₀ : V := v
    obtain ⟨H, hv⟩ := IsDiscreteSkewModule.exists_le_stabilizer (ℋ := ℋ) (A := A) v₀
    apply (modUnitInvHom_bijective G ℋ A W).1
    let x₀ : SkewMonoidAlgebra.fixedSubgroup G A V H.subgroup := ⟨v₀, hv⟩
    let fx₀ : SkewMonoidAlgebra.fixedSubgroup G A W H.subgroup := ⟨f v₀, fun h hh ↦ by
      calc SkewMonoidAlgebra.single h (1 : A) • f v₀
          = f (SkewMonoidAlgebra.single h (1 : A) • v₀) := (f.hom.map_smul _ v₀).symm
        _ = f v₀ := congrArg f (hv h hh)⟩
    have h1 := discreteSkewModUnitApp_hom_mk G ℋ A V H x₀
    have h2 := discreteSkewModUnitApp_hom_mk G ℋ A W H fx₀
    have h3 : (sheafOfModulesToDiscreteSkewMod G ℋ A).map
        ((discreteSkewModToSheafOfModules G ℋ A).map f) (SkewOrbitColimit.mk H x₀) =
        SkewOrbitColimit.mk H fx₀ := rfl
    change modUnitInvHom G ℋ A W ((discreteSkewModUnitApp G ℋ A W).hom fx₀.1) =
      modUnitInvHom G ℋ A W ((sheafOfModulesToDiscreteSkewMod G ℋ A).map
        ((discreteSkewModToSheafOfModules G ℋ A).map f)
        ((discreteSkewModUnitApp G ℋ A V).hom x₀.1))
    rw [h1, h2, h3]

/-- Canonical section insertion `ℳ(G/H) →ₗ (colim ℳ)^H`. -/
noncomputable def modCounitInvApp
    (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) (H : (OrbitObj G ℋ)ᵒᵖ) :
    ℳ.val.obj H ⟶ ((discreteSkewModToSheafOfModules G ℋ A).obj
      ((sheafOfModulesToDiscreteSkewMod G ℋ A).obj ℳ)).val.obj H :=
  ModuleCat.ofHom
    { toFun := fun v ↦ ⟨SkewOrbitColimit.mk H.unop v,
        SkewOrbitColimit.mk_mem_fixedSubgroup H.unop v⟩
      map_add' := fun u v ↦ Subtype.ext (SkewOrbitColimit.mk_add H.unop u v)
      map_smul' := fun r v ↦ Subtype.ext <| by
        change SkewOrbitColimit.mk H.unop (SkewOrbitColimit.rSmul r v) =
          SkewMonoidAlgebra.single (1 : G) r.1 • SkewOrbitColimit.mk H.unop v
        exact (SkewOrbitColimit.single_one_smul_mk r.1 r.2 v).symm }

/-- `modCounitInvApp` is bijective for every sheaf of modules `ℳ` and `H`. -/
theorem modCounitInvApp_bijective
    (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) (H : (OrbitObj G ℋ)ᵒᵖ) :
    Function.Bijective (modCounitInvApp G ℋ A ℳ H) := by
  constructor
  · intro u v h; exact SkewOrbitColimit.mk_injective ℳ H.unop (congrArg Subtype.val h)
  · rintro ⟨x, hx⟩
    obtain ⟨v, hv⟩ := SkewOrbitColimit.exists_mk_eq_of_mem_fixedSubgroup ℳ H.unop hx
    exact ⟨v, Subtype.ext hv⟩

/-- Componentwise counit isomorphism `φ(ψ(ℳ)) ≅ ℳ`. -/
noncomputable def discreteSkewModCounitApp
    (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) :
    (discreteSkewModToSheafOfModules G ℋ A).obj
      ((sheafOfModulesToDiscreteSkewMod G ℋ A).obj ℳ) ≅ ℳ :=
  let natInv : (SheafOfModules.forget (OrbitSite.ringSheaf G ℋ A)).obj ℳ ≅
      (SheafOfModules.forget (OrbitSite.ringSheaf G ℋ A)).obj
        ((discreteSkewModToSheafOfModules G ℋ A).obj
          ((sheafOfModulesToDiscreteSkewMod G ℋ A).obj ℳ)) :=
    PresheafOfModules.isoMk
      (fun H ↦ (LinearEquiv.ofBijective (modCounitInvApp G ℋ A ℳ H).hom
        (modCounitInvApp_bijective G ℋ A ℳ H)).toModuleIso)
      fun {H K} φ ↦ by
        ext v
        obtain ⟨g, hg, hφ⟩ := OrbitObj.exists_ofConj_eq φ.unop
        have hφ' : φ = (OrbitObj.ofConj g hg).op := Quiver.Hom.unop_inj hφ
        subst hφ'
        have hg' : ∀ l ∈ K.unop.subgroup, (g⁻¹)⁻¹ * l * ((g⁻¹)⁻¹)⁻¹ ∈ H.unop.subgroup := by
          simpa using hg
        change (modCounitInvApp G ℋ A ℳ K (ℳ.val.map (OrbitObj.ofConj g hg).op v) :
            SkewMonoidAlgebra.fixedSubgroup G A (SkewOrbitColimit ℳ) K.unop.subgroup) =
          (((discreteSkewModToSheafOfModules G ℋ A).obj
              ((sheafOfModulesToDiscreteSkewMod G ℋ A).obj ℳ)).val.map
            (OrbitObj.ofConj g hg).op (modCounitInvApp G ℋ A ℳ H v) :
            SkewMonoidAlgebra.fixedSubgroup G A (SkewOrbitColimit ℳ) K.unop.subgroup)
        apply Subtype.ext
        refine Eq.trans ?_ (coe_skewFixedPresheaf_map_ofConj G ℋ A
          ((sheafOfModulesToDiscreteSkewMod G ℋ A).obj ℳ) g hg
          (⟨SkewOrbitColimit.mk H.unop v,
            SkewOrbitColimit.mk_mem_fixedSubgroup H.unop v⟩ :
            SkewMonoidAlgebra.fixedSubgroup G A (SkewOrbitColimit ℳ) H.unop.subgroup)).symm
        change SkewOrbitColimit.mk K.unop (ℳ.val.restrictₛₗ (OrbitObj.ofConj g hg).op v) =
          SkewMonoidAlgebra.single g⁻¹ (1 : A) • SkewOrbitColimit.mk H.unop v
        rw [SkewOrbitColimit.single_smul_one_mk g⁻¹ hg' v]
        have heq_mor : OrbitObj.ofConj (g⁻¹)⁻¹ hg' = OrbitObj.ofConj g hg := by
          apply OrbitObj.hom_ext_one; simp
        rw [heq_mor]
  ((SheafOfModules.fullyFaithfulForget (OrbitSite.ringSheaf G ℋ A)).preimageIso natInv).symm

/-- Counit isomorphism $\phi \circ \psi \cong \mathrm{Id}$ for sheaves of modules over
`OrbitSite.ringSheaf G ℋ A`. -/
noncomputable def discreteSkewModCounitIso :
    sheafOfModulesToDiscreteSkewMod G ℋ A ⋙ discreteSkewModToSheafOfModules G ℋ A ≅
      𝟭 (SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) :=
  NatIso.ofComponents (discreteSkewModCounitApp G ℋ A) fun {ℳ₁ ℳ₂} f ↦ by
    rw [← cancel_epi (discreteSkewModCounitApp G ℋ A ℳ₁).inv, ← Category.assoc,
      Iso.inv_hom_id_assoc, ← cancel_mono (discreteSkewModCounitApp G ℋ A ℳ₂).inv,
      Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    ext H v; apply Subtype.ext; rfl

/-- **Artin's Equivalence for Discrete Skew-Group Modules**: when `G` acts discretely on `A`,
`DiscreteSkewModCat G A` is equivalent to `SheafOfModules (OrbitSite.ringSheaf G ℋ A)`. -/
noncomputable def discreteSkewModEquivSheafOfModules :
    DiscreteSkewModCat.{u} G A ≌ SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A) where
  functor := discreteSkewModToSheafOfModules G ℋ A
  inverse := sheafOfModulesToDiscreteSkewMod G ℋ A
  unitIso := discreteSkewModUnitIso G ℋ A
  counitIso := discreteSkewModCounitIso G ℋ A
  functor_unitIso_comp V := by
    change (discreteSkewModToSheafOfModules G ℋ A).map (discreteSkewModUnitApp G ℋ A V).hom ≫
      (discreteSkewModCounitApp G ℋ A
        ((discreteSkewModToSheafOfModules G ℋ A).obj V)).hom = 𝟙 _
    rw [← cancel_mono (discreteSkewModCounitApp G ℋ A
        ((discreteSkewModToSheafOfModules G ℋ A).obj V)).inv,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    ext H v; apply Subtype.ext
    change (discreteSkewModUnitApp G ℋ A V).hom v.1 = SkewOrbitColimit.mk H.unop v
    exact discreteSkewModUnitApp_hom_mk G ℋ A V H.unop v

/-- Forward functor of `discreteSkewModEquivSheafOfModules`. -/
@[grind =]
theorem discreteSkewModEquivSheafOfModules_functor :
    (discreteSkewModEquivSheafOfModules G ℋ A).functor =
      discreteSkewModToSheafOfModules G ℋ A := rfl

/-- Inverse functor of `discreteSkewModEquivSheafOfModules`. -/
@[grind =]
theorem discreteSkewModEquivSheafOfModules_inverse :
    (discreteSkewModEquivSheafOfModules G ℋ A).inverse =
      sheafOfModulesToDiscreteSkewMod G ℋ A := rfl

/-- Unit of `discreteSkewModEquivSheafOfModules` evaluated on `v ∈ V^H` gives `mk H v`. -/
@[grind =]
theorem discreteSkewModEquivSheafOfModules_unit_apply_coe (V : DiscreteSkewModCat.{u} G A)
    (H : OrbitObj G ℋ) (v : SkewMonoidAlgebra.fixedSubgroup G A V H.subgroup) :
    (discreteSkewModEquivSheafOfModules G ℋ A).unitIso.hom.app V v.1 =
      SkewOrbitColimit.mk H v :=
  discreteSkewModUnitApp_hom_mk G ℋ A V H v

/-- Inverse of the counit of `discreteSkewModEquivSheafOfModules` inserts `v` into
`SkewOrbitColimit`. -/
@[grind =]
theorem discreteSkewModEquivSheafOfModules_counit_inv_apply_coe
    (ℳ : SheafOfModules.{u} (OrbitSite.ringSheaf G ℋ A)) (H : OrbitObj G ℋ)
    (v : ℳ.val.obj (op H)) :
    (((discreteSkewModEquivSheafOfModules G ℋ A).counitIso.inv.app ℳ).val.app (op H) v).1 =
      SkewOrbitColimit.mk H v := rfl

end BackwardAndEquiv

end ModuleEquivalence

/-! ### 5. Non-Vacuity Witness -/

section NonVacuity

/-- Non-vacuity witness: `SwapIntPair` viewed as a discrete module over
`SkewMonoidAlgebra SwapIntPair (Multiplicative (ZMod 2))` provides a `[Nontrivial]` object in
`DiscreteSkewModCat` with strictly smaller fixed subgroup at `⊤` than at `⊥`. -/
theorem exists_nontrivial_discreteSkewMod_swap :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (ℋ : Set (Subgroup G)) (_ : IsCofinalOpenSubgroups ℋ)
      (A : Type) (_ : CommRing A) (_ : MulSemiringAction G A) (_ : IsDiscreteAction G A)
      (V : DiscreteSkewModCat.{0} G A) (Hbot Htop : OrbitObj G ℋ),
      Nontrivial G ∧ Nontrivial A ∧ Nontrivial V ∧
        ∃ v : SkewMonoidAlgebra.fixedSubgroup G A V Hbot.subgroup,
          v.1 ∉ SkewMonoidAlgebra.fixedSubgroup G A V Htop.subgroup := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let _ : IsCofinalOpenSubgroups (Set.univ : Set (Subgroup (Multiplicative (ZMod 2)))) :=
    isCofinalOpenSubgroups_univ_of_discreteTopology _
  let _ : Module (SkewMonoidAlgebra SwapIntPair (Multiplicative (ZMod 2))) SwapIntPair :=
    SkewMonoidAlgebra.moduleOfSemilinear (Multiplicative (ZMod 2)) SwapIntPair SwapIntPair
      fun g a v ↦ smul_mul' g a v
  let _ : IsDiscreteSkewModule (Multiplicative (ZMod 2)) SwapIntPair SwapIntPair :=
    SkewMonoidAlgebra.isDiscreteSkewModule_of_semilinear (Multiplicative (ZMod 2)) SwapIntPair
      SwapIntPair fun g a v ↦ smul_mul' g a v
  let V : DiscreteSkewModCat.{0} (Multiplicative (ZMod 2)) SwapIntPair :=
    DiscreteSkewModCat.of SwapIntPair
  refine ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, inferInstance, Set.univ,
    inferInstance, SwapIntPair, inferInstance, inferInstance, inferInstance,
    V, ⟨⊥, trivial⟩, ⟨⊤, trivial⟩,
    ⟨⟨1, Multiplicative.ofAdd (1 : ZMod 2), by decide⟩⟩, inferInstance,
    inferInstanceAs (Nontrivial SwapIntPair), ?_⟩
  refine ⟨⟨⟨1, 0⟩, fun h hh ↦ by
    rw [Subgroup.mem_bot] at hh; subst hh
    change SkewMonoidAlgebra.single (1 : Multiplicative (ZMod 2)) (1 : SwapIntPair) •
      (⟨1, 0⟩ : SwapIntPair) = ⟨1, 0⟩
    rw [← SkewMonoidAlgebra.one_def, one_smul]⟩, fun hmem ↦ ?_⟩
  have hact := hmem (Multiplicative.ofAdd (1 : ZMod 2)) (Subgroup.mem_top _)
  change (SkewMonoidAlgebra.moduleOfSemilinear (Multiplicative (ZMod 2)) SwapIntPair SwapIntPair
      fun g a v ↦ smul_mul' g a v).smul
      (SkewMonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : SwapIntPair))
      (⟨1, 0⟩ : SwapIntPair) = ⟨1, 0⟩ at hact
  rw [SkewMonoidAlgebra.moduleOfSemilinear_single_smul, one_smul] at hact
  have hfst := congrArg SwapIntPair.fst hact
  rw [SwapIntPair.smul_def] at hfst
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  simp [hne] at hfst

end NonVacuity

end CategoryTheory
