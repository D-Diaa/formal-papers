module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Stabilizer.KernelPair
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.GroupTheory.Coset.Defs

import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Subobject.Types
import Mathlib.Data.Fin.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Push
import Mathlib.Tactic.Set
import TauCeti.CategoryTheory.Monoidal.Cartesian.FixedPoint
import TauCeti.CategoryTheory.Monoidal.Cartesian.Stabilizer.Preservation
import TauCeti.CategoryTheory.Monoidal.Grp.Subobject

/-!
# Cartesian Stabilizer and Internal Action Logic Bridge

Bridges internal stabilizers and orbit morphisms in cartesian monoidal categories with internal
categorical logic predicates, internal equivalence relations, subobject transport, and
global-element
specialization under standard Lean axioms.

## Main declarations

* `CategoryTheory.ActionNervePartialInterop.IsInternalIsotropy`,
  `CategoryTheory.ActionNervePartialInterop.internalIsotropyPred`: internal isotropy on
  `g : T ⟶ G` relative to `x : 𝟙_ C ⟶ X`.
* `CategoryTheory.ActionNervePartialInterop.stabilizerPoints_globalElement_subgroup`,
  `CategoryTheory.ActionNervePartialInterop.mem_stabilizerPoints_unit_iff`,
  `CategoryTheory.ActionNervePartialInterop.mem_stabilizerPoints_unit_iff_orbitMap`,
  `CategoryTheory.ActionNervePartialInterop.stabilizerPoints_smul_unit`: global-element
  specialization to `MulAction.stabilizer (𝟙_ C ⟶ G) x` and subgroup action lemmas.
* `CategoryTheory.ActionNervePartialInterop.OrbitTranslatePred`: orbit-translate coset predicates
  bridged to `TauCeti.orbitFiber`.
* `CategoryTheory.ActionNervePartialInterop.InternalOrbitKernelRel`,
  `CategoryTheory.ActionNervePartialInterop.InternalActionOrbitRel`: internal equivalence relations,
  quotient bijections, kernel-pair factorizations, and categorical refl/symm/trans morphisms.
* `CategoryTheory.ActionNervePartialInterop.stabilizerPoints_subobject_conj_equiv`,
  `CategoryTheory.ActionNervePartialInterop.conjGroupIso`,
  `CategoryTheory.ActionNervePartialInterop.stabilizer_grpObj_unique`: conjugation transport of
  stabilizers, presheaves, equivalence relations, and subobjects.
* Concrete nontrivial separation and subobject witnesses on `Equiv.Perm (Fin 3)` acting on `Fin 3`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ModObj Opposite
open scoped Pointwise

namespace CategoryTheory.ActionNervePartialInterop

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-! ## Section 1: Internal Isotropy Predicates -/

section Isotropy

variable (G : C) [MonObj G] {X Y : C} [ModObj G X] [ModObj G Y] (x : 𝟙_ C ⟶ X)

/-- `g : T ⟶ G` is internally isotropic at `x` when `g • (toUnit T ≫ x) = toUnit T ≫ x`. -/
def IsInternalIsotropy {T : C} (g : T ⟶ G) : Prop := g • (toUnit T ≫ x) = toUnit T ≫ x

/-- Unapplied definitional unfolding of `IsInternalIsotropy`. -/
theorem isInternalIsotropy_def {T : C} (g : T ⟶ G) :
    IsInternalIsotropy G x g = (g • (toUnit T ≫ x) = toUnit T ≫ x) := by
  unfold IsInternalIsotropy; rfl

/-- Characterization of `IsInternalIsotropy` via the `T`-point action on `toUnit T ≫ x`. -/
@[simp, grind =]
theorem isInternalIsotropy_iff {T : C} (g : T ⟶ G) :
    IsInternalIsotropy G x g ↔ g • (toUnit T ≫ x) = toUnit T ≫ x := by
  unfold IsInternalIsotropy; rfl

/-- Internal isotropy at `x` expressed via `TauCeti.orbitMap G x`. -/
theorem isInternalIsotropy_iff_orbitMap {T : C} (g : T ⟶ G) :
    IsInternalIsotropy G x g ↔ g ≫ TauCeti.orbitMap G x = toUnit T ≫ x := by
  rw [isInternalIsotropy_iff, TauCeti.comp_orbitMap]

/-- Context-indexed predicate of internally isotropic `T`-points of `G` fixing `x`. -/
def internalIsotropyPred (T : C) : (T ⟶ G) → Prop := fun g ↦ IsInternalIsotropy G x g

/-- Unapplied definitional unfolding of `internalIsotropyPred`. -/
theorem internalIsotropyPred_def (T : C) :
    internalIsotropyPred G x T = fun g ↦ IsInternalIsotropy G x g := by
  unfold internalIsotropyPred; rfl

/-- Pointwise evaluation of `internalIsotropyPred`. -/
@[simp, grind =]
theorem internalIsotropyPred_apply (T : C) (g : T ⟶ G) :
    internalIsotropyPred G x T g ↔ g • (toUnit T ≫ x) = toUnit T ≫ x := by
  unfold internalIsotropyPred IsInternalIsotropy; rfl

/-- The identity `T`-point is internally isotropic. -/
theorem isInternalIsotropy_one (T : C) : IsInternalIsotropy G x (1 : T ⟶ G) := by
  rw [isInternalIsotropy_iff, _root_.one_smul]

/-- Internal isotropy is closed under pointwise multiplication of `T`-points. -/
theorem isInternalIsotropy_mul {T : C} {g₁ g₂ : T ⟶ G}
    (h₁ : IsInternalIsotropy G x g₁) (h₂ : IsInternalIsotropy G x g₂) :
    IsInternalIsotropy G x (g₁ * g₂) := by
  rw [isInternalIsotropy_iff] at h₁ h₂ ⊢; rw [SemigroupAction.mul_smul, h₂, h₁]

/-- Internal isotropy is stable under context substitution along `f : T' ⟶ T`. -/
theorem isInternalIsotropy_comp {T T' : C} (f : T' ⟶ T) {g : T ⟶ G}
    (hg : IsInternalIsotropy G x g) : IsInternalIsotropy G x (f ≫ g) := by
  rw [isInternalIsotropy_iff_orbitMap] at hg ⊢
  rw [Category.assoc, hg, ← Category.assoc, toUnit_unique (f ≫ toUnit T) (toUnit T')]

/-- Context substitution stability for `internalIsotropyPred`. -/
theorem internalIsotropyPred_comp {T T' : C} (f : T' ⟶ T) {g : T ⟶ G}
    (hg : internalIsotropyPred G x T g) : internalIsotropyPred G x T' (f ≫ g) :=
  isInternalIsotropy_comp G x f hg

/-- Equivariant morphisms preserve internal isotropy. -/
theorem isInternalIsotropy_map (φ : X ⟶ Y) [IsModHom G φ] {T : C} {g : T ⟶ G}
    (hg : IsInternalIsotropy G x g) : IsInternalIsotropy G (x ≫ φ) g := by
  rw [isInternalIsotropy_iff] at hg ⊢
  rw [← Category.assoc, ← IsModHom.map_smul φ g (toUnit T ≫ x), hg]

/-- Monic equivariant morphisms reflect internal isotropy. -/
theorem isInternalIsotropy_of_map_mono (φ : X ⟶ Y) [IsModHom G φ] [Mono φ] {T : C} {g : T ⟶ G}
    (hg : IsInternalIsotropy G (x ≫ φ) g) : IsInternalIsotropy G x g := by
  rw [isInternalIsotropy_iff] at hg ⊢
  apply (cancel_mono φ).mp; rw [IsModHom.map_smul, Category.assoc]; exact hg

/-- Monic equivariant morphisms preserve and reflect internal isotropy. -/
theorem isInternalIsotropy_map_iff_of_mono (φ : X ⟶ Y) [IsModHom G φ] [Mono φ] {T : C}
    (g : T ⟶ G) : IsInternalIsotropy G (x ≫ φ) g ↔ IsInternalIsotropy G x g :=
  ⟨isInternalIsotropy_of_map_mono G x φ, isInternalIsotropy_map G x φ⟩

/-- All `T`-points of `G` are internally isotropic at `x` iff `orbitMap G x` is constant. -/
theorem isInternalIsotropy_forall_iff_orbitMap_const :
    (∀ ⦃T : C⦄ (g : T ⟶ G), IsInternalIsotropy G x g) ↔ TauCeti.orbitMap G x = toUnit G ≫ x := by
  simpa only [isInternalIsotropy_iff, TauCeti.isFixedPoint_iff] using
    (TauCeti.isFixedPoint_iff_forall_smul (G := G) (x := x)).symm

end Isotropy

section GroupIsotropy

variable (G : C) [GrpObj G] {X Y : C} [ModObj G X] [ModObj G Y] (x : 𝟙_ C ⟶ X)

/-- For a group object `G`, internal isotropy matches membership in `TauCeti.stabilizerPoints`. -/
theorem isInternalIsotropy_iff_mem_stabilizerPoints {T : C} (g : T ⟶ G) :
    IsInternalIsotropy G x g ↔ g ∈ TauCeti.stabilizerPoints G x T := by
  rw [isInternalIsotropy_iff, MulAction.mem_stabilizer_iff]

/-- Predicate equality between `internalIsotropyPred` and `TauCeti.stabilizerPoints`. -/
theorem internalIsotropyPred_eq_mem_stabilizerPoints (T : C) :
    internalIsotropyPred G x T = fun g ↦ g ∈ TauCeti.stabilizerPoints G x T := by
  funext g; exact propext (isInternalIsotropy_iff_mem_stabilizerPoints G x g)

/-- For a group object, internal isotropy is closed under pointwise inversion. -/
theorem isInternalIsotropy_inv {T : C} {g : T ⟶ G} (hg : IsInternalIsotropy G x g) :
    IsInternalIsotropy G x g⁻¹ := by
  rw [isInternalIsotropy_iff] at hg ⊢; exact (inv_smul_eq_iff).mpr hg.symm

/-- Inversion preserves and reflects internal isotropy for group objects. -/
theorem isInternalIsotropy_inv_iff {T : C} (g : T ⟶ G) :
    IsInternalIsotropy G x g⁻¹ ↔ IsInternalIsotropy G x g :=
  ⟨fun h ↦ by simpa only [inv_inv] using isInternalIsotropy_inv G x h, isInternalIsotropy_inv G x⟩

/-- Equivariant morphisms induce inclusions on stabilizer subgroups. -/
theorem stabilizerPoints_le_map (φ : X ⟶ Y) [IsModHom G φ] (T : C) :
    TauCeti.stabilizerPoints G x T ≤ TauCeti.stabilizerPoints G (x ≫ φ) T := by
  intro g hg; rw [← isInternalIsotropy_iff_mem_stabilizerPoints] at hg ⊢
  exact isInternalIsotropy_map G x φ hg

/-- Monic equivariant morphisms preserve stabilizer subgroups exactly. -/
theorem stabilizerPoints_map_eq_of_mono (φ : X ⟶ Y) [IsModHom G φ] [Mono φ] (T : C) :
    TauCeti.stabilizerPoints G (x ≫ φ) T = TauCeti.stabilizerPoints G x T := by
  ext g; simp only [← isInternalIsotropy_iff_mem_stabilizerPoints]
  exact isInternalIsotropy_map_iff_of_mono G x φ g

/-- Internal isotropy is equivalent to factoring through `TauCeti.stabilizer G x`. -/
theorem isInternalIsotropy_iff_exists_stabilizer [HasPullback (TauCeti.orbitMap G x) x]
    {T : C} (g : T ⟶ G) :
    IsInternalIsotropy G x g ↔
      ∃ s : T ⟶ TauCeti.stabilizer G x, s ≫ TauCeti.stabilizer.incl G x = g := by
  rw [isInternalIsotropy_iff_mem_stabilizerPoints, TauCeti.stabilizer.exists_lift_iff]

/-- A monoidal functor preserving the stabilizer pullback preserves `stabilizer.incl` isotropy. -/
theorem stabilizer_incl_map_isInternalIsotropy {D : Type*} [Category* D]
    [CartesianMonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    [HasPullback (TauCeti.orbitMap G x) x] [PreservesLimit (cospan (TauCeti.orbitMap G x) x) F] :
    let _ := F.monObjObj G; let _ := Functor.modObjObj F G X
    IsInternalIsotropy (F.obj G) (Functor.LaxMonoidal.ε F ≫ F.map x)
      (F.map (TauCeti.stabilizer.incl G x)) := by
  let _ := F.monObjObj G; let _ := Functor.modObjObj F G X
  rw [isInternalIsotropy_iff_orbitMap]; exact (Functor.isPullback_map_orbitFiber F G x x).w

/-! ## Section 2: Global-Element Specialization -/

/-- Specializing `stabilizerPoints` to `𝟙_ C` recovers `MulAction.stabilizer (𝟙_ C ⟶ G) x`. -/
theorem stabilizerPoints_globalElement_subgroup :
    TauCeti.stabilizerPoints G x (𝟙_ C) = MulAction.stabilizer (𝟙_ C ⟶ G) x := by
  ext g
  simp only [TauCeti.stabilizerPoints, MulAction.mem_stabilizer_iff, toUnit_unit, Category.id_comp]

/-- Membership in `TauCeti.stabilizerPoints G x (𝟙_ C)` on global points. -/
theorem mem_stabilizerPoints_unit_iff (g : 𝟙_ C ⟶ G) :
    g ∈ TauCeti.stabilizerPoints G x (𝟙_ C) ↔ g • x = x := by
  rw [stabilizerPoints_globalElement_subgroup, MulAction.mem_stabilizer_iff]

/-- Membership in `TauCeti.stabilizerPoints G x (𝟙_ C)` via `TauCeti.orbitMap`. -/
theorem mem_stabilizerPoints_unit_iff_orbitMap (g : 𝟙_ C ⟶ G) :
    g ∈ TauCeti.stabilizerPoints G x (𝟙_ C) ↔ g ≫ TauCeti.orbitMap G x = x := by
  rw [mem_stabilizerPoints_unit_iff, TauCeti.comp_orbitMap, toUnit_unit, Category.id_comp]

/-- On global points `g : 𝟙_ C ⟶ G`, `IsInternalIsotropy` reduces to `g • x = x`. -/
theorem isInternalIsotropy_unit_iff (g : 𝟙_ C ⟶ G) : IsInternalIsotropy G x g ↔ g • x = x := by
  rw [isInternalIsotropy_iff, toUnit_unit, Category.id_comp]

/-- On global points `g : 𝟙_ C ⟶ G`, `IsInternalIsotropy` reduces to `g ≫ orbitMap G x = x`. -/
theorem isInternalIsotropy_unit_iff_orbitMap (g : 𝟙_ C ⟶ G) :
    IsInternalIsotropy G x g ↔ g ≫ TauCeti.orbitMap G x = x := by
  rw [isInternalIsotropy_unit_iff, TauCeti.comp_orbitMap, toUnit_unit, Category.id_comp]

/-- Subgroup elements of `stabilizerPoints G x T` fix `toUnit T ≫ x`. -/
theorem stabilizerPoints_smul_unit (T : C) (g : TauCeti.stabilizerPoints G x T) :
    g • (toUnit T ≫ x) = toUnit T ≫ x := by
  rw [Subgroup.smul_def]; exact (isInternalIsotropy_iff_mem_stabilizerPoints G x g.1).mpr g.2

/-- Group equivalence `(𝟙_ C ⟶ TauCeti.stabilizer G x) ≃* MulAction.stabilizer (𝟙_ C ⟶ G) x`. -/
def stabilizerHomUnitMulEquiv [HasPullback (TauCeti.orbitMap G x) x] :
    (𝟙_ C ⟶ TauCeti.stabilizer G x) ≃* MulAction.stabilizer (𝟙_ C ⟶ G) x :=
  (TauCeti.stabilizer.homMulEquiv G x (𝟙_ C)).trans
    (MulEquiv.subgroupCongr (stabilizerPoints_globalElement_subgroup G x))

/-- Underlying global point of `stabilizerHomUnitMulEquiv`. -/
@[simp, grind =]
theorem stabilizerHomUnitMulEquiv_apply_coe [HasPullback (TauCeti.orbitMap G x) x]
    (s : 𝟙_ C ⟶ TauCeti.stabilizer G x) :
    (stabilizerHomUnitMulEquiv G x s : 𝟙_ C ⟶ G) = s ≫ TauCeti.stabilizer.incl G x := by
  unfold stabilizerHomUnitMulEquiv; simp only [MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, TauCeti.stabilizer.homMulEquiv_apply_coe]

end GroupIsotropy

/-! ## Section 3: Translate and Orbit-Fiber Coset Predicates -/

section OrbitTranslate

variable (G : C) [MonObj G] {X Y : C} [ModObj G X] [ModObj G Y] (x y : 𝟙_ C ⟶ X)

/-- A `T`-point `g : T ⟶ G` translates `x` to `y` if `g • (toUnit T ≫ x) = toUnit T ≫ y`. -/
def OrbitTranslatePred (T : C) (g : T ⟶ G) : Prop := g • (toUnit T ≫ x) = toUnit T ≫ y

/-- Unapplied definitional unfolding of `OrbitTranslatePred`. -/
theorem orbitTranslatePred_def (T : C) (g : T ⟶ G) :
    OrbitTranslatePred G x y T g = (g • (toUnit T ≫ x) = toUnit T ≫ y) := by
  unfold OrbitTranslatePred; rfl

/-- Characterization of `OrbitTranslatePred` via the action on `toUnit T ≫ x`. -/
@[simp, grind =]
theorem orbitTranslatePred_iff (T : C) (g : T ⟶ G) :
    OrbitTranslatePred G x y T g ↔ g • (toUnit T ≫ x) = toUnit T ≫ y := by
  unfold OrbitTranslatePred; rfl

/-- Characterization of `OrbitTranslatePred` via `TauCeti.orbitMap`. -/
theorem orbitTranslatePred_iff_orbitMap (T : C) (g : T ⟶ G) :
    OrbitTranslatePred G x y T g ↔ g ≫ TauCeti.orbitMap G x = toUnit T ≫ y := by
  rw [orbitTranslatePred_iff, TauCeti.comp_orbitMap]

/-- Self-translation reduces to internal isotropy. -/
theorem orbitTranslatePred_self_iff (T : C) (g : T ⟶ G) :
    OrbitTranslatePred G x x T g ↔ IsInternalIsotropy G x g := by
  rw [orbitTranslatePred_iff, isInternalIsotropy_iff]

/-- Context substitution stability for `OrbitTranslatePred`. -/
theorem orbitTranslatePred_comp {T T' : C} (f : T' ⟶ T) {g : T ⟶ G}
    (hg : OrbitTranslatePred G x y T g) : OrbitTranslatePred G x y T' (f ≫ g) := by
  rw [orbitTranslatePred_iff_orbitMap] at hg ⊢
  rw [Category.assoc, hg, ← Category.assoc, toUnit_unique (f ≫ toUnit T) (toUnit T')]

/-- Equivariant morphisms preserve `OrbitTranslatePred`. -/
theorem orbitTranslatePred_map (φ : X ⟶ Y) [IsModHom G φ] {T : C} {g : T ⟶ G}
    (hg : OrbitTranslatePred G x y T g) : OrbitTranslatePred G (x ≫ φ) (y ≫ φ) T g := by
  rw [orbitTranslatePred_iff] at hg ⊢
  rw [← Category.assoc, ← IsModHom.map_smul φ g (toUnit T ≫ x), hg, Category.assoc]

/-- Monic equivariant morphisms preserve and reflect `OrbitTranslatePred`. -/
theorem orbitTranslatePred_map_iff_of_mono (φ : X ⟶ Y) [IsModHom G φ] [Mono φ] {T : C}
    (g : T ⟶ G) : OrbitTranslatePred G (x ≫ φ) (y ≫ φ) T g ↔ OrbitTranslatePred G x y T g := by
  refine ⟨fun hg ↦ ?_, orbitTranslatePred_map G x y φ⟩
  rw [orbitTranslatePred_iff] at hg ⊢; apply (cancel_mono φ).mp
  rw [IsModHom.map_smul, Category.assoc]; simpa only [Category.assoc] using hg

/-- Identification of `{g : T ⟶ G | g ≫ orbitMap G x = toUnit T ≫ y}` with `OrbitTranslatePred`. -/
theorem orbitTranslateSet_eq_setOf (T : C) :
    {g : T ⟶ G | g ≫ TauCeti.orbitMap G x = toUnit T ≫ y} =
      {g : T ⟶ G | OrbitTranslatePred G x y T g} := by
  ext g; exact (orbitTranslatePred_iff_orbitMap G x y T g).symm

/-- `OrbitTranslatePred G x y T g` holds iff `g` factors through `TauCeti.orbitFiber G x y`. -/
theorem orbitTranslatePred_iff_exists_orbitFiber [HasPullback (TauCeti.orbitMap G x) y]
    {T : C} (g : T ⟶ G) :
    OrbitTranslatePred G x y T g ↔
      ∃ s : T ⟶ TauCeti.orbitFiber G x y, s ≫ TauCeti.orbitFiber.incl G x y = g := by
  rw [orbitTranslatePred_iff_orbitMap, TauCeti.orbitFiber.exists_lift_iff]

/-- Equiv `(T ⟶ TauCeti.orbitFiber G x y) ≃ {g : T ⟶ G // OrbitTranslatePred G x y T g}`. -/
def orbitFiberHomEquiv [HasPullback (TauCeti.orbitMap G x) y] (T : C) :
    (T ⟶ TauCeti.orbitFiber G x y) ≃ {g : T ⟶ G // OrbitTranslatePred G x y T g} where
  toFun s := ⟨s ≫ TauCeti.orbitFiber.incl G x y,
    (orbitTranslatePred_iff_exists_orbitFiber G x y _).mpr ⟨s, rfl⟩⟩
  invFun g :=
    TauCeti.orbitFiber.lift G x y g.1 ((orbitTranslatePred_iff_orbitMap G x y T g.1).mp g.2)
  left_inv s := by apply TauCeti.orbitFiber.hom_ext; simp only [TauCeti.orbitFiber.lift_incl]
  right_inv g := Subtype.ext (TauCeti.orbitFiber.lift_incl _ _ _ _ _)

/-- Forward evaluation of `orbitFiberHomEquiv`. -/
@[simp, grind =]
theorem orbitFiberHomEquiv_apply_coe [HasPullback (TauCeti.orbitMap G x) y] (T : C)
    (s : T ⟶ TauCeti.orbitFiber G x y) :
    (orbitFiberHomEquiv G x y T s : T ⟶ G) = s ≫ TauCeti.orbitFiber.incl G x y := by
  unfold orbitFiberHomEquiv; rfl

/-- Inverse evaluation of `orbitFiberHomEquiv`. -/
@[simp, grind =]
theorem orbitFiberHomEquiv_symm_apply [HasPullback (TauCeti.orbitMap G x) y] (T : C)
    (g : {g : T ⟶ G // OrbitTranslatePred G x y T g}) :
    (orbitFiberHomEquiv G x y T).symm g =
      TauCeti.orbitFiber.lift G x y g.1 ((orbitTranslatePred_iff_orbitMap G x y T g.1).mp g.2) := by
  unfold orbitFiberHomEquiv; rfl

end OrbitTranslate

section OrbitTranslateGroup

variable (G : C) [GrpObj G] {X : C} [ModObj G X] (x y : 𝟙_ C ⟶ X)

/-- Swapping source and target of `OrbitTranslatePred` via inversion. -/
theorem orbitTranslatePred_inv_iff (T : C) (g : T ⟶ G) :
    OrbitTranslatePred G x y T g ↔ OrbitTranslatePred G y x T g⁻¹ := by
  rw [orbitTranslatePred_iff, orbitTranslatePred_iff, smul_eq_iff_eq_inv_smul, eq_comm]

/-- `g` translates `x` to `h • x` iff `(toUnit T ≫ h)⁻¹ * g ∈ TauCeti.stabilizerPoints G x T`. -/
theorem orbitTranslatePred_smul_iff (h : 𝟙_ C ⟶ G) (T : C) (g : T ⟶ G) :
    OrbitTranslatePred G x (h • x) T g ↔ (toUnit T ≫ h)⁻¹ * g ∈ TauCeti.stabilizerPoints G x T := by
  refine ⟨fun hg ↦ TauCeti.inv_mul_mem_stabilizerPoints G x h
      ((orbitTranslatePred_iff_orbitMap G x _ T g).mp hg), fun hg ↦ ?_⟩
  have hmul := TauCeti.mul_comp_orbitMap_of_mem G x h hg
  rw [mul_inv_cancel_left] at hmul; exact (orbitTranslatePred_iff_orbitMap G x _ T g).mpr hmul

/-- The fiber of `T`-points sending `x` to `h • x` is a left coset of `stabilizerPoints G x T`. -/
theorem orbitTranslateSet_smul_eq_leftCoset (h : 𝟙_ C ⟶ G) (T : C) :
    {g : T ⟶ G | g ≫ TauCeti.orbitMap G x = toUnit T ≫ (h • x)} =
      (toUnit T ≫ h) • (TauCeti.stabilizerPoints G x T : Set (T ⟶ G)) := by
  ext g; rw [Set.mem_ofPred_eq, ← orbitTranslatePred_iff_orbitMap, orbitTranslatePred_smul_iff,
    mem_leftCoset_iff, SetLike.mem_coe]

/-- Bijection between `T`-points translating `x` to `h • x` and `stabilizerPoints G x T`. -/
def orbitTranslateSmulEquivStabilizerPoints (h : 𝟙_ C ⟶ G) (T : C) :
    {g : T ⟶ G // OrbitTranslatePred G x (h • x) T g} ≃ TauCeti.stabilizerPoints G x T where
  toFun g := ⟨(toUnit T ≫ h)⁻¹ * g.1, (orbitTranslatePred_smul_iff G x h T g.1).mp g.2⟩
  invFun s := ⟨(toUnit T ≫ h) * s.1, (orbitTranslatePred_smul_iff G x h T _).mpr (by
    simpa only [inv_mul_cancel_left] using s.2)⟩
  left_inv g := Subtype.ext (mul_inv_cancel_left _ _)
  right_inv s := Subtype.ext (inv_mul_cancel_left _ _)

/-- Forward evaluation of `orbitTranslateSmulEquivStabilizerPoints`. -/
@[simp, grind =]
theorem orbitTranslateSmulEquivStabilizerPoints_apply_coe (h : 𝟙_ C ⟶ G) (T : C)
    (g : {g : T ⟶ G // OrbitTranslatePred G x (h • x) T g}) :
    (orbitTranslateSmulEquivStabilizerPoints G x h T g : T ⟶ G) = (toUnit T ≫ h)⁻¹ * g.1 := by
  unfold orbitTranslateSmulEquivStabilizerPoints; rfl

/-- Inverse evaluation of `orbitTranslateSmulEquivStabilizerPoints`. -/
@[simp, grind =]
theorem orbitTranslateSmulEquivStabilizerPoints_symm_apply_coe (h : 𝟙_ C ⟶ G) (T : C)
    (s : TauCeti.stabilizerPoints G x T) :
    ((orbitTranslateSmulEquivStabilizerPoints G x h T).symm s : T ⟶ G) = (toUnit T ≫ h) * s.1 := by
  unfold orbitTranslateSmulEquivStabilizerPoints; rfl

/-- Compatibility of `TauCeti.stabilizer.fiberSmulIso` with `orbitFiberHomEquiv`. -/
theorem orbitFiberHomEquiv_fiberSmulIso_hom [HasPullback (TauCeti.orbitMap G x) x]
    (h : 𝟙_ C ⟶ G) [HasPullback (TauCeti.orbitMap G x) (h • x)] (T : C)
    (s : T ⟶ TauCeti.orbitFiber G x (h • x)) :
    TauCeti.stabilizer.homMulEquiv G x T (s ≫ (TauCeti.stabilizer.fiberSmulIso G x h).hom) =
      orbitTranslateSmulEquivStabilizerPoints G x h T (orbitFiberHomEquiv G x (h • x) T s) := by
  ext1; simp only [TauCeti.stabilizer.homMulEquiv_apply_coe, Category.assoc,
    TauCeti.stabilizer.fiberSmulIso_hom_incl, MonObj.comp_mul, GrpObj.comp_inv,
    orbitTranslateSmulEquivStabilizerPoints_apply_coe, orbitFiberHomEquiv_apply_coe]
  rw [← Category.assoc, toUnit_unique (s ≫ toUnit _)]

end OrbitTranslateGroup

/-! ## Section 4: Internal Equivalence-Relation Axioms -/

section OrbitKernelRel

variable (G : C) [GrpObj G] {X Y : C} [ModObj G X] [ModObj G Y] (x : 𝟙_ C ⟶ X)

/-- Orbit-kernel relation on `T`-points of `G` at `x`: `g₁⁻¹ * g₂ ∈ stabilizerPoints G x T`. -/
def InternalOrbitKernelRel (T : C) (g₁ g₂ : T ⟶ G) : Prop :=
  g₁⁻¹ * g₂ ∈ TauCeti.stabilizerPoints G x T

/-- Unapplied definitional unfolding of `InternalOrbitKernelRel`. -/
theorem internalOrbitKernelRel_def (T : C) (g₁ g₂ : T ⟶ G) :
    InternalOrbitKernelRel G x T g₁ g₂ = (g₁⁻¹ * g₂ ∈ TauCeti.stabilizerPoints G x T) := by
  unfold InternalOrbitKernelRel; rfl

/-- Characterization of `InternalOrbitKernelRel` by equality of `T`-point orbit actions. -/
@[simp, grind =]
theorem internalOrbitKernelRel_iff (T : C) (g₁ g₂ : T ⟶ G) :
    InternalOrbitKernelRel G x T g₁ g₂ ↔ g₁ • (toUnit T ≫ x) = g₂ • (toUnit T ≫ x) := by
  rw [internalOrbitKernelRel_def, TauCeti.inv_mul_mem_stabilizerPoints_iff,
    TauCeti.comp_orbitMap, TauCeti.comp_orbitMap]

/-- Equivalence of `InternalOrbitKernelRel` with `g₁⁻¹ * g₂ ∈ TauCeti.stabilizerPoints G x T`. -/
theorem internalOrbitKernelRel_iff_mem_stabilizerPoints (T : C) (g₁ g₂ : T ⟶ G) :
    InternalOrbitKernelRel G x T g₁ g₂ ↔ g₁⁻¹ * g₂ ∈ TauCeti.stabilizerPoints G x T := by
  unfold InternalOrbitKernelRel; rfl

/-- Equivalence of `InternalOrbitKernelRel` with equality after composing with `orbitMap G x`. -/
theorem internalOrbitKernelRel_iff_orbitMap (T : C) (g₁ g₂ : T ⟶ G) :
    InternalOrbitKernelRel G x T g₁ g₂ ↔
      g₁ ≫ TauCeti.orbitMap G x = g₂ ≫ TauCeti.orbitMap G x := by
  rw [internalOrbitKernelRel_iff_mem_stabilizerPoints, TauCeti.inv_mul_mem_stabilizerPoints_iff]

/-- Equivalence of `InternalOrbitKernelRel` with `QuotientGroup.leftRel`. -/
theorem internalOrbitKernelRel_iff_leftRel (T : C) (g₁ g₂ : T ⟶ G) :
    InternalOrbitKernelRel G x T g₁ g₂ ↔
      (QuotientGroup.leftRel (TauCeti.stabilizerPoints G x T)).r g₁ g₂ := by
  rw [internalOrbitKernelRel_iff_mem_stabilizerPoints, QuotientGroup.leftRel_apply]

/-- Reflexivity of `InternalOrbitKernelRel`. -/
theorem internalOrbitKernelRel_refl (T : C) (g : T ⟶ G) : InternalOrbitKernelRel G x T g g := by
  simp only [internalOrbitKernelRel_iff]

/-- Symmetry of `InternalOrbitKernelRel`. -/
theorem internalOrbitKernelRel_symm (T : C) {g₁ g₂ : T ⟶ G}
    (h : InternalOrbitKernelRel G x T g₁ g₂) : InternalOrbitKernelRel G x T g₂ g₁ := by
  rw [internalOrbitKernelRel_iff] at h ⊢; exact h.symm

/-- Transitivity of `InternalOrbitKernelRel`. -/
theorem internalOrbitKernelRel_trans (T : C) {g₁ g₂ g₃ : T ⟶ G}
    (h₁₂ : InternalOrbitKernelRel G x T g₁ g₂) (h₂₃ : InternalOrbitKernelRel G x T g₂ g₃) :
    InternalOrbitKernelRel G x T g₁ g₃ := by
  rw [internalOrbitKernelRel_iff] at h₁₂ h₂₃ ⊢; exact h₁₂.trans h₂₃

/-- The `Setoid` on `T ⟶ G` induced by `InternalOrbitKernelRel G x T`. -/
def internalOrbitKernelSetoid (T : C) : Setoid (T ⟶ G) where
  r := InternalOrbitKernelRel G x T
  iseqv := ⟨internalOrbitKernelRel_refl G x T, fun h ↦ internalOrbitKernelRel_symm G x T h,
    fun h₁₂ h₂₃ ↦ internalOrbitKernelRel_trans G x T h₁₂ h₂₃⟩

/-- Pointwise relation characterization of `internalOrbitKernelSetoid`. -/
@[simp]
theorem internalOrbitKernelSetoid_r (T : C) (g₁ g₂ : T ⟶ G) :
    (internalOrbitKernelSetoid G x T).r g₁ g₂ ↔ InternalOrbitKernelRel G x T g₁ g₂ := by
  unfold internalOrbitKernelSetoid; rfl

/-- `internalOrbitKernelSetoid` coincides with `QuotientGroup.leftRel (stabilizerPoints G x T)`. -/
theorem internalOrbitKernelSetoid_eq_leftRel (T : C) :
    internalOrbitKernelSetoid G x T = QuotientGroup.leftRel (TauCeti.stabilizerPoints G x T) := by
  ext g₁ g₂; rw [internalOrbitKernelSetoid_r, internalOrbitKernelRel_iff_leftRel]

/-- Being orbit-kernel related to `1` characterizes stabilizer membership. -/
theorem internalOrbitKernelRel_one_left_iff (T : C) (g : T ⟶ G) :
    InternalOrbitKernelRel G x T 1 g ↔ g ∈ TauCeti.stabilizerPoints G x T := by
  rw [internalOrbitKernelRel_iff_mem_stabilizerPoints, inv_one, _root_.one_mul]

/-- Context substitution stability for `InternalOrbitKernelRel`. -/
theorem internalOrbitKernelRel_comp {T T' : C} (f : T' ⟶ T) {g₁ g₂ : T ⟶ G}
    (h : InternalOrbitKernelRel G x T g₁ g₂) :
    InternalOrbitKernelRel G x T' (f ≫ g₁) (f ≫ g₂) := by
  rw [internalOrbitKernelRel_iff_orbitMap] at h ⊢; rw [Category.assoc, h, Category.assoc]

/-- Right multiplication by a stabilizing `T`-point preserves the orbit-kernel relation class. -/
theorem internalOrbitKernelRel_mul_right_of_mem (T : C) (g : T ⟶ G) {h : T ⟶ G}
    (hh : h ∈ TauCeti.stabilizerPoints G x T) : InternalOrbitKernelRel G x T g (g * h) := by
  rw [internalOrbitKernelRel_iff_mem_stabilizerPoints, inv_mul_cancel_left]; exact hh

/-- Right-stabilizer congruence for `InternalOrbitKernelRel`. -/
theorem internalOrbitKernelRel_mul_stabilizer (T : C) {g₁ g₂ h₁ h₂ : T ⟶ G}
    (hh₁ : h₁ ∈ TauCeti.stabilizerPoints G x T) (hh₂ : h₂ ∈ TauCeti.stabilizerPoints G x T)
    (hg : InternalOrbitKernelRel G x T g₁ g₂) :
    InternalOrbitKernelRel G x T (g₁ * h₁) (g₂ * h₂) :=
  internalOrbitKernelRel_trans G x T
    (internalOrbitKernelRel_symm G x T (internalOrbitKernelRel_mul_right_of_mem G x T g₁ hh₁))
    (internalOrbitKernelRel_trans G x T hg (internalOrbitKernelRel_mul_right_of_mem G x T g₂ hh₂))

/-- Bidirectional right-stabilizer congruence for `InternalOrbitKernelRel`. -/
theorem internalOrbitKernelRel_mul_right_iff (T : C) {g₁ g₂ h₁ h₂ : T ⟶ G}
    (hh₁ : h₁ ∈ TauCeti.stabilizerPoints G x T) (hh₂ : h₂ ∈ TauCeti.stabilizerPoints G x T) :
    InternalOrbitKernelRel G x T (g₁ * h₁) (g₂ * h₂) ↔ InternalOrbitKernelRel G x T g₁ g₂ := by
  refine ⟨fun h ↦ ?_, internalOrbitKernelRel_mul_stabilizer G x T hh₁ hh₂⟩
  simpa only [mul_inv_cancel_right] using
    internalOrbitKernelRel_mul_stabilizer G x T ((TauCeti.stabilizerPoints G x T).inv_mem hh₁)
      ((TauCeti.stabilizerPoints G x T).inv_mem hh₂) h

/-- Left-translation invariance of `InternalOrbitKernelRel`. -/
theorem internalOrbitKernelRel_mul_left_iff (T : C) (k g₁ g₂ : T ⟶ G) :
    InternalOrbitKernelRel G x T (k * g₁) (k * g₂) ↔ InternalOrbitKernelRel G x T g₁ g₂ := by
  rw [internalOrbitKernelRel_iff_mem_stabilizerPoints,
    internalOrbitKernelRel_iff_mem_stabilizerPoints]
  have hid : (k * g₁)⁻¹ * (k * g₂) = g₁⁻¹ * g₂ := by group
  rw [hid]

/-- Equivariant morphisms preserve `InternalOrbitKernelRel`. -/
theorem internalOrbitKernelRel_map (φ : X ⟶ Y) [IsModHom G φ] (T : C) {g₁ g₂ : T ⟶ G}
    (h : InternalOrbitKernelRel G x T g₁ g₂) : InternalOrbitKernelRel G (x ≫ φ) T g₁ g₂ := by
  rw [internalOrbitKernelRel_iff_orbitMap] at h ⊢
  rw [← TauCeti.orbitMap_comp, ← Category.assoc, h, Category.assoc]

/-- Monic equivariant morphisms preserve and reflect `InternalOrbitKernelRel`. -/
theorem internalOrbitKernelRel_map_iff_of_mono (φ : X ⟶ Y) [IsModHom G φ] [Mono φ]
    (T : C) (g₁ g₂ : T ⟶ G) :
    InternalOrbitKernelRel G (x ≫ φ) T g₁ g₂ ↔ InternalOrbitKernelRel G x T g₁ g₂ := by
  refine ⟨fun h ↦ ?_, internalOrbitKernelRel_map G x φ T⟩
  rw [internalOrbitKernelRel_iff_orbitMap] at h ⊢; apply (cancel_mono φ).mp
  simpa only [Category.assoc, TauCeti.orbitMap_comp] using h

/-- Bijection between `Quotient (internalOrbitKernelSetoid G x T)` and coset quotient. -/
def internalOrbitKernelQuotientEquiv (T : C) :
    Quotient (internalOrbitKernelSetoid G x T) ≃ (T ⟶ G) ⧸ TauCeti.stabilizerPoints G x T where
  toFun := Quotient.map' id fun _ _ h ↦
    (internalOrbitKernelRel_iff_leftRel G x T _ _).mp ((internalOrbitKernelSetoid_r G x T _ _).mp h)
  invFun := Quotient.map' id fun _ _ h ↦
    (internalOrbitKernelSetoid_r G x T _ _).mpr
      ((internalOrbitKernelRel_iff_leftRel G x T _ _).mpr h)
  left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  right_inv q := QuotientGroup.induction_on q fun _ ↦ rfl

/-- Forward evaluation of `internalOrbitKernelQuotientEquiv`. -/
@[simp, grind =]
theorem internalOrbitKernelQuotientEquiv_mk (T : C) (g : T ⟶ G) :
    internalOrbitKernelQuotientEquiv G x T (Quotient.mk (internalOrbitKernelSetoid G x T) g) =
      QuotientGroup.mk g := by
  unfold internalOrbitKernelQuotientEquiv; rfl

/-- Inverse evaluation of `internalOrbitKernelQuotientEquiv`. -/
@[simp, grind =]
theorem internalOrbitKernelQuotientEquiv_symm_mk (T : C) (g : T ⟶ G) :
    (internalOrbitKernelQuotientEquiv G x T).symm (QuotientGroup.mk g) =
      Quotient.mk (internalOrbitKernelSetoid G x T) g := by
  unfold internalOrbitKernelQuotientEquiv; rfl

/-- Descent of the orbit map on `T`-points to `(T ⟶ G) ⧸ TauCeti.stabilizerPoints G x T`. -/
def internalOrbitQuotientToPoints (T : C) : (T ⟶ G) ⧸ TauCeti.stabilizerPoints G x T → (T ⟶ X) :=
  fun q ↦ Quotient.liftOn' q (fun g ↦ g ≫ TauCeti.orbitMap G x) fun _ _ h ↦
    ((internalOrbitKernelRel_iff_orbitMap G x T _ _).mp
      ((internalOrbitKernelRel_iff_leftRel G x T _ _).mpr h))

/-- Evaluation of `internalOrbitQuotientToPoints` on a coset representative. -/
@[simp, grind =]
theorem internalOrbitQuotientToPoints_mk (T : C) (g : T ⟶ G) :
    internalOrbitQuotientToPoints G x T (QuotientGroup.mk g) = g ≫ TauCeti.orbitMap G x := by
  unfold internalOrbitQuotientToPoints; rfl

/-- The descended orbit map on left stabilizer cosets is injective on `T`-points. -/
theorem internalOrbitQuotientToPoints_injective (T : C) :
    Function.Injective (internalOrbitQuotientToPoints G x T) := by
  intro q₁ q₂ hq
  refine QuotientGroup.induction_on q₁ (fun g₁ ↦ QuotientGroup.induction_on q₂ (fun g₂ ↦ ?_)) hq
  intro heq; rw [internalOrbitQuotientToPoints_mk, internalOrbitQuotientToPoints_mk] at heq
  exact QuotientGroup.eq.mpr ((TauCeti.inv_mul_mem_stabilizerPoints_iff G x g₁ g₂).mpr heq)

end OrbitKernelRel

section KernelPairRelation

variable (G : C) [GrpObj G] {X : C} [ModObj G X] (x : 𝟙_ C ⟶ X)

section RightMul

variable [HasPullback (TauCeti.orbitMap G x) x]

/-- Joint factorization of `InternalOrbitKernelRel` through `(fst, stabilizer.rightMul)`. -/
theorem internalOrbitKernelRel_iff_exists_rightMul {T : C} (g₁ g₂ : T ⟶ G) :
    InternalOrbitKernelRel G x T g₁ g₂ ↔
      ∃ m : T ⟶ G ⊗ TauCeti.stabilizer G x,
        m ≫ fst G (TauCeti.stabilizer G x) = g₁ ∧ m ≫ TauCeti.stabilizer.rightMul G x = g₂ := by
  constructor
  · intro h
    have hmem := (internalOrbitKernelRel_iff_mem_stabilizerPoints G x T g₁ g₂).mp h
    refine ⟨lift g₁ (TauCeti.stabilizer.lift G x (g₁⁻¹ * g₂) hmem), by simp, ?_⟩
    rw [TauCeti.stabilizer.comp_rightMul, lift_fst, lift_snd_assoc,
      TauCeti.stabilizer.lift_incl, mul_inv_cancel_left]
  · rintro ⟨m, rfl, rfl⟩
    rw [internalOrbitKernelRel_iff_orbitMap, Category.assoc, Category.assoc,
      TauCeti.stabilizer.rightMul_orbitMap]

/-- Equivalence between `T`-points of `G ⊗ stabilizer G x` and orbit-kernel-related pairs. -/
def internalOrbitKernelRightMulEquiv (T : C) :
    (T ⟶ G ⊗ TauCeti.stabilizer G x) ≃
      {p : (T ⟶ G) × (T ⟶ G) // InternalOrbitKernelRel G x T p.1 p.2} where
  toFun m := ⟨(m ≫ fst G (TauCeti.stabilizer G x), m ≫ TauCeti.stabilizer.rightMul G x),
    (internalOrbitKernelRel_iff_exists_rightMul G x _ _).mpr ⟨m, rfl, rfl⟩⟩
  invFun p := lift p.1.1 (TauCeti.stabilizer.lift G x (p.1.1⁻¹ * p.1.2)
    ((internalOrbitKernelRel_iff_mem_stabilizerPoints G x T _ _).mp p.2))
  left_inv m := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst]
    · apply (cancel_mono (TauCeti.stabilizer.incl G x)).mp; dsimp only
      rw [lift_snd, TauCeti.stabilizer.lift_incl, TauCeti.stabilizer.comp_rightMul,
        inv_mul_cancel_left, Category.assoc]
  right_inv p := by
    ext1; apply Prod.ext
    · simp only [lift_fst]
    · dsimp only; rw [TauCeti.stabilizer.comp_rightMul, lift_fst, lift_snd_assoc,
        TauCeti.stabilizer.lift_incl, mul_inv_cancel_left]

/-- Forward evaluation of `internalOrbitKernelRightMulEquiv`. -/
@[simp, grind =]
theorem internalOrbitKernelRightMulEquiv_apply_coe (T : C)
    (m : T ⟶ G ⊗ TauCeti.stabilizer G x) :
    (internalOrbitKernelRightMulEquiv G x T m : (T ⟶ G) × (T ⟶ G)) =
      (m ≫ fst G (TauCeti.stabilizer G x), m ≫ TauCeti.stabilizer.rightMul G x) := by
  unfold internalOrbitKernelRightMulEquiv; rfl

/-- Inverse evaluation of `internalOrbitKernelRightMulEquiv`. -/
@[simp, grind =]
theorem internalOrbitKernelRightMulEquiv_symm_apply (T : C)
    (p : {p : (T ⟶ G) × (T ⟶ G) // InternalOrbitKernelRel G x T p.1 p.2}) :
    (internalOrbitKernelRightMulEquiv G x T).symm p =
      lift p.1.1 (TauCeti.stabilizer.lift G x (p.1.1⁻¹ * p.1.2)
        ((internalOrbitKernelRel_iff_mem_stabilizerPoints G x T _ _).mp p.2)) := by
  unfold internalOrbitKernelRightMulEquiv; rfl

/-- Categorical reflexivity morphism `G ⟶ G ⊗ TauCeti.stabilizer G x`. -/
def orbitKernelRefl : G ⟶ G ⊗ TauCeti.stabilizer G x :=
  lift (𝟙 G) (toUnit G ≫ η[TauCeti.stabilizer G x])

/-- First projection of `orbitKernelRefl`. -/
@[reassoc (attr := simp)]
theorem orbitKernelRefl_fst : orbitKernelRefl G x ≫ fst G (TauCeti.stabilizer G x) = 𝟙 G := by
  unfold orbitKernelRefl; simp only [lift_fst]

/-- Second projection of `orbitKernelRefl` along `rightMul`. -/
@[reassoc]
theorem orbitKernelRefl_rightMul :
    orbitKernelRefl G x ≫ TauCeti.stabilizer.rightMul G x = 𝟙 G := by
  unfold orbitKernelRefl
  rw [TauCeti.stabilizer.comp_rightMul, lift_fst, lift_snd_assoc, Category.assoc,
    IsMonHom.one_hom, ← Hom.one_def, _root_.mul_one]

/-- Categorical symmetry involution `G ⊗ stabilizer G x ⟶ G ⊗ stabilizer G x`. -/
def orbitKernelSymm : G ⊗ TauCeti.stabilizer G x ⟶ G ⊗ TauCeti.stabilizer G x :=
  lift (TauCeti.stabilizer.rightMul G x) (snd G (TauCeti.stabilizer G x))⁻¹

/-- Composing `orbitKernelSymm` with `fst` recovers `rightMul`. -/
@[reassoc (attr := simp)]
theorem orbitKernelSymm_fst :
    orbitKernelSymm G x ≫ fst G (TauCeti.stabilizer G x) = TauCeti.stabilizer.rightMul G x := by
  unfold orbitKernelSymm; simp only [lift_fst]

/-- Composing `orbitKernelSymm` with `rightMul` recovers `fst`. -/
@[reassoc]
theorem orbitKernelSymm_rightMul :
    orbitKernelSymm G x ≫ TauCeti.stabilizer.rightMul G x = fst G (TauCeti.stabilizer G x) := by
  unfold orbitKernelSymm
  rw [TauCeti.stabilizer.comp_rightMul, lift_fst, lift_snd_assoc, GrpObj.inv_comp,
    TauCeti.stabilizer.rightMul_def, mul_inv_cancel_right]

/-- `orbitKernelSymm` is an involution. -/
@[simp]
theorem orbitKernelSymm_idem :
    orbitKernelSymm G x ≫ orbitKernelSymm G x = 𝟙 (G ⊗ TauCeti.stabilizer G x) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, orbitKernelSymm_fst, orbitKernelSymm_rightMul, Category.id_comp]
  · rw [Category.assoc]; conv_lhs => rhs; unfold orbitKernelSymm
    rw [lift_snd, GrpObj.comp_inv]; conv_lhs => arg 1; unfold orbitKernelSymm
    rw [lift_snd, inv_inv, Category.id_comp]

/-- Categorical transitivity morphism from any composable pair `(p₁, p₂)`. -/
def orbitKernelTransOfSquare {P : C} (p₁ p₂ : P ⟶ G ⊗ TauCeti.stabilizer G x) :
    P ⟶ G ⊗ TauCeti.stabilizer G x :=
  lift (p₁ ≫ fst G (TauCeti.stabilizer G x))
    ((p₁ ≫ snd G (TauCeti.stabilizer G x)) * (p₂ ≫ snd G (TauCeti.stabilizer G x)))

/-- First projection of `orbitKernelTransOfSquare`. -/
@[reassoc (attr := simp)]
theorem orbitKernelTransOfSquare_fst {P : C} (p₁ p₂ : P ⟶ G ⊗ TauCeti.stabilizer G x) :
    orbitKernelTransOfSquare G x p₁ p₂ ≫ fst G (TauCeti.stabilizer G x) =
      p₁ ≫ fst G (TauCeti.stabilizer G x) := by
  unfold orbitKernelTransOfSquare; simp only [lift_fst]

/-- Right projection of `orbitKernelTransOfSquare` along `rightMul`. -/
@[reassoc]
theorem orbitKernelTransOfSquare_rightMul {P : C} {p₁ p₂ : P ⟶ G ⊗ TauCeti.stabilizer G x}
    (hcomp : p₁ ≫ TauCeti.stabilizer.rightMul G x = p₂ ≫ fst G (TauCeti.stabilizer G x)) :
    orbitKernelTransOfSquare G x p₁ p₂ ≫ TauCeti.stabilizer.rightMul G x =
      p₂ ≫ TauCeti.stabilizer.rightMul G x := by
  unfold orbitKernelTransOfSquare
  rw [TauCeti.stabilizer.comp_rightMul, lift_fst, lift_snd_assoc, MonObj.mul_comp,
    ← _root_.mul_assoc, Category.assoc, ← TauCeti.stabilizer.comp_rightMul, hcomp,
    Category.assoc, ← TauCeti.stabilizer.comp_rightMul]

/-- Categorical transitivity morphism on `pullback (rightMul G x) (fst G (stabilizer G x))`. -/
def orbitKernelTrans
    [HasPullback (TauCeti.stabilizer.rightMul G x) (fst G (TauCeti.stabilizer G x))] :
    pullback (TauCeti.stabilizer.rightMul G x) (fst G (TauCeti.stabilizer G x)) ⟶
      G ⊗ TauCeti.stabilizer G x :=
  orbitKernelTransOfSquare G x (pullback.fst _ _) (pullback.snd _ _)

/-- First projection of `orbitKernelTrans`. -/
@[reassoc (attr := simp)]
theorem orbitKernelTrans_fst
    [HasPullback (TauCeti.stabilizer.rightMul G x) (fst G (TauCeti.stabilizer G x))] :
    orbitKernelTrans G x ≫ fst G (TauCeti.stabilizer G x) =
      pullback.fst (TauCeti.stabilizer.rightMul G x) (fst G (TauCeti.stabilizer G x)) ≫
        fst G (TauCeti.stabilizer G x) := by
  unfold orbitKernelTrans; exact orbitKernelTransOfSquare_fst G x _ _

/-- Second projection of `orbitKernelTrans` along `rightMul`. -/
@[reassoc]
theorem orbitKernelTrans_rightMul
    [HasPullback (TauCeti.stabilizer.rightMul G x) (fst G (TauCeti.stabilizer G x))] :
    orbitKernelTrans G x ≫ TauCeti.stabilizer.rightMul G x =
      pullback.snd (TauCeti.stabilizer.rightMul G x) (fst G (TauCeti.stabilizer G x)) ≫
        TauCeti.stabilizer.rightMul G x := by
  unfold orbitKernelTrans; exact orbitKernelTransOfSquare_rightMul G x pullback.condition

end RightMul

section PullbackPair

variable [HasPullback (TauCeti.orbitMap G x) (TauCeti.orbitMap G x)]

/-- Joint factorization of `InternalOrbitKernelRel` through `pullback (orbitMap G x)`. -/
theorem internalOrbitKernelRel_iff_exists_pullback {T : C} (g₁ g₂ : T ⟶ G) :
    InternalOrbitKernelRel G x T g₁ g₂ ↔
      ∃ p : T ⟶ pullback (TauCeti.orbitMap G x) (TauCeti.orbitMap G x),
        p ≫ pullback.fst _ _ = g₁ ∧ p ≫ pullback.snd _ _ = g₂ := by
  have hk := IsKernelPair.of_hasPullback (TauCeti.orbitMap G x)
  constructor
  · intro h; have hmap := (internalOrbitKernelRel_iff_orbitMap G x T g₁ g₂).mp h
    exact ⟨hk.lift g₁ g₂ hmap, hk.lift_fst g₁ g₂ hmap, hk.lift_snd g₁ g₂ hmap⟩
  · rintro ⟨p, rfl, rfl⟩
    rw [internalOrbitKernelRel_iff_orbitMap, Category.assoc, Category.assoc, pullback.condition]

/-- Equivalence between `T`-points of the kernel pair and orbit-kernel-related pairs `(g₁, g₂)`. -/
def internalOrbitKernelPairEquiv (T : C) :
    (T ⟶ pullback (TauCeti.orbitMap G x) (TauCeti.orbitMap G x)) ≃
      {p : (T ⟶ G) × (T ⟶ G) // InternalOrbitKernelRel G x T p.1 p.2} where
  toFun p := ⟨(p ≫ pullback.fst _ _, p ≫ pullback.snd _ _),
    (internalOrbitKernelRel_iff_exists_pullback G x _ _).mpr ⟨p, rfl, rfl⟩⟩
  invFun p := pullback.lift p.1.1 p.1.2
    ((internalOrbitKernelRel_iff_orbitMap G x T p.1.1 p.1.2).mp p.2)
  left_inv p := by apply pullback.hom_ext <;> simp only [pullback.lift_fst, pullback.lift_snd]
  right_inv p := by ext1; apply Prod.ext <;> simp only [pullback.lift_fst, pullback.lift_snd]

/-- Forward evaluation of `internalOrbitKernelPairEquiv`. -/
@[simp, grind =]
theorem internalOrbitKernelPairEquiv_apply_coe (T : C)
    (p : T ⟶ pullback (TauCeti.orbitMap G x) (TauCeti.orbitMap G x)) :
    (internalOrbitKernelPairEquiv G x T p : (T ⟶ G) × (T ⟶ G)) =
      (p ≫ pullback.fst _ _, p ≫ pullback.snd _ _) := by
  unfold internalOrbitKernelPairEquiv; rfl

/-- Categorical reflexivity morphism into `pullback (orbitMap G x) (orbitMap G x)`. -/
def kernelPairRefl : G ⟶ pullback (TauCeti.orbitMap G x) (TauCeti.orbitMap G x) :=
  pullback.lift (𝟙 G) (𝟙 G) rfl

/-- Categorical symmetry involution on `pullback (orbitMap G x) (orbitMap G x)`. -/
def kernelPairSymm :
    pullback (TauCeti.orbitMap G x) (TauCeti.orbitMap G x) ⟶
      pullback (TauCeti.orbitMap G x) (TauCeti.orbitMap G x) :=
  pullback.lift (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm

/-- Categorical transitivity morphism on composable pairs of the kernel pair. -/
def kernelPairTrans
    [HasPullback (pullback.snd (TauCeti.orbitMap G x) (TauCeti.orbitMap G x))
      (pullback.fst (TauCeti.orbitMap G x) (TauCeti.orbitMap G x))] :
    pullback (pullback.snd (TauCeti.orbitMap G x) (TauCeti.orbitMap G x))
        (pullback.fst (TauCeti.orbitMap G x) (TauCeti.orbitMap G x)) ⟶
      pullback (TauCeti.orbitMap G x) (TauCeti.orbitMap G x) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition, pullback.condition_assoc,
      Category.assoc, pullback.condition])

/-- `kernelPairRefl` is an isomorphism iff `TauCeti.orbitMap G x` is a monomorphism. -/
theorem isIso_kernelPairRefl_iff_mono_orbitMap :
    IsIso (kernelPairRefl G x) ↔ Mono (TauCeti.orbitMap G x) := by
  change IsIso (pullback.diagonal (TauCeti.orbitMap G x)) ↔ Mono (TauCeti.orbitMap G x)
  exact pullback.isIso_diagonal_iff (TauCeti.orbitMap G x)

variable [HasPullback (TauCeti.orbitMap G x) x]

/-- Compatibility of `TauCeti.stabilizer.kernelPairIso` with `internalOrbitKernelPairEquiv`. -/
theorem internalOrbitKernelPairEquiv_kernelPairIso_hom (T : C)
    (m : T ⟶ G ⊗ TauCeti.stabilizer G x) :
    internalOrbitKernelPairEquiv G x T (m ≫ (TauCeti.stabilizer.kernelPairIso G x).hom) =
      internalOrbitKernelRightMulEquiv G x T m := by
  ext1; simp only [internalOrbitKernelPairEquiv_apply_coe,
    internalOrbitKernelRightMulEquiv_apply_coe, Category.assoc,
    TauCeti.stabilizer.kernelPairIso_hom_fst, TauCeti.stabilizer.kernelPairIso_hom_snd]

/-- Reflexivity compatibility with `TauCeti.stabilizer.kernelPairIso`. -/
@[reassoc]
theorem orbitKernelRefl_comp_kernelPairIso :
    orbitKernelRefl G x ≫ (TauCeti.stabilizer.kernelPairIso G x).hom = kernelPairRefl G x := by
  unfold kernelPairRefl; apply pullback.hom_ext <;> simp only [Category.assoc,
    TauCeti.stabilizer.kernelPairIso_hom_fst, TauCeti.stabilizer.kernelPairIso_hom_snd,
    orbitKernelRefl_fst, orbitKernelRefl_rightMul, pullback.lift_fst, pullback.lift_snd]

/-- Symmetry compatibility with `TauCeti.stabilizer.kernelPairIso`. -/
@[reassoc]
theorem orbitKernelSymm_comp_kernelPairIso :
    orbitKernelSymm G x ≫ (TauCeti.stabilizer.kernelPairIso G x).hom =
      (TauCeti.stabilizer.kernelPairIso G x).hom ≫ kernelPairSymm G x := by
  unfold kernelPairSymm; apply pullback.hom_ext <;> simp only [Category.assoc,
    TauCeti.stabilizer.kernelPairIso_hom_fst, TauCeti.stabilizer.kernelPairIso_hom_snd,
    orbitKernelSymm_fst, orbitKernelSymm_rightMul, pullback.lift_fst, pullback.lift_snd]

/-- Transitivity compatibility with `TauCeti.stabilizer.kernelPairIso`. -/
@[reassoc]
theorem orbitKernelTrans_comp_kernelPairIso
    [HasPullback (TauCeti.stabilizer.rightMul G x) (fst G (TauCeti.stabilizer G x))]
    [HasPullback (pullback.snd (TauCeti.orbitMap G x) (TauCeti.orbitMap G x))
      (pullback.fst (TauCeti.orbitMap G x) (TauCeti.orbitMap G x))] :
    orbitKernelTrans G x ≫ (TauCeti.stabilizer.kernelPairIso G x).hom =
      pullback.map (TauCeti.stabilizer.rightMul G x) (fst G (TauCeti.stabilizer G x))
        (pullback.snd (TauCeti.orbitMap G x) (TauCeti.orbitMap G x))
        (pullback.fst (TauCeti.orbitMap G x) (TauCeti.orbitMap G x))
        (TauCeti.stabilizer.kernelPairIso G x).hom
        (TauCeti.stabilizer.kernelPairIso G x).hom (𝟙 G)
        ((Category.comp_id _).trans (TauCeti.stabilizer.kernelPairIso_hom_snd G x).symm)
        ((Category.comp_id _).trans (TauCeti.stabilizer.kernelPairIso_hom_fst G x).symm) ≫
      kernelPairTrans G x := by
  unfold kernelPairTrans; apply pullback.hom_ext
  · simp only [Category.assoc, TauCeti.stabilizer.kernelPairIso_hom_fst, orbitKernelTrans_fst,
      pullback.lift_fst, pullback.map]
    rw [← Category.assoc, pullback.lift_fst, Category.assoc,
      TauCeti.stabilizer.kernelPairIso_hom_fst]
  · simp only [Category.assoc, TauCeti.stabilizer.kernelPairIso_hom_snd, orbitKernelTrans_rightMul,
      pullback.lift_snd, pullback.map]
    rw [← Category.assoc, pullback.lift_snd, Category.assoc,
      TauCeti.stabilizer.kernelPairIso_hom_snd]

end PullbackPair

end KernelPairRelation

/-! ### Internal Action Orbit Relation on `T`-Points of `X` -/

section ActionOrbitRel

variable (G : C) [GrpObj G] (X : C) [ModObj G X]

/-- Two `T`-points `u, v : T ⟶ X` lie in the same internal `G`-orbit if `∃ g, g • u = v`. -/
def InternalActionOrbitRel (T : C) (u v : T ⟶ X) : Prop := ∃ g : T ⟶ G, g • u = v

/-- Unapplied definitional unfolding of `InternalActionOrbitRel`. -/
theorem internalActionOrbitRel_def (T : C) (u v : T ⟶ X) :
    InternalActionOrbitRel G X T u v = (∃ g : T ⟶ G, g • u = v) := by
  unfold InternalActionOrbitRel; rfl

/-- Characterization of `InternalActionOrbitRel`. -/
@[simp, grind =]
theorem internalActionOrbitRel_iff (T : C) (u v : T ⟶ X) :
    InternalActionOrbitRel G X T u v ↔ ∃ g : T ⟶ G, g • u = v := by
  unfold InternalActionOrbitRel; rfl

/-- Bridge between `InternalActionOrbitRel` and `MulAction.orbit` on `T ⟶ X`. -/
theorem internalActionOrbitRel_iff_mem_orbit (T : C) (u v : T ⟶ X) :
    InternalActionOrbitRel G X T u v ↔ v ∈ MulAction.orbit (T ⟶ G) u := by
  rw [internalActionOrbitRel_iff, MulAction.mem_orbit_iff]

/-- Reflexivity of `InternalActionOrbitRel`. -/
theorem internalActionOrbitRel_refl (T : C) (u : T ⟶ X) : InternalActionOrbitRel G X T u u :=
  ⟨1, _root_.one_smul _ u⟩

/-- Symmetry of `InternalActionOrbitRel`. -/
theorem internalActionOrbitRel_symm (T : C) {u v : T ⟶ X}
    (h : InternalActionOrbitRel G X T u v) : InternalActionOrbitRel G X T v u := by
  obtain ⟨g, rfl⟩ := (internalActionOrbitRel_iff G X T u v).mp h; exact ⟨g⁻¹, inv_smul_smul g u⟩

/-- Transitivity of `InternalActionOrbitRel`. -/
theorem internalActionOrbitRel_trans (T : C) {u v w : T ⟶ X}
    (huv : InternalActionOrbitRel G X T u v) (hvw : InternalActionOrbitRel G X T v w) :
    InternalActionOrbitRel G X T u w := by
  obtain ⟨g₁, h₁⟩ := (internalActionOrbitRel_iff G X T u v).mp huv
  obtain ⟨g₂, h₂⟩ := (internalActionOrbitRel_iff G X T v w).mp hvw
  exact ⟨g₂ * g₁, by rw [SemigroupAction.mul_smul, h₁, h₂]⟩

/-- The `Setoid` on `T ⟶ X` induced by `InternalActionOrbitRel G X T`. -/
def internalActionOrbitSetoid (T : C) : Setoid (T ⟶ X) where
  r := InternalActionOrbitRel G X T
  iseqv := ⟨internalActionOrbitRel_refl G X T, fun h ↦ internalActionOrbitRel_symm G X T h,
    fun huv hvw ↦ internalActionOrbitRel_trans G X T huv hvw⟩

/-- Pointwise relation characterization of `internalActionOrbitSetoid`. -/
@[simp]
theorem internalActionOrbitSetoid_r (T : C) (u v : T ⟶ X) :
    (internalActionOrbitSetoid G X T).r u v ↔ InternalActionOrbitRel G X T u v := by
  unfold internalActionOrbitSetoid; rfl

/-- `internalActionOrbitSetoid` coincides with `MulAction.orbitRel (T ⟶ G) (T ⟶ X)`. -/
theorem internalActionOrbitSetoid_eq_orbitRel (T : C) :
    internalActionOrbitSetoid G X T = MulAction.orbitRel (T ⟶ G) (T ⟶ X) := by
  ext u v; rw [internalActionOrbitSetoid_r, internalActionOrbitRel_iff_mem_orbit,
    MulAction.orbitRel_apply, MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
    fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩

/-- Context substitution stability for `InternalActionOrbitRel`. -/
theorem internalActionOrbitRel_comp {T T' : C} (f : T' ⟶ T) {u v : T ⟶ X}
    (h : InternalActionOrbitRel G X T u v) :
    InternalActionOrbitRel G X T' (f ≫ u) (f ≫ v) := by
  obtain ⟨g, rfl⟩ := (internalActionOrbitRel_iff G X T u v).mp h
  exact ⟨f ≫ g, (ModObj.comp_smul f g u).symm⟩

/-- Equivariant morphisms preserve `InternalActionOrbitRel`. -/
theorem internalActionOrbitRel_map {Y : C} [ModObj G Y] (φ : X ⟶ Y) [IsModHom G φ] (T : C)
    {u v : T ⟶ X} (h : InternalActionOrbitRel G X T u v) :
    InternalActionOrbitRel G Y T (u ≫ φ) (v ≫ φ) := by
  obtain ⟨g, rfl⟩ := (internalActionOrbitRel_iff G X T u v).mp h
  exact ⟨g, (IsModHom.map_smul φ g u).symm⟩

/-- Induced map on internal orbit quotients along an equivariant morphism `φ : X ⟶ Y`. -/
def internalActionOrbitQuotientMap {Y : C} [ModObj G Y] (φ : X ⟶ Y) [IsModHom G φ] (T : C) :
    Quotient (internalActionOrbitSetoid G X T) → Quotient (internalActionOrbitSetoid G Y T) :=
  Quotient.map' (· ≫ φ) fun _ _ h ↦ (internalActionOrbitSetoid_r G Y T _ _).mpr
    (internalActionOrbitRel_map G X φ T ((internalActionOrbitSetoid_r G X T _ _).mp h))

/-- Evaluation of `internalActionOrbitQuotientMap` on quotient classes. -/
@[simp, grind =]
theorem internalActionOrbitQuotientMap_mk {Y : C} [ModObj G Y] (φ : X ⟶ Y) [IsModHom G φ]
    (T : C) (u : T ⟶ X) :
    internalActionOrbitQuotientMap G X φ T (Quotient.mk (internalActionOrbitSetoid G X T) u) =
      Quotient.mk (internalActionOrbitSetoid G Y T) (u ≫ φ) := by
  unfold internalActionOrbitQuotientMap; rfl

end ActionOrbitRel

/-! ## Section 5: Orbit-Conjugation Transport and Subobject Equivalence -/

section ConjugationTransport

variable (G : C) [GrpObj G]

/-- Conjugation `stabilizerPoints G x T ≃* stabilizerPoints G (h • x) T` via `toUnit T ≫ h`. -/
def stabilizerPointsSubobjectConjEquiv {X : C} [ModObj G X]
    (x : 𝟙_ C ⟶ X) (h : 𝟙_ C ⟶ G) (T : C) :
    TauCeti.stabilizerPoints G x T ≃* TauCeti.stabilizerPoints G (h • x) T where
  toFun g := ⟨(toUnit T ≫ h) * g.1 * (toUnit T ≫ h)⁻¹,
    TauCeti.conj_mem_stabilizerPoints_smul G x h g.2⟩
  invFun g := ⟨(toUnit T ≫ h)⁻¹ * g.1 * (toUnit T ≫ h),
    TauCeti.inv_conj_mem_stabilizerPoints_of_mem_smul G x h g.2⟩
  left_inv g := Subtype.ext (by group)
  right_inv g := Subtype.ext (by group)
  map_mul' g₁ g₂ := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

/-- Conjugation isomorphism `stabilizerPoints G x T ≃* stabilizerPoints G (h • x) T`. -/
theorem stabilizerPoints_subobject_conj_equiv {X : C} [ModObj G X]
    (x : 𝟙_ C ⟶ X) (h : 𝟙_ C ⟶ G) (T : C) :
    ∃ e : TauCeti.stabilizerPoints G x T ≃* TauCeti.stabilizerPoints G (h • x) T,
      (∀ g, (e g : T ⟶ G) = (toUnit T ≫ h) * (g : T ⟶ G) * (toUnit T ≫ h)⁻¹) ∧
      (∀ g, ((e.symm g : T ⟶ G)) = (toUnit T ≫ h)⁻¹ * (g : T ⟶ G) * (toUnit T ≫ h)) :=
  ⟨stabilizerPointsSubobjectConjEquiv G x h T, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward conjugation evaluation for `stabilizerPointsSubobjectConjEquiv`. -/
@[simp, grind =]
theorem stabilizerPointsSubobjectConjEquiv_apply_coe {X : C} [ModObj G X]
    (x : 𝟙_ C ⟶ X) (h : 𝟙_ C ⟶ G) (T : C) (g : TauCeti.stabilizerPoints G x T) :
    (stabilizerPointsSubobjectConjEquiv G x h T g : T ⟶ G) =
      (toUnit T ≫ h) * (g : T ⟶ G) * (toUnit T ≫ h)⁻¹ := by
  unfold stabilizerPointsSubobjectConjEquiv; rfl

/-- Inverse conjugation evaluation for `stabilizerPointsSubobjectConjEquiv`. -/
@[simp, grind =]
theorem stabilizerPointsSubobjectConjEquiv_symm_apply_coe {X : C} [ModObj G X]
    (x : 𝟙_ C ⟶ X) (h : 𝟙_ C ⟶ G) (T : C) (g : TauCeti.stabilizerPoints G (h • x) T) :
    ((stabilizerPointsSubobjectConjEquiv G x h T).symm g : T ⟶ G) =
      (toUnit T ≫ h)⁻¹ * (g : T ⟶ G) * (toUnit T ≫ h) := by
  unfold stabilizerPointsSubobjectConjEquiv; rfl

/-- Conjugation by `h = 1` acts as the identity on underlying `T`-points. -/
theorem stabilizerPointsSubobjectConjEquiv_one_coe {X : C} [ModObj G X]
    (x : 𝟙_ C ⟶ X) (T : C) (g : TauCeti.stabilizerPoints G x T) :
    (stabilizerPointsSubobjectConjEquiv G x (1 : 𝟙_ C ⟶ G) T g : T ⟶ G) = (g : T ⟶ G) := by
  rw [stabilizerPointsSubobjectConjEquiv_apply_coe, MonObj.comp_one, _root_.one_mul, inv_one,
    _root_.mul_one]

/-- Conjugation by `h = 1` reduces to `MulEquiv.refl` after `MulEquiv.subgroupCongr`. -/
theorem stabilizerPointsSubobjectConjEquiv_one {X : C} [ModObj G X] (x : 𝟙_ C ⟶ X) (T : C) :
    (stabilizerPointsSubobjectConjEquiv G x (1 : 𝟙_ C ⟶ G) T).trans
        (MulEquiv.subgroupCongr (by rw [_root_.one_smul])) =
      MulEquiv.refl (TauCeti.stabilizerPoints G x T) := by
  ext g; simp only [MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply, MulEquiv.refl_apply,
    stabilizerPointsSubobjectConjEquiv_one_coe]

/-- Conjugation by `h₁ * h₂` agrees pointwise with composing conjugations by `h₂` then `h₁`. -/
theorem stabilizerPointsSubobjectConjEquiv_mul_coe {X : C} [ModObj G X]
    (x : 𝟙_ C ⟶ X) (h₁ h₂ : 𝟙_ C ⟶ G) (T : C) (g : TauCeti.stabilizerPoints G x T) :
    (stabilizerPointsSubobjectConjEquiv G x (h₁ * h₂) T g : T ⟶ G) =
      (stabilizerPointsSubobjectConjEquiv G (h₂ • x) h₁ T
        (stabilizerPointsSubobjectConjEquiv G x h₂ T g) : T ⟶ G) := by
  simp only [stabilizerPointsSubobjectConjEquiv_apply_coe, MonObj.comp_mul]; group

/-- Cocycle / transitivity law for `stabilizerPointsSubobjectConjEquiv`. -/
theorem stabilizerPointsSubobjectConjEquiv_mul {X : C} [ModObj G X]
    (x : 𝟙_ C ⟶ X) (h₁ h₂ : 𝟙_ C ⟶ G) (T : C) :
    ((stabilizerPointsSubobjectConjEquiv G x h₂ T).trans
        (stabilizerPointsSubobjectConjEquiv G (h₂ • x) h₁ T)).trans
        (MulEquiv.subgroupCongr (by rw [SemigroupAction.mul_smul])) =
      stabilizerPointsSubobjectConjEquiv G x (h₁ * h₂) T := by
  ext g; simp only [MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    stabilizerPointsSubobjectConjEquiv_mul_coe]

/-- Context-substitution naturality of `stabilizerPointsSubobjectConjEquiv`. -/
theorem stabilizerPointsSubobjectConjEquiv_naturality_coe {X : C} [ModObj G X]
    (x : 𝟙_ C ⟶ X) (h : 𝟙_ C ⟶ G) {T T' : C} (f : T' ⟶ T)
    (g : TauCeti.stabilizerPoints G x T) :
    f ≫ (stabilizerPointsSubobjectConjEquiv G x h T g : T ⟶ G) =
      (stabilizerPointsSubobjectConjEquiv G x h T'
        ⟨f ≫ g.1, TauCeti.comp_mem_stabilizerPoints G x f g.2⟩ : T' ⟶ G) := by
  simp only [stabilizerPointsSubobjectConjEquiv_apply_coe, MonObj.comp_mul, GrpObj.comp_inv,
    ← Category.assoc, toUnit_unique (f ≫ toUnit T) (toUnit T')]

/-- Compatibility of `stabilizerPointsSubobjectConjEquiv` with `(smulIso G x h).inv`. -/
theorem stabilizerPointsSubobjectConjEquiv_homMulEquiv {X : C} [ModObj G X]
    (x : 𝟙_ C ⟶ X) [HasPullback (TauCeti.orbitMap G x) x] (h : 𝟙_ C ⟶ G)
    [HasPullback (TauCeti.orbitMap G (h • x)) (h • x)] (T : C) (s : T ⟶ TauCeti.stabilizer G x) :
    TauCeti.stabilizer.homMulEquiv G (h • x) T (s ≫ (TauCeti.stabilizer.smulIso G x h).inv) =
      stabilizerPointsSubobjectConjEquiv G x h T (TauCeti.stabilizer.homMulEquiv G x T s) := by
  ext1; rw [TauCeti.stabilizer.homMulEquiv_apply_coe,
    stabilizerPointsSubobjectConjEquiv_apply_coe, TauCeti.stabilizer.homMulEquiv_apply_coe,
    Category.assoc, TauCeti.stabilizer.comp_smulIso_inv_incl]

/-- Compatibility of `(stabilizerPointsSubobjectConjEquiv G x h T).symm` with `smulIso.hom`. -/
theorem stabilizerPointsSubobjectConjEquiv_symm_homMulEquiv {X : C} [ModObj G X]
    (x : 𝟙_ C ⟶ X) [HasPullback (TauCeti.orbitMap G x) x] (h : 𝟙_ C ⟶ G)
    [HasPullback (TauCeti.orbitMap G (h • x)) (h • x)] (T : C)
    (s : T ⟶ TauCeti.stabilizer G (h • x)) :
    TauCeti.stabilizer.homMulEquiv G x T (s ≫ (TauCeti.stabilizer.smulIso G x h).hom) =
      (stabilizerPointsSubobjectConjEquiv G x h T).symm
        (TauCeti.stabilizer.homMulEquiv G (h • x) T s) := by
  ext1; rw [TauCeti.stabilizer.homMulEquiv_apply_coe,
    stabilizerPointsSubobjectConjEquiv_symm_apply_coe, TauCeti.stabilizer.homMulEquiv_apply_coe,
    Category.assoc, TauCeti.stabilizer.comp_smulIso_hom_incl]

/-- Natural isomorphism between `pointsPresheaf G x` and `pointsPresheaf G (h • x)`. -/
def pointsPresheafConjIso {X : C} [ModObj G X]
    (x : 𝟙_ C ⟶ X) [HasPullback (TauCeti.orbitMap G x) x] (h : 𝟙_ C ⟶ G)
    [HasPullback (TauCeti.orbitMap G (h • x)) (h • x)] :
    TauCeti.stabilizer.pointsPresheaf G x ≅ TauCeti.stabilizer.pointsPresheaf G (h • x) :=
  (yonedaGrpObjIsoOfRepresentableBy (TauCeti.stabilizer G x)
      (TauCeti.stabilizer.pointsPresheaf G x) (TauCeti.stabilizer.representableBy G x)).symm ≪≫
    yonedaGrp.mapIso
      { hom := Grp.ofHom (TauCeti.stabilizer.smulIso G x h).inv
        inv := Grp.ofHom (TauCeti.stabilizer.smulIso G x h).hom
        hom_inv_id := Grp.hom_ext _ _ (TauCeti.stabilizer.smulIso G x h).inv_hom_id
        inv_hom_id := Grp.hom_ext _ _ (TauCeti.stabilizer.smulIso G x h).hom_inv_id } ≪≫
    yonedaGrpObjIsoOfRepresentableBy (TauCeti.stabilizer G (h • x))
      (TauCeti.stabilizer.pointsPresheaf G (h • x))
      (TauCeti.stabilizer.representableBy G (h • x))

/-- Compatibility of `pointsPresheafConjIso` with Yoneda representability on presheaves. -/
theorem pointsPresheafConjIso_hom_natural {X : C} [ModObj G X]
    (x : 𝟙_ C ⟶ X) [HasPullback (TauCeti.orbitMap G x) x] (h : 𝟙_ C ⟶ G)
    [HasPullback (TauCeti.orbitMap G (h • x)) (h • x)] :
    (yonedaGrpObjIsoOfRepresentableBy (TauCeti.stabilizer G x)
        (TauCeti.stabilizer.pointsPresheaf G x)
        (TauCeti.stabilizer.representableBy G x)).hom ≫
      (pointsPresheafConjIso G x h).hom =
      yonedaGrp.map (Grp.ofHom (TauCeti.stabilizer.smulIso G x h).inv) ≫
        (yonedaGrpObjIsoOfRepresentableBy (TauCeti.stabilizer G (h • x))
          (TauCeti.stabilizer.pointsPresheaf G (h • x))
          (TauCeti.stabilizer.representableBy G (h • x))).hom := by
  unfold pointsPresheafConjIso
  erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]; rfl

/-- Inner conjugation automorphism of a group object `G` by a global point `h : 𝟙_ C ⟶ G`. -/
def conjGroupIso (h : 𝟙_ C ⟶ G) : G ≅ G where
  hom := (toUnit G ≫ h) * 𝟙 G * (toUnit G ≫ h)⁻¹
  inv := (toUnit G ≫ h)⁻¹ * 𝟙 G * (toUnit G ≫ h)
  hom_inv_id := by simp only [MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id,
    ← Category.assoc, toUnit_unique (_ ≫ toUnit G) (toUnit G)]; group
  inv_hom_id := by simp only [MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id,
    ← Category.assoc, toUnit_unique (_ ≫ toUnit G) (toUnit G)]; group

/-- Evaluation of `(conjGroupIso G h).hom` on an arbitrary `T`-point of `G`. -/
@[reassoc (attr := simp)]
theorem comp_conjGroupIso_hom (h : 𝟙_ C ⟶ G) {T : C} (g : T ⟶ G) :
    g ≫ (conjGroupIso G h).hom = (toUnit T ≫ h) * g * (toUnit T ≫ h)⁻¹ := by
  unfold conjGroupIso; simp only [MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id,
    ← Category.assoc, toUnit_unique (g ≫ toUnit G) (toUnit T)]

/-- Evaluation of `(conjGroupIso G h).inv` on an arbitrary `T`-point of `G`. -/
@[reassoc (attr := simp)]
theorem comp_conjGroupIso_inv (h : 𝟙_ C ⟶ G) {T : C} (g : T ⟶ G) :
    g ≫ (conjGroupIso G h).inv = (toUnit T ≫ h)⁻¹ * g * (toUnit T ≫ h) := by
  unfold conjGroupIso; simp only [MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id,
    ← Category.assoc, toUnit_unique (g ≫ toUnit G) (toUnit T)]

/-- Inner conjugation `conjGroupIso G h` is a monoid-object morphism. -/
instance instIsMonHomConjGroupIsoHom (h : 𝟙_ C ⟶ G) : IsMonHom (conjGroupIso G h).hom where
  one_hom := by
    rw [MonObj.one_eq_one, comp_conjGroupIso_hom, toUnit_unit, Category.id_comp, _root_.mul_one,
      mul_inv_cancel]
  mul_hom := by
    have hμ : μ[G] = fst G G * snd G G := by rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    rw [hμ, comp_conjGroupIso_hom, MonObj.comp_mul, tensorHom_fst, tensorHom_snd,
      comp_conjGroupIso_hom, comp_conjGroupIso_hom]; group

/-- Inner conjugation by `1` is the identity isomorphism on `G`. -/
theorem conjGroupIso_one : conjGroupIso G (1 : 𝟙_ C ⟶ G) = Iso.refl G := by
  apply Iso.ext; rw [Iso.refl_hom, ← Category.id_comp (conjGroupIso G 1).hom,
    comp_conjGroupIso_hom, MonObj.comp_one, _root_.one_mul, inv_one, _root_.mul_one]

/-- Inner conjugation by `h₁ * h₂` factors as conjugation by `h₂` followed by `h₁`. -/
theorem conjGroupIso_mul (h₁ h₂ : 𝟙_ C ⟶ G) :
    conjGroupIso G (h₁ * h₂) = conjGroupIso G h₂ ≪≫ conjGroupIso G h₁ := by
  apply Iso.ext; rw [Iso.trans_hom, ← Category.id_comp (conjGroupIso G (h₁ * h₂)).hom,
    comp_conjGroupIso_hom, ← Category.id_comp ((conjGroupIso G h₂).hom ≫ (conjGroupIso G h₁).hom),
    ← Category.assoc, comp_conjGroupIso_hom, comp_conjGroupIso_hom, MonObj.comp_mul]; group

/-- Inner conjugation by `h⁻¹` is the inverse of conjugation by `h`. -/
theorem conjGroupIso_inv (h : 𝟙_ C ⟶ G) : conjGroupIso G h⁻¹ = (conjGroupIso G h).symm := by
  apply Iso.ext; rw [Iso.symm_hom, ← Category.id_comp (conjGroupIso G h⁻¹).hom,
    comp_conjGroupIso_hom, ← Category.id_comp (conjGroupIso G h).inv, comp_conjGroupIso_inv,
    GrpObj.comp_inv, inv_inv]

/-- Transporting `Subobject.mk (stabilizer.incl G x)` along `conjGroupIso G h`. -/
theorem subobject_map_conjGroupIso_stabilizer {X : C} [ModObj G X]
    (x : 𝟙_ C ⟶ X) [HasPullback (TauCeti.orbitMap G x) x] (h : 𝟙_ C ⟶ G)
    [HasPullback (TauCeti.orbitMap G (h • x)) (h • x)] :
    (Subobject.map (conjGroupIso G h).hom).obj (Subobject.mk (TauCeti.stabilizer.incl G x)) =
      Subobject.mk (TauCeti.stabilizer.incl G (h • x)) := by
  rw [Subobject.map_mk]
  refine Subobject.mk_eq_mk_of_comm _ _ (TauCeti.stabilizer.smulIso G x h).symm ?_
  rw [Iso.symm_hom, TauCeti.stabilizer.smulIso_inv_incl, comp_conjGroupIso_hom]

/-- Inverse subobject transport along `(conjGroupIso G h).inv`. -/
theorem subobject_map_conjGroupIso_inv_stabilizer {X : C} [ModObj G X]
    (x : 𝟙_ C ⟶ X) [HasPullback (TauCeti.orbitMap G x) x] (h : 𝟙_ C ⟶ G)
    [HasPullback (TauCeti.orbitMap G (h • x)) (h • x)] :
    (Subobject.map (conjGroupIso G h).inv).obj
        (Subobject.mk (TauCeti.stabilizer.incl G (h • x))) =
      Subobject.mk (TauCeti.stabilizer.incl G x) := by
  rw [Subobject.map_mk]
  refine Subobject.mk_eq_mk_of_comm _ _ (TauCeti.stabilizer.smulIso G x h) ?_
  rw [TauCeti.stabilizer.smulIso_hom_incl, comp_conjGroupIso_inv]

/-- The stabilizer subobject equals the whole group iff every `T`-point is isotropic. -/
theorem stabilizer_subobject_eq_id_iff_forall_isotropy {X : C} [ModObj G X]
    (x : 𝟙_ C ⟶ X) [HasPullback (TauCeti.orbitMap G x) x] :
    Subobject.mk (TauCeti.stabilizer.incl G x) = Subobject.mk (𝟙 G) ↔
      ∀ (T : C) (g : T ⟶ G), IsInternalIsotropy G x g := by
  rw [← Subobject.top_eq_id, ← Subobject.isIso_iff_mk_eq_top,
    ← TauCeti.isFixedPoint_iff_isIso_stabilizer_incl, TauCeti.isFixedPoint_iff_forall_smul]
  simp only [isInternalIsotropy_iff]

/-- Uniqueness of the compatible group-object structure on `TauCeti.stabilizer G x`. -/
theorem stabilizer_grpObj_unique {X : C} [ModObj G X] (x : 𝟙_ C ⟶ X)
    [HasPullback (TauCeti.orbitMap G x) x] (a b : GrpObj (TauCeti.stabilizer G x))
    (ha : @IsMonHom _ _ _ _ _ a.toMonObj _ (TauCeti.stabilizer.incl G x))
    (hb : @IsMonHom _ _ _ _ _ b.toMonObj _ (TauCeti.stabilizer.incl G x)) : a = b :=
  TauCeti.grpObj_eq_of_mono (TauCeti.stabilizer.incl G x) a b ha hb

/-- Conjugation by `conjGroupIso G h` preserves and reflects `InternalOrbitKernelRel`. -/
theorem internalOrbitKernelRel_conj_iff {X : C} [ModObj G X] (x : 𝟙_ C ⟶ X) (h : 𝟙_ C ⟶ G)
    (T : C) (g₁ g₂ : T ⟶ G) :
    InternalOrbitKernelRel G (h • x) T
        (g₁ ≫ (conjGroupIso G h).hom) (g₂ ≫ (conjGroupIso G h).hom) ↔
      InternalOrbitKernelRel G x T g₁ g₂ := by
  rw [internalOrbitKernelRel_iff_mem_stabilizerPoints,
    internalOrbitKernelRel_iff_mem_stabilizerPoints, comp_conjGroupIso_hom, comp_conjGroupIso_hom]
  have hid : ((toUnit T ≫ h) * g₁ * (toUnit T ≫ h)⁻¹)⁻¹ *
      ((toUnit T ≫ h) * g₂ * (toUnit T ≫ h)⁻¹) =
      (toUnit T ≫ h) * (g₁⁻¹ * g₂) * (toUnit T ≫ h)⁻¹ := by group
  rw [hid]
  refine ⟨fun hm ↦ ?_, TauCeti.conj_mem_stabilizerPoints_smul G x h⟩
  have hmem := TauCeti.inv_conj_mem_stabilizerPoints_of_mem_smul G x h hm
  have heq : (toUnit T ≫ h)⁻¹ * ((toUnit T ≫ h) * (g₁⁻¹ * g₂) * (toUnit T ≫ h)⁻¹) *
      (toUnit T ≫ h) = g₁⁻¹ * g₂ := by group
  rwa [heq] at hmem

/-- Right translation by `(toUnit T ≫ h)⁻¹` transports `InternalOrbitKernelRel`. -/
theorem internalOrbitKernelRel_mul_inv_right_iff {X : C} [ModObj G X] (x : 𝟙_ C ⟶ X)
    (h : 𝟙_ C ⟶ G) (T : C) (g₁ g₂ : T ⟶ G) :
    InternalOrbitKernelRel G (h • x) T (g₁ * (toUnit T ≫ h)⁻¹) (g₂ * (toUnit T ≫ h)⁻¹) ↔
      InternalOrbitKernelRel G x T g₁ g₂ := by
  rw [internalOrbitKernelRel_iff, internalOrbitKernelRel_iff, ModObj.comp_smul,
    SemigroupAction.mul_smul, SemigroupAction.mul_smul, inv_smul_smul]

/-- Quotient bijection on coset spaces induced by conjugation along `h`. -/
def internalOrbitKernelQuotientConjEquiv {X : C} [ModObj G X] (x : 𝟙_ C ⟶ X) (h : 𝟙_ C ⟶ G)
    (T : C) :
    (T ⟶ G) ⧸ TauCeti.stabilizerPoints G x T ≃
      (T ⟶ G) ⧸ TauCeti.stabilizerPoints G (h • x) T where
  toFun := Quotient.map' (· ≫ (conjGroupIso G h).hom) fun _ _ hab ↦
    (internalOrbitKernelRel_iff_leftRel G (h • x) T _ _).mp
      ((internalOrbitKernelRel_conj_iff G x h T _ _).mpr
        ((internalOrbitKernelRel_iff_leftRel G x T _ _).mpr hab))
  invFun := Quotient.map' (· ≫ (conjGroupIso G h).inv) fun _ _ hab ↦ by
    refine (internalOrbitKernelRel_iff_leftRel G x T _ _).mp
      ((internalOrbitKernelRel_conj_iff G x h T _ _).mp ?_)
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      (internalOrbitKernelRel_iff_leftRel G (h • x) T _ _).mpr hab
  left_inv q := QuotientGroup.induction_on q fun g ↦ by
    change QuotientGroup.mk ((g ≫ (conjGroupIso G h).hom) ≫ (conjGroupIso G h).inv) =
      QuotientGroup.mk g; simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv q := QuotientGroup.induction_on q fun g ↦ by
    change QuotientGroup.mk ((g ≫ (conjGroupIso G h).inv) ≫ (conjGroupIso G h).hom) =
      QuotientGroup.mk g; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Evaluation of `internalOrbitKernelQuotientConjEquiv` on cosets. -/
@[simp, grind =]
theorem internalOrbitKernelQuotientConjEquiv_mk {X : C} [ModObj G X] (x : 𝟙_ C ⟶ X)
    (h : 𝟙_ C ⟶ G) (T : C) (g : T ⟶ G) :
    internalOrbitKernelQuotientConjEquiv G x h T (QuotientGroup.mk g) =
      QuotientGroup.mk (g ≫ (conjGroupIso G h).hom) := by
  unfold internalOrbitKernelQuotientConjEquiv; rfl

end ConjugationTransport

/-! ## Section 6: Concrete `[Nontrivial]` Non-Vacuity and Separation Witnesses in `Type` -/

/-- Concrete `[Nontrivial]` separation witness on `Equiv.Perm (Fin 3)` acting on `Fin 3`. -/
theorem exists_nontrivial_stabilizer_conj_separation_witness :
    ∃ (G X : Type) (_ : Nontrivial G) (_ : Nontrivial X) (instG : GrpObj G) (instM : ModObj G X),
      let _ := instG; let _ := instM
      ∃ (x₀ x₁ : 𝟙_ Type ⟶ X) (h g₁ g₂ g₃ : 𝟙_ Type ⟶ G)
        (hg₁ : g₁ ∈ TauCeti.stabilizerPoints G x₀ (𝟙_ Type)),
        x₁ = h • x₀ ∧ g₁ ≠ 1 ∧ g₁ ∈ MulAction.stabilizer (𝟙_ Type ⟶ G) x₀ ∧
        g₂ ∉ TauCeti.stabilizerPoints G x₀ (𝟙_ Type) ∧
        g₁ ∉ TauCeti.stabilizerPoints G x₁ (𝟙_ Type) ∧
        g₃ ∈ TauCeti.stabilizerPoints G x₁ (𝟙_ Type) ∧
        (stabilizerPointsSubobjectConjEquiv G x₀ h (𝟙_ Type) ⟨g₁, hg₁⟩ : 𝟙_ Type ⟶ G) = g₃ ∧
        TauCeti.stabilizerPoints G x₀ (𝟙_ Type) ≠ TauCeti.stabilizerPoints G x₁ (𝟙_ Type) := by
  let GObj := GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of (Equiv.Perm (Fin 3)))
  let _ : GrpObj (Equiv.Perm (Fin 3)) := GObj.grp
  have hone : η[Equiv.Perm (Fin 3)] = ↾fun _ : 𝟙_ Type ↦ (1 : Equiv.Perm (Fin 3)) := rfl
  have hmul : μ[Equiv.Perm (Fin 3)] =
      ↾fun p : Equiv.Perm (Fin 3) ⊗ Equiv.Perm (Fin 3) ↦ (p.1 * p.2 : Equiv.Perm (Fin 3)) := rfl
  have hinv : ι[Equiv.Perm (Fin 3)] = ↾fun σ : Equiv.Perm (Fin 3) ↦ σ⁻¹ := rfl
  let instM : ModObj (Equiv.Perm (Fin 3)) (Fin 3) :=
    { smul := ↾fun p : Equiv.Perm (Fin 3) × Fin 3 ↦ p.1 p.2
      one_smul := by
        ext p; simp only [selfLeftAction_actionHomLeft,
          selfLeftAction_actionUnitIso]; rw [hone]; rfl
      mul_smul := by
        ext p; simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
          selfLeftAction_actionAssocIso]; rw [hmul]; rfl }
  let _ : ModObj (Equiv.Perm (Fin 3)) (Fin 3) := instM
  have hpt : ∀ {A : Type} {u v : 𝟙_ Type ⟶ A}, u PUnit.unit = v PUnit.unit → u = v :=
    fun huv ↦ TypeCat.homEquiv.injective (funext fun ⟨⟩ ↦ huv)
  have hsmul_apply (σ : 𝟙_ Type ⟶ Equiv.Perm (Fin 3)) (y : 𝟙_ Type ⟶ Fin 3) :
      (σ • y) PUnit.unit = σ PUnit.unit (y PUnit.unit) := by
    change (lift σ y ≫ instM.smul) PUnit.unit = _
    rw [types_comp_apply, CartesianMonoidalCategory.lift_apply]; rfl
  have hmul_apply (a b : 𝟙_ Type ⟶ Equiv.Perm (Fin 3)) :
      (a * b) PUnit.unit = a PUnit.unit * b PUnit.unit := by
    rw [Hom.mul_def, types_comp_apply, CartesianMonoidalCategory.lift_apply, hmul]; rfl
  have hinv_apply (a : 𝟙_ Type ⟶ Equiv.Perm (Fin 3)) : (a⁻¹) PUnit.unit = (a PUnit.unit)⁻¹ := by
    rw [Hom.inv_def, types_comp_apply, hinv]; rfl
  have hntG : Nontrivial (Equiv.Perm (Fin 3)) := by
    refine ⟨⟨1, Equiv.swap 0 1, fun heq ↦ ?_⟩⟩
    have hsup : (0 : Fin 3) ∈ (Equiv.swap (0 : Fin 3) 1).support :=
      Equiv.Perm.mem_support.mpr (by decide)
    rw [← heq] at hsup; exact absurd hsup (by decide)
  have hntX : Nontrivial (Fin 3) := inferInstance
  set x₀ : 𝟙_ Type ⟶ Fin 3 := ↾fun _ ↦ (0 : Fin 3)
  set x₁ : 𝟙_ Type ⟶ Fin 3 := ↾fun _ ↦ (1 : Fin 3)
  set h : 𝟙_ Type ⟶ Equiv.Perm (Fin 3) := ↾fun _ ↦ Equiv.swap (0 : Fin 3) 1
  set g₁ : 𝟙_ Type ⟶ Equiv.Perm (Fin 3) := ↾fun _ ↦ Equiv.swap (1 : Fin 3) 2
  set g₂ : 𝟙_ Type ⟶ Equiv.Perm (Fin 3) := ↾fun _ ↦ Equiv.swap (0 : Fin 3) 1
  set g₃ : 𝟙_ Type ⟶ Equiv.Perm (Fin 3) := ↾fun _ ↦ Equiv.swap (0 : Fin 3) 2
  have hg₁_mem : g₁ ∈ TauCeti.stabilizerPoints (Equiv.Perm (Fin 3)) x₀ (𝟙_ Type) := by
    rw [mem_stabilizerPoints_unit_iff]; apply hpt; rw [hsmul_apply]; decide
  have hsmul_x : x₁ = h • x₀ := by apply hpt; rw [hsmul_apply]; decide
  have hg₁_ne : g₁ ≠ (1 : 𝟙_ Type ⟶ Equiv.Perm (Fin 3)) := fun heq ↦ by
    have h1 := congrArg (fun f : 𝟙_ Type ⟶ Equiv.Perm (Fin 3) ↦ f PUnit.unit 1) heq
    rw [Hom.one_def, toUnit_unit, Category.id_comp, hone] at h1; exact absurd h1 (by decide)
  have hg₁_global : g₁ ∈ MulAction.stabilizer (𝟙_ Type ⟶ Equiv.Perm (Fin 3)) x₀ := by
    rw [← stabilizerPoints_globalElement_subgroup]; exact hg₁_mem
  have hg₂_nmem : g₂ ∉ TauCeti.stabilizerPoints (Equiv.Perm (Fin 3)) x₀ (𝟙_ Type) := by
    rw [mem_stabilizerPoints_unit_iff]; intro heq
    have h0 := types_congr_hom heq PUnit.unit; rw [hsmul_apply] at h0; exact absurd h0 (by decide)
  have hg₁_nmem₁ : g₁ ∉ TauCeti.stabilizerPoints (Equiv.Perm (Fin 3)) x₁ (𝟙_ Type) := by
    rw [mem_stabilizerPoints_unit_iff]; intro heq
    have h1 := types_congr_hom heq PUnit.unit; rw [hsmul_apply] at h1; exact absurd h1 (by decide)
  have hg₃_mem : g₃ ∈ TauCeti.stabilizerPoints (Equiv.Perm (Fin 3)) x₁ (𝟙_ Type) := by
    rw [mem_stabilizerPoints_unit_iff]; apply hpt; rw [hsmul_apply]; decide
  have hconj : (stabilizerPointsSubobjectConjEquiv (Equiv.Perm (Fin 3)) x₀ h (𝟙_ Type)
      ⟨g₁, hg₁_mem⟩ : 𝟙_ Type ⟶ Equiv.Perm (Fin 3)) = g₃ := by
    rw [stabilizerPointsSubobjectConjEquiv_apply_coe, toUnit_unit, Category.id_comp]
    apply hpt; rw [hmul_apply, hmul_apply, hinv_apply]; dsimp only; ext a; fin_cases a <;> decide
  have hstab_ne : TauCeti.stabilizerPoints (Equiv.Perm (Fin 3)) x₀ (𝟙_ Type) ≠
      TauCeti.stabilizerPoints (Equiv.Perm (Fin 3)) x₁ (𝟙_ Type) := fun heq ↦
    hg₁_nmem₁ (heq ▸ hg₁_mem)
  exact ⟨Equiv.Perm (Fin 3), Fin 3, hntG, hntX, GObj.grp, instM, x₀, x₁, h, g₁, g₂, g₃,
    hg₁_mem, hsmul_x, hg₁_ne, hg₁_global, hg₂_nmem, hg₁_nmem₁, hg₃_mem, hconj, hstab_ne⟩

/-- Concrete `[Nontrivial]` witness for `InternalOrbitKernelRel`, `InternalActionOrbitRel`,
and nontrivial stabilizer subobject transport under `Subobject.map (conjGroupIso G h).hom`. -/
theorem exists_nontrivial_orbitKernel_and_subobject_witness :
    ∃ (G X : Type) (_ : Nontrivial G) (_ : Nontrivial X) (instG : GrpObj G) (instM : ModObj G X),
      let _ := instG; let _ := instM
      ∃ (x₀ x₁ : 𝟙_ Type ⟶ X) (h g₁ g₂ : 𝟙_ Type ⟶ G)
        (hp₀ : HasPullback (TauCeti.orbitMap G x₀) x₀)
        (hp₁ : HasPullback (TauCeti.orbitMap G (h • x₀)) (h • x₀)),
        let _ := hp₀; let _ := hp₁
        x₁ = h • x₀ ∧ g₁ ≠ 1 ∧ InternalOrbitKernelRel G x₀ (𝟙_ Type) 1 g₁ ∧
        ¬ InternalOrbitKernelRel G x₀ (𝟙_ Type) 1 g₂ ∧
        InternalActionOrbitRel G X (𝟙_ Type) x₀ x₁ ∧
        (Subobject.map (conjGroupIso G h).hom).obj
            (Subobject.mk (TauCeti.stabilizer.incl G x₀)) =
          Subobject.mk (TauCeti.stabilizer.incl G (h • x₀)) ∧
        Subobject.mk (TauCeti.stabilizer.incl G x₀) ≠
          Subobject.mk (TauCeti.stabilizer.incl G (h • x₀)) := by
  let GObj := GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of (Equiv.Perm (Fin 3)))
  let _ : GrpObj (Equiv.Perm (Fin 3)) := GObj.grp
  have hone : η[Equiv.Perm (Fin 3)] = ↾fun _ : 𝟙_ Type ↦ (1 : Equiv.Perm (Fin 3)) := rfl
  have hmul : μ[Equiv.Perm (Fin 3)] =
      ↾fun p : Equiv.Perm (Fin 3) ⊗ Equiv.Perm (Fin 3) ↦ (p.1 * p.2 : Equiv.Perm (Fin 3)) := rfl
  let instM : ModObj (Equiv.Perm (Fin 3)) (Fin 3) :=
    { smul := ↾fun p : Equiv.Perm (Fin 3) × Fin 3 ↦ p.1 p.2
      one_smul := by
        ext p; simp only [selfLeftAction_actionHomLeft,
          selfLeftAction_actionUnitIso]; rw [hone]; rfl
      mul_smul := by
        ext p; simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
          selfLeftAction_actionAssocIso]; rw [hmul]; rfl }
  let _ : ModObj (Equiv.Perm (Fin 3)) (Fin 3) := instM
  have hpt : ∀ {A : Type} {u v : 𝟙_ Type ⟶ A}, u PUnit.unit = v PUnit.unit → u = v :=
    fun huv ↦ TypeCat.homEquiv.injective (funext fun ⟨⟩ ↦ huv)
  have hsmul_apply (σ : 𝟙_ Type ⟶ Equiv.Perm (Fin 3)) (y : 𝟙_ Type ⟶ Fin 3) :
      (σ • y) PUnit.unit = σ PUnit.unit (y PUnit.unit) := by
    change (lift σ y ≫ instM.smul) PUnit.unit = _
    rw [types_comp_apply, CartesianMonoidalCategory.lift_apply]; rfl
  have hntG : Nontrivial (Equiv.Perm (Fin 3)) :=
    ⟨⟨1, Equiv.swap 0 1, fun heq ↦
      absurd (congrArg (· 0) heq) (by simpa only [Equiv.swap_smul_self_smul] using by decide)⟩⟩
  have hntX : Nontrivial (Fin 3) := inferInstance
  set x₀ : 𝟙_ Type ⟶ Fin 3 := ↾fun _ ↦ (0 : Fin 3)
  set x₁ : 𝟙_ Type ⟶ Fin 3 := ↾fun _ ↦ (1 : Fin 3)
  set h : 𝟙_ Type ⟶ Equiv.Perm (Fin 3) := ↾fun _ ↦ Equiv.swap (0 : Fin 3) 1
  set g₁ : 𝟙_ Type ⟶ Equiv.Perm (Fin 3) := ↾fun _ ↦ Equiv.swap (1 : Fin 3) 2
  set g₂ : 𝟙_ Type ⟶ Equiv.Perm (Fin 3) := ↾fun _ ↦ Equiv.swap (0 : Fin 3) 1
  have hp₀ : HasPullback (TauCeti.orbitMap (Equiv.Perm (Fin 3)) x₀) x₀ := inferInstance
  have hp₁ : HasPullback (TauCeti.orbitMap (Equiv.Perm (Fin 3)) (h • x₀)) (h • x₀) := inferInstance
  have hsmul_x : x₁ = h • x₀ := by apply hpt; rw [hsmul_apply]; decide
  have hg₁_ne : g₁ ≠ (1 : 𝟙_ Type ⟶ Equiv.Perm (Fin 3)) := fun heq ↦ by
    have h1 := congrArg (fun f : 𝟙_ Type ⟶ Equiv.Perm (Fin 3) ↦ f PUnit.unit 1) heq
    rw [Hom.one_def, toUnit_unit, Category.id_comp, hone] at h1; exact absurd h1 (by decide)
  have hker₁ : InternalOrbitKernelRel (Equiv.Perm (Fin 3)) x₀ (𝟙_ Type) 1 g₁ := by
    rw [internalOrbitKernelRel_one_left_iff, mem_stabilizerPoints_unit_iff]; apply hpt
    rw [hsmul_apply]; decide
  have hker₂ : ¬ InternalOrbitKernelRel (Equiv.Perm (Fin 3)) x₀ (𝟙_ Type) 1 g₂ := by
    rw [internalOrbitKernelRel_one_left_iff, mem_stabilizerPoints_unit_iff]; push Not; intro heq
    have h0 := types_congr_hom heq PUnit.unit; rw [hsmul_apply] at h0; exact absurd h0 (by decide)
  have horb : InternalActionOrbitRel (Equiv.Perm (Fin 3)) (Fin 3) (𝟙_ Type) x₀ x₁ :=
    ⟨h, hsmul_x.symm⟩
  have hsub_map :
      (Subobject.map (conjGroupIso (Equiv.Perm (Fin 3)) h).hom).obj
          (Subobject.mk (TauCeti.stabilizer.incl (Equiv.Perm (Fin 3)) x₀)) =
        Subobject.mk (TauCeti.stabilizer.incl (Equiv.Perm (Fin 3)) (h • x₀)) :=
    subobject_map_conjGroupIso_stabilizer (Equiv.Perm (Fin 3)) x₀ h
  have hsub_ne :
      Subobject.mk (TauCeti.stabilizer.incl (Equiv.Perm (Fin 3)) x₀) ≠
        Subobject.mk (TauCeti.stabilizer.incl (Equiv.Perm (Fin 3)) (h • x₀)) := by
    intro heq
    let S₁ : Set (Equiv.Perm (Fin 3)) := {σ | σ 1 = 1}
    have _ : Mono (↾(Subtype.val : S₁ → Equiv.Perm (Fin 3))) := subtype_val_mono S₁
    have hle₁ : Subobject.mk (TauCeti.stabilizer.incl (Equiv.Perm (Fin 3)) (h • x₀)) ≤
        Subobject.mk (↾(Subtype.val : S₁ → Equiv.Perm (Fin 3))) := by
      refine Subobject.mk_le_mk_of_comm (↾fun s ↦
        ⟨TauCeti.stabilizer.incl (Equiv.Perm (Fin 3)) (h • x₀) s, ?_⟩) rfl
      have hpt₁ := TauCeti.comp_mem_stabilizerPoints (Equiv.Perm (Fin 3)) (h • x₀)
        (↾fun _ : 𝟙_ Type ↦ s) (TauCeti.stabilizer.incl_mem (Equiv.Perm (Fin 3)) (h • x₀))
      have hx₁ : (h • x₀) PUnit.unit = (1 : Fin 3) := by rw [← hsmul_x]; rfl
      rw [mem_stabilizerPoints_unit_iff] at hpt₁
      have hev := types_congr_hom hpt₁ PUnit.unit
      rw [hsmul_apply, types_comp_apply, hx₁] at hev; exact hev
    have hg₁_mem := (internalOrbitKernelRel_one_left_iff _ _ _ _).mp hker₁
    let w := (TauCeti.stabilizer.lift _ x₀ g₁ hg₁_mem ≫
      Subobject.ofMkLEMk _ _ (heq.le.trans hle₁)) PUnit.unit
    have hw1 : w.1 = Equiv.swap (1 : Fin 3) 2 := types_congr_hom (by
      rw [Category.assoc, Subobject.ofMkLEMk_comp, TauCeti.stabilizer.lift_incl] :
      (TauCeti.stabilizer.lift _ x₀ g₁ hg₁_mem ≫ Subobject.ofMkLEMk _ _ (heq.le.trans hle₁)) ≫
        ↾(Subtype.val : S₁ → Equiv.Perm (Fin 3)) = g₁) PUnit.unit
    have hw2 : w.1 1 = 1 := w.2
    rw [hw1] at hw2; exact absurd hw2 (by decide)
  exact ⟨Equiv.Perm (Fin 3), Fin 3, hntG, hntX, GObj.grp, instM, x₀, x₁, h, g₁, g₂,
    hp₀, hp₁, hsmul_x, hg₁_ne, hker₁, hker₂, horb, hsub_map, hsub_ne⟩

end CategoryTheory.ActionNervePartialInterop
