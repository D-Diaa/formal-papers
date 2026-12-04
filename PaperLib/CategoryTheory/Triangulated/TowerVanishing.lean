module

public import PaperLib.CategoryTheory.Triangulated.CoefficientLocalization
public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.CategoryTheory.Functor.ProZero

import PaperLib.RepresentationTheory.SiltingMutation.Defs

/-!
# Step-Nilpotent Sequential Towers, Thick Tower-Vanishing Closure, and Torsion Propagation

This module develops pretriangulated, triangulated, and abelian theory for step-$d$ nilpotent
sequential towers (`ℕᵒᵖ ⥤ C`), thick triangulated closure of eventually step-null object
properties, octahedral prime-power scalar-cone propagation, and homotopy-category strict-torsion
cone annihilation, together with concrete examples on
`HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ)`.

Given a category `C` with zero morphisms, a sequential tower `T : ℕᵒᵖ ⥤ C` is *step-`d` null*
(`CategoryTheory.IsStepNullTower T d`) if `0 < d` and every `d`-step transition
`T(k + d) ⟶ T(k)` vanishes. Every step-`d` null tower is uniformly pro-zero (`Functor.IsProZero`),
so any limit cone of `T` has a zero vertex (`isZero_of_isLimit_of_isStepNullTower`). For a tower
of functors `Φ : ℕᵒᵖ ⥤ (D ⥤ E)`, we define `ObjectProperty.isStepNullTower Φ d` and
`ObjectProperty.eventuallyStepNullTower Φ`. When each `Φ.obj n` is a triangulated functor and
each transition `Φ.map f` commutes with `ℤ`-shifts, triangle extensions add step bounds
(`d₁ + d₂`), making `ObjectProperty.eventuallyStepNullTower Φ` a thick triangulated subcategory
(`ObjectProperty.IsThick`).

In a triangulated category `D` (satisfying the octahedral axiom), we prove that for any `s : ℤ`
the thick closure of single-step cones of `s • 𝟙 X` (`ObjectProperty.singleScalarCone s`) equals
`ObjectProperty.isStrictlyTorsion (Submonoid.powers s)`: every thick subcategory containing all
cones of `s • 𝟙 X` (or all objects annihilated by `s ^ 2`) contains every cone of `(s ^ n) • 𝟙 X`
and every `s ^ n`-torsion object. In an abelian category `A`, short-exact image–cokernel
filtrations propagate `s`-torsion to all `s ^ n`-torsion directly. In `HomotopyCategory A (.up ℤ)`
for any preadditive category `A` with binary biproducts, every mapping cone of `s • 𝟙 X` is
annihilated by `s` itself (`HomotopyCategory.zsmul_id_eq_zero_of_distTriang_scalar`), yielding the
exact `s`-torsion thick closure identification and tower-limit collapse.

## Main declarations

- `CategoryTheory.IsStepNullTower`, `CategoryTheory.IsStepNullTower.map_eq_zero`,
  `CategoryTheory.IsStepNullTower.mono`, `CategoryTheory.IsStepNullTower.of_retract`,
  `CategoryTheory.IsStepNullTower.isProZero`,
  `CategoryTheory.isZero_of_isLimit_of_isStepNullTower`: step-$d$ nilpotent sequential towers,
  pro-zero bridge, and limit-cone vanishing.
- `CategoryTheory.ObjectProperty.isStepNullTower`,
  `CategoryTheory.ObjectProperty.eventuallyStepNullTower`,
  `CategoryTheory.ObjectProperty.isStepNullTower_obj₂_add_of_distTriang`,
  `CategoryTheory.ObjectProperty.instIsThickEventuallyStepNullTower`,
  `CategoryTheory.ObjectProperty.isZero_of_isLimit_of_eventuallyStepNullTower`: step-null object
  properties and thick triangulated closure for towers of triangulated functors.
- `CategoryTheory.ObjectProperty.annihilatedBy`,
  `CategoryTheory.ObjectProperty.singleScalarCone`,
  `CategoryTheory.ObjectProperty.sq_pow_zsmul_id_eq_zero_of_distTriang_pow_scalar`,
  `CategoryTheory.ObjectProperty.prop_of_distTriang_pow_scalar_of_isThick`,
  `CategoryTheory.ObjectProperty.thickClosure_singleScalarCone`,
  `CategoryTheory.ObjectProperty.isStrictlyTorsion_powers_le_of_sq_zsmul_id_eq_zero`,
  `CategoryTheory.ObjectProperty.isZero_of_isLimit_of_cone_scalar_pow`,
  `CategoryTheory.ObjectProperty.isStrictlyTorsion_powers_le_of_shortExact`: octahedral
  prime-power scalar-cone propagation, abelian short-exact torsion filtration, and tower collapse.
- `HomotopyCategory.zsmul_id_eq_zero_of_distTriang_scalar`,
  `HomotopyCategory.thickClosure_annihilatedBy_eq_isStrictlyTorsion`,
  `HomotopyCategory.isZero_of_isLimit_of_cone_scalar_pow`: strict `s`-torsion of scalar mapping
  cones in `HomotopyCategory A (.up ℤ)` and sharp tower-limit collapse.
- `HomotopyCategory.zmodFourDoubleTower`, `HomotopyCategory.doubleIdTower`,
  `HomotopyCategory.isStepNullTower_zmodFourDoubleTower`,
  `HomotopyCategory.not_isStepNullTower_const_zmod_two`,
  `HomotopyCategory.mem_thickClosure_two_torsion_single_zmod_four`,
  `HomotopyCategory.not_mem_thickClosure_two_torsion_single_int`,
  `HomotopyCategory.eventuallyStepNullTower_doubleIdTower_single_zmod_four`,
  `HomotopyCategory.not_eventuallyStepNullTower_doubleIdTower_single_int`: concrete positive and
  negative examples on `HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ)`.
-/

public section

universe v v' u u'

namespace CategoryTheory
open Category Limits Opposite Preadditive Pretriangulated ZeroObject

/-! ### 1. Step-$d$ Nilpotent Sequential Towers -/

section StepNullTower
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A sequential tower `T : ℕᵒᵖ ⥤ C` is *step-`d` null* if `0 < d` and every `d`-step transition
morphism `T(k + d) ⟶ T(k)` vanishes. -/
@[expose] def IsStepNullTower (T : ℕᵒᵖ ⥤ C) (d : ℕ) : Prop :=
  0 < d ∧ ∀ k : ℕ, T.map (homOfLE (Nat.le_add_right k d)).op = 0

/-- Definitional unfolding of `CategoryTheory.IsStepNullTower`. -/
theorem isStepNullTower_def (T : ℕᵒᵖ ⥤ C) (d : ℕ) :
    IsStepNullTower T d = (0 < d ∧ ∀ k : ℕ, T.map (homOfLE (Nat.le_add_right k d)).op = 0) :=
  rfl

/-- A sequential tower `T : ℕᵒᵖ ⥤ C` satisfies `IsStepNullTower T d` if and only if `0 < d` and
every `d`-step transition `T(k + d) ⟶ T(k)` vanishes. -/
theorem isStepNullTower_iff (T : ℕᵒᵖ ⥤ C) (d : ℕ) :
    IsStepNullTower T d ↔ 0 < d ∧ ∀ k : ℕ, T.map (homOfLE (Nat.le_add_right k d)).op = 0 :=
  Iff.rfl

/-- Every step-`d` null tower has strictly positive step bound `0 < d`. -/
theorem IsStepNullTower.pos {T : ℕᵒᵖ ⥤ C} {d : ℕ} (hT : IsStepNullTower T d) : 0 < d :=
  hT.1

/-- For a step-`d` null tower `T`, every transition `T(m) ⟶ T(k)` with `k + d ≤ m` vanishes. -/
theorem IsStepNullTower.map_eq_zero {T : ℕᵒᵖ ⥤ C} {d : ℕ} (hT : IsStepNullTower T d)
    {k m : ℕ} (hkm : k ≤ m) (hd : k + d ≤ m) :
    T.map (homOfLE hkm).op = 0 := by
  have hfac : (homOfLE hkm).op =
      (homOfLE hd).op ≫ (homOfLE (Nat.le_add_right k d)).op := Subsingleton.elim _ _
  rw [hfac, T.map_comp, hT.2 k, comp_zero]

/-- Step-nullity of a sequential tower is monotone in the step bound `d`. -/
theorem IsStepNullTower.mono {T : ℕᵒᵖ ⥤ C} {d₁ d₂ : ℕ} (hT : IsStepNullTower T d₁)
    (hd : d₁ ≤ d₂) : IsStepNullTower T d₂ :=
  ⟨lt_of_lt_of_le hT.1 hd,
    fun k ↦ hT.map_eq_zero (Nat.le_add_right k d₂) (Nat.add_le_add_left hd k)⟩

/-- Step-`d` nullity is inherited by retracts in `ℕᵒᵖ ⥤ C`. -/
theorem IsStepNullTower.of_retract {T₁ T₂ : ℕᵒᵖ ⥤ C} {d : ℕ} (r : Retract T₁ T₂)
    (hT₂ : IsStepNullTower T₂ d) : IsStepNullTower T₁ d :=
  ⟨hT₂.1, fun k ↦ by
    let f : op (k + d) ⟶ op k := (homOfLE (Nat.le_add_right k d)).op
    have hretract : r.i.app (op (k + d)) ≫ r.r.app (op (k + d)) = 𝟙 (T₁.obj (op (k + d))) :=
      congr_app r.retract (op (k + d))
    calc T₁.map f = 𝟙 (T₁.obj (op (k + d))) ≫ T₁.map f := (id_comp _).symm
      _ = r.i.app (op (k + d)) ≫ r.r.app (op (k + d)) ≫ T₁.map f := by rw [← assoc, hretract]
      _ = r.i.app (op (k + d)) ≫ T₂.map f ≫ r.r.app (op k) := by rw [r.r.naturality]
      _ = 0 := by rw [hT₂.2 k, zero_comp, comp_zero]⟩

/-- Step-`d` nullity transfers across natural isomorphisms of towers. -/
theorem IsStepNullTower.of_iso {T₁ T₂ : ℕᵒᵖ ⥤ C} {d : ℕ} (e : T₁ ≅ T₂)
    (hT₁ : IsStepNullTower T₁ d) : IsStepNullTower T₂ d :=
  hT₁.of_retract e.symm.retract

/-- Natural isomorphism invariance of `IsStepNullTower`. -/
theorem isStepNullTower_iff_of_iso {T₁ T₂ : ℕᵒᵖ ⥤ C} {d : ℕ} (e : T₁ ≅ T₂) :
    IsStepNullTower T₁ d ↔ IsStepNullTower T₂ d :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Every objectwise zero sequential tower is step-`d` null for every `d > 0`. -/
theorem IsStepNullTower.of_isZero {T : ℕᵒᵖ ⥤ C} (hT : ∀ k : ℕ, IsZero (T.obj (op k)))
    {d : ℕ} (hd : 0 < d) : IsStepNullTower T d :=
  ⟨hd, fun k ↦ (hT k).eq_of_tgt _ 0⟩

/-- Postcomposing a step-`d` null tower with a zero-morphism-preserving functor preserves
`IsStepNullTower`. -/
theorem IsStepNullTower.comp {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
    {T : ℕᵒᵖ ⥤ C} {d : ℕ} (hT : IsStepNullTower T d) (G : C ⥤ D) [G.PreservesZeroMorphisms] :
    IsStepNullTower (T ⋙ G) d :=
  ⟨hT.1, fun k ↦ by change G.map (T.map _) = 0; rw [hT.2 k, G.map_zero]⟩

/-- Every step-`d` null sequential tower is pro-zero (`Functor.IsProZero`). -/
theorem IsStepNullTower.isProZero {T : ℕᵒᵖ ⥤ C} {d : ℕ} (hT : IsStepNullTower T d) :
    T.IsProZero :=
  (Functor.isProZero_iff_forall_exists_le T).2 fun k ↦
    ⟨k + d, Nat.le_add_right k d, hT.2 k⟩

/-- **Limit-cone vanishing for step-`d` null towers**: any limit cone over a step-`d` null
sequential tower has a zero vertex. -/
theorem isZero_of_isLimit_of_isStepNullTower {T : ℕᵒᵖ ⥤ C} {d : ℕ} (hT : IsStepNullTower T d)
    {c : Cone T} (hc : IsLimit c) : IsZero c.pt :=
  hT.isProZero.isZero_of_isLimit hc

/-- The chosen limit of a step-`d` null sequential tower is a zero object. -/
theorem isZero_limit_of_isStepNullTower {T : ℕᵒᵖ ⥤ C} {d : ℕ} [HasLimit T]
    (hT : IsStepNullTower T d) : IsZero (limit T) :=
  isZero_of_isLimit_of_isStepNullTower hT (limit.isLimit T)

end StepNullTower

/-! ### 2. Step-Null Object Properties and Thick Triangulated Closure -/

namespace ObjectProperty

section TowerOfFunctors
variable {D : Type u} [Category.{v} D] {E : Type u'} [Category.{v'} E] [HasZeroMorphisms E]

/-- Given a sequential tower of functors `Φ : ℕᵒᵖ ⥤ (D ⥤ E)` and `d : ℕ`,
`isStepNullTower Φ d` is the property of objects `M : D` whose evaluated tower `Φ.flip.obj M`
is step-`d` null. -/
@[expose] def isStepNullTower (Φ : ℕᵒᵖ ⥤ (D ⥤ E)) (d : ℕ) : ObjectProperty D :=
  fun M ↦ IsStepNullTower (Φ.flip.obj M) d

/-- Definitional unfolding of `ObjectProperty.isStepNullTower`. -/
theorem isStepNullTower_def (Φ : ℕᵒᵖ ⥤ (D ⥤ E)) (d : ℕ) :
    isStepNullTower Φ d = fun M ↦ IsStepNullTower (Φ.flip.obj M) d := rfl

/-- An object `M : D` belongs to `isStepNullTower Φ d` if and only if `Φ.flip.obj M` is
step-`d` null. -/
@[simp, grind =]
theorem isStepNullTower_iff (Φ : ℕᵒᵖ ⥤ (D ⥤ E)) (d : ℕ) (M : D) :
    isStepNullTower Φ d M ↔ IsStepNullTower (Φ.flip.obj M) d := Iff.rfl

/-- Given a sequential tower of functors `Φ : ℕᵒᵖ ⥤ (D ⥤ E)`, `eventuallyStepNullTower Φ` is the
property of objects `M : D` whose evaluated tower `Φ.flip.obj M` is step-`d` null for some
`d : ℕ`. -/
@[expose] def eventuallyStepNullTower (Φ : ℕᵒᵖ ⥤ (D ⥤ E)) : ObjectProperty D :=
  fun M ↦ ∃ d : ℕ, IsStepNullTower (Φ.flip.obj M) d

/-- Definitional unfolding of `ObjectProperty.eventuallyStepNullTower`. -/
theorem eventuallyStepNullTower_def (Φ : ℕᵒᵖ ⥤ (D ⥤ E)) :
    eventuallyStepNullTower Φ = fun M ↦ ∃ d : ℕ, IsStepNullTower (Φ.flip.obj M) d := rfl

/-- An object `M : D` belongs to `eventuallyStepNullTower Φ` if and only if `Φ.flip.obj M` is
step-`d` null for some `d : ℕ`. -/
theorem eventuallyStepNullTower_iff (Φ : ℕᵒᵖ ⥤ (D ⥤ E)) (M : D) :
    eventuallyStepNullTower Φ M ↔ ∃ d : ℕ, IsStepNullTower (Φ.flip.obj M) d := Iff.rfl

/-- `isStepNullTower Φ d` is monotone in the step bound `d`. -/
theorem isStepNullTower_mono (Φ : ℕᵒᵖ ⥤ (D ⥤ E)) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    isStepNullTower Φ d₁ ≤ isStepNullTower Φ d₂ :=
  fun _ hM ↦ hM.mono hd

/-- Every fixed-step class `isStepNullTower Φ d` is contained in `eventuallyStepNullTower Φ`. -/
theorem isStepNullTower_le_eventuallyStepNullTower (Φ : ℕᵒᵖ ⥤ (D ⥤ E)) (d : ℕ) :
    isStepNullTower Φ d ≤ eventuallyStepNullTower Φ :=
  fun _ hM ↦ ⟨d, hM⟩

/-- For any object `M` in `eventuallyStepNullTower Φ`, every limit cone of `Φ.flip.obj M` has a
zero vertex. -/
theorem isZero_of_isLimit_of_eventuallyStepNullTower {Φ : ℕᵒᵖ ⥤ (D ⥤ E)} {M : D}
    (hM : eventuallyStepNullTower Φ M) {c : Cone (Φ.flip.obj M)} (hc : IsLimit c) :
    IsZero c.pt :=
  let ⟨_, hd⟩ := hM
  isZero_of_isLimit_of_isStepNullTower hd hc

/-- `isStepNullTower Φ d` is closed under retracts. -/
instance instIsStableUnderRetractsIsStepNullTower (Φ : ℕᵒᵖ ⥤ (D ⥤ E)) (d : ℕ) :
    (isStepNullTower Φ d).IsStableUnderRetracts where
  of_retract r hN := hN.of_retract (r.map Φ.flip)

/-- `eventuallyStepNullTower Φ` is closed under retracts. -/
instance instIsStableUnderRetractsEventuallyStepNullTower (Φ : ℕᵒᵖ ⥤ (D ⥤ E)) :
    (eventuallyStepNullTower Φ).IsStableUnderRetracts where
  of_retract r := fun ⟨d, hN⟩ ↦ ⟨d, hN.of_retract (r.map Φ.flip)⟩

end TowerOfFunctors

section TowerZero
variable {D : Type u} [Category.{v} D] [HasZeroMorphisms D]
  {E : Type u'} [Category.{v'} E] [HasZeroMorphisms E]

/-- Any zero object of `D` belongs to `isStepNullTower Φ d` for every `d > 0` when each stage
`Φ.obj n` preserves zero morphisms. -/
theorem isStepNullTower_of_isZero (Φ : ℕᵒᵖ ⥤ (D ⥤ E))
    [∀ n : ℕᵒᵖ, (Φ.obj n).PreservesZeroMorphisms] {X : D} (hX : IsZero X)
    {d : ℕ} (hd : 0 < d) : isStepNullTower Φ d X :=
  IsStepNullTower.of_isZero (fun k ↦ (Φ.obj (op k)).map_isZero hX) hd

/-- `eventuallyStepNullTower Φ` contains a zero object when `D` has a zero object and each stage
`Φ.obj n` preserves zero morphisms. -/
instance instContainsZeroEventuallyStepNullTower [HasZeroObject D] (Φ : ℕᵒᵖ ⥤ (D ⥤ E))
    [∀ n : ℕᵒᵖ, (Φ.obj n).PreservesZeroMorphisms] :
    (eventuallyStepNullTower Φ).ContainsZero where
  exists_zero := ⟨0, isZero_zero D, 1, isStepNullTower_of_isZero Φ (isZero_zero D) Nat.one_pos⟩

end TowerZero

section TowerShift
variable {A : Type*} [AddMonoid A]
  {D : Type u} [Category.{v} D] [HasShift D A]
  {E : Type u'} [Category.{v'} E] [HasShift E A] [HasZeroMorphisms E]
  [∀ a : A, (shiftFunctor E a).PreservesZeroMorphisms]

/-- `isStepNullTower Φ d` is stable under `A`-shifts when every stage `Φ.obj n` and every
transition `Φ.map f` commutes with `A`-shifts. -/
instance instIsStableUnderShiftIsStepNullTower (Φ : ℕᵒᵖ ⥤ (D ⥤ E)) (d : ℕ)
    [∀ n : ℕᵒᵖ, (Φ.obj n).CommShift A]
    [∀ {n m : ℕᵒᵖ} (f : n ⟶ m), NatTrans.CommShift (Φ.map f) A] :
    (isStepNullTower Φ d).IsStableUnderShift A where
  isStableUnderShiftBy a := ⟨fun M hM ↦ ⟨hM.1, fun k ↦ by
    let f : op (k + d) ⟶ op k := (homOfLE (Nat.le_add_right k d)).op
    change (Φ.map f).app (M⟦a⟧) = 0
    rw [NatTrans.app_shift (Φ.map f) a M]
    have hk : (Φ.map f).app M = 0 := hM.2 k
    rw [hk, (shiftFunctor E a).map_zero, zero_comp, comp_zero]⟩⟩

/-- `eventuallyStepNullTower Φ` is stable under `A`-shifts when every stage `Φ.obj n` and every
transition `Φ.map f` commutes with `A`-shifts. -/
instance instIsStableUnderShiftEventuallyStepNullTower (Φ : ℕᵒᵖ ⥤ (D ⥤ E))
    [∀ n : ℕᵒᵖ, (Φ.obj n).CommShift A]
    [∀ {n m : ℕᵒᵖ} (f : n ⟶ m), NatTrans.CommShift (Φ.map f) A] :
    (eventuallyStepNullTower Φ).IsStableUnderShift A where
  isStableUnderShiftBy a := ⟨fun M ⟨d, hM⟩ ↦ ⟨d, (isStepNullTower Φ d).le_shift a M hM⟩⟩

end TowerShift

section TowerPretriangulated
variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {E : Type u'} [Category.{v'} E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

/-- **Quantitative step-bound extension lemma**: in a distinguished triangle `T` in `D`, if
`T.obj₁` is step-`d₁` null and `T.obj₃` is step-`d₂` null under a tower `Φ` of triangulated
functors, then `T.obj₂` is step-`(d₁ + d₂)` null. -/
theorem isStepNullTower_obj₂_add_of_distTriang (Φ : ℕᵒᵖ ⥤ (D ⥤ E))
    [∀ n : ℕᵒᵖ, (Φ.obj n).CommShift ℤ] [∀ n : ℕᵒᵖ, (Φ.obj n).IsTriangulated]
    {T : Triangle D} (hT : T ∈ distTriang D) {d₁ d₂ : ℕ}
    (h₁ : isStepNullTower Φ d₁ T.obj₁) (h₃ : isStepNullTower Φ d₂ T.obj₃) :
    isStepNullTower Φ (d₁ + d₂) T.obj₂ := by
  refine ⟨Nat.add_pos_left h₁.1 d₂, fun k ↦ ?_⟩
  let f₁ : op (k + d₁) ⟶ op k := (homOfLE (Nat.le_add_right k d₁)).op
  let f₂ : op (k + (d₁ + d₂)) ⟶ op (k + d₁) := (homOfLE (by omega : k + d₁ ≤ k + (d₁ + d₂))).op
  have hcomp : (homOfLE (Nat.le_add_right k (d₁ + d₂))).op = f₂ ≫ f₁ := Subsingleton.elim _ _
  have hf₂Z : (Φ.map f₂).app T.obj₃ = 0 :=
    h₃.map_eq_zero (by omega) (by omega)
  have hf₂v : (Φ.map f₂).app T.obj₂ ≫ (Φ.obj (op (k + d₁))).map T.mor₂ = 0 := by
    rw [← (Φ.map f₂).naturality T.mor₂, hf₂Z, comp_zero]
  obtain ⟨q, hq⟩ := Triangle.coyoneda_exact₂ ((Φ.obj (op (k + d₁))).mapTriangle.obj T)
    ((Φ.obj (op (k + d₁))).map_distinguished T hT) ((Φ.map f₂).app T.obj₂) hf₂v
  change (Φ.map (homOfLE (Nat.le_add_right k (d₁ + d₂))).op).app T.obj₂ = 0
  rw [hcomp, Φ.map_comp, NatTrans.comp_app, hq]
  dsimp [Functor.mapTriangle]
  rw [assoc, (Φ.map f₁).naturality T.mor₁]
  have hf₁X : (Φ.map f₁).app T.obj₁ = 0 := h₁.2 k
  rw [hf₁X, zero_comp, comp_zero]

/-- `eventuallyStepNullTower Φ` is closed under extensions in distinguished triangles whenever
each stage `Φ.obj n` is a triangulated functor. -/
instance instIsTriangulatedClosed₂EventuallyStepNullTower (Φ : ℕᵒᵖ ⥤ (D ⥤ E))
    [∀ n : ℕᵒᵖ, (Φ.obj n).CommShift ℤ] [∀ n : ℕᵒᵖ, (Φ.obj n).IsTriangulated] :
    (eventuallyStepNullTower Φ).IsTriangulatedClosed₂ :=
  .mk' fun _ hT ⟨d₁, h₁⟩ ⟨d₂, h₃⟩ ↦
    ⟨d₁ + d₂, isStepNullTower_obj₂_add_of_distTriang Φ hT h₁ h₃⟩

/-- `eventuallyStepNullTower Φ` is a triangulated subcategory of `D` when every stage `Φ.obj n`
is triangulated and every transition `Φ.map f` commutes with `ℤ`-shifts. -/
instance instIsTriangulatedEventuallyStepNullTower (Φ : ℕᵒᵖ ⥤ (D ⥤ E))
    [∀ n : ℕᵒᵖ, (Φ.obj n).CommShift ℤ] [∀ n : ℕᵒᵖ, (Φ.obj n).IsTriangulated]
    [∀ {n m : ℕᵒᵖ} (f : n ⟶ m), NatTrans.CommShift (Φ.map f) ℤ] :
    (eventuallyStepNullTower Φ).IsTriangulated where

/-- `eventuallyStepNullTower Φ` is a thick triangulated subcategory of `D` when every stage
`Φ.obj n` is triangulated and every transition `Φ.map f` commutes with `ℤ`-shifts. -/
instance instIsThickEventuallyStepNullTower (Φ : ℕᵒᵖ ⥤ (D ⥤ E))
    [∀ n : ℕᵒᵖ, (Φ.obj n).CommShift ℤ] [∀ n : ℕᵒᵖ, (Φ.obj n).IsTriangulated]
    [∀ {n m : ℕᵒᵖ} (f : n ⟶ m), NatTrans.CommShift (Φ.map f) ℤ] :
    (eventuallyStepNullTower Φ).IsThick where

end TowerPretriangulated

/-! ### 3. Prime-Power Annihilation, Octahedral Scalar-Cone Propagation, and Tower Collapse -/

section PreadditiveAnnihilated
variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- `annihilatedBy s` is the property of objects `M` in a preadditive category annihilated by the
integer scalar `s` (`s • 𝟙 M = 0`). -/
@[expose] def annihilatedBy (s : ℤ) : ObjectProperty C :=
  fun M ↦ s • (𝟙 M : M ⟶ M) = 0

/-- Definitional unfolding of `ObjectProperty.annihilatedBy`. -/
theorem annihilatedBy_def (s : ℤ) :
    (annihilatedBy s : ObjectProperty C) = fun M ↦ s • (𝟙 M : M ⟶ M) = 0 := rfl

/-- An object `M : C` belongs to `annihilatedBy s` if and only if `s • 𝟙 M = 0`. -/
@[simp, grind =]
theorem annihilatedBy_iff (s : ℤ) (M : C) :
    annihilatedBy s M ↔ s • (𝟙 M : M ⟶ M) = 0 := Iff.rfl

/-- Every `s`-torsion object is strictly `Submonoid.powers s`-torsion. -/
theorem annihilatedBy_le_isStrictlyTorsion (s : ℤ) :
    (annihilatedBy s : ObjectProperty C) ≤ isStrictlyTorsion (Submonoid.powers s) :=
  fun _ hM ↦ ⟨s, ⟨1, pow_one s⟩, hM⟩

/-- `annihilatedBy s` is closed under retracts in any preadditive category. -/
instance instIsStableUnderRetractsAnnihilatedBy (s : ℤ) :
    (annihilatedBy s : ObjectProperty C).IsStableUnderRetracts where
  of_retract r hY := by
    rw [annihilatedBy_iff, ← r.retract, ← comp_zsmul, ← id_comp r.r, ← zsmul_comp, hY,
      zero_comp, comp_zero]

end PreadditiveAnnihilated

section PretriangulatedScalarCone
variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Every third vertex `Z` of a distinguished triangle `X ⟶[(s ^ n) • 𝟙 X] X ⟶ Z ⟶ X⟦1⟧` is
annihilated by `s ^ (2 * n)`. -/
theorem sq_pow_zsmul_id_eq_zero_of_distTriang_pow_scalar
    {X Z : D} {s : ℤ} {n : ℕ} {v : X ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((s ^ n) • (𝟙 X : X ⟶ X)) v w ∈ distTriang D) :
    (s ^ (2 * n)) • (𝟙 Z : Z ⟶ Z) = 0 := by
  rw [two_mul, pow_add, ← sq]
  exact sq_zsmul_id_eq_zero_of_distTriang_scalar hT

/-- `singleScalarCone s` is the isomorphism-closed class of objects `Z` isomorphic to the third
vertex of a distinguished triangle `X ⟶[s • 𝟙 X] X ⟶ Z' ⟶ X⟦1⟧`. -/
@[expose] def singleScalarCone (s : ℤ) : ObjectProperty D :=
  fun Z ↦ ∃ (X Z' : D) (v : X ⟶ Z') (w : Z' ⟶ X⟦(1 : ℤ)⟧),
    Triangle.mk (s • (𝟙 X : X ⟶ X)) v w ∈ distTriang D ∧ Nonempty (Z ≅ Z')

/-- Definitional unfolding of `ObjectProperty.singleScalarCone`. -/
theorem singleScalarCone_def (s : ℤ) :
    (singleScalarCone s : ObjectProperty D) =
      fun Z ↦ ∃ (X Z' : D) (v : X ⟶ Z') (w : Z' ⟶ X⟦(1 : ℤ)⟧),
        Triangle.mk (s • (𝟙 X : X ⟶ X)) v w ∈ distTriang D ∧ Nonempty (Z ≅ Z') := rfl

/-- An object `Z : D` belongs to `singleScalarCone s` if and only if it is isomorphic to the
third vertex of a distinguished triangle `X ⟶[s • 𝟙 X] X ⟶ Z' ⟶ X⟦1⟧`. -/
theorem singleScalarCone_iff (s : ℤ) (Z : D) :
    singleScalarCone s Z ↔ ∃ (X Z' : D) (v : X ⟶ Z') (w : Z' ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk (s • (𝟙 X : X ⟶ X)) v w ∈ distTriang D ∧ Nonempty (Z ≅ Z') := Iff.rfl

/-- Every single-step cone of `s • 𝟙 X` belongs to `scalarConeClass (Submonoid.powers s)`. -/
theorem singleScalarCone_le_scalarConeClass (s : ℤ) :
    (singleScalarCone s : ObjectProperty D) ≤ scalarConeClass (Submonoid.powers s) :=
  fun _ ⟨X, Z', v, w, hT, he⟩ ↦ ⟨X, Z', s, ⟨1, pow_one s⟩, v, w, hT, he⟩

/-- Every object in `singleScalarCone s` is annihilated by `s ^ 2`. -/
theorem sq_zsmul_id_eq_zero_of_singleScalarCone {s : ℤ} {Z : D} (hZ : singleScalarCone s Z) :
    (s ^ 2) • (𝟙 Z : Z ⟶ Z) = 0 := by
  obtain ⟨_, _, _, _, hT, ⟨e⟩⟩ := hZ
  have hZ' : (s ^ 2) • (𝟙 _ : _ ⟶ _) = 0 := sq_zsmul_id_eq_zero_of_distTriang_scalar hT
  calc (s ^ 2) • 𝟙 Z = (s ^ 2) • (e.hom ≫ 𝟙 _ ≫ e.inv) := by rw [id_comp, e.hom_inv_id]
    _ = e.hom ≫ ((s ^ 2) • 𝟙 _) ≫ e.inv := by rw [← comp_zsmul, ← zsmul_comp]
    _ = 0 := by rw [hZ', zero_comp, comp_zero]

/-- Every object in `singleScalarCone s` is strictly `Submonoid.powers s`-torsion. -/
theorem singleScalarCone_le_isStrictlyTorsion (s : ℤ) :
    (singleScalarCone s : ObjectProperty D) ≤ isStrictlyTorsion (Submonoid.powers s) :=
  (singleScalarCone_le_scalarConeClass s).trans
    (scalarConeClass_le_isStrictlyTorsion (Submonoid.powers s))

end PretriangulatedScalarCone

section TriangulatedOctahedralPropagation
variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]

/-- **Octahedral scalar-cone induction**: in a triangulated category `D`, if a thick subcategory
`P` contains a cone of `s • 𝟙 X`, then for every `n : ℕ` it contains every cone of
`(s ^ n) • 𝟙 X`. -/
theorem prop_of_distTriang_pow_scalar_of_isThick {P : ObjectProperty D} [P.IsThick]
    {s : ℤ} {X : D}
    (hcone : ∃ (C₁ : D) (v₁ : X ⟶ C₁) (w₁ : C₁ ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk (s • (𝟙 X : X ⟶ X)) v₁ w₁ ∈ distTriang D ∧ P C₁) :
    ∀ (n : ℕ) {Z : D} {v : X ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧},
      Triangle.mk ((s ^ n) • (𝟙 X : X ⟶ X)) v w ∈ distTriang D → P Z
  | 0, Z, v, w, hT => by
      have hiso : IsIso ((s ^ 0) • (𝟙 X : X ⟶ X)) := by
        rw [pow_zero, one_smul]; infer_instance
      exact IsThick.prop_of_isZero (Triangle.isZero₃_of_isIso₁ _ hT hiso)
  | n + 1, Z, v, w, hT => by
      obtain ⟨C₁, v₁, w₁, hT₁, hC₁⟩ := hcone
      obtain ⟨Cₙ, vₙ, wₙ, hTₙ⟩ := distinguished_cocone_triangle ((s ^ n) • (𝟙 X : X ⟶ X))
      have hCₙ : P Cₙ := prop_of_distTriang_pow_scalar_of_isThick ⟨C₁, v₁, w₁, hT₁, hC₁⟩ n hTₙ
      have hcomm : (s • (𝟙 X : X ⟶ X)) ≫ ((s ^ n) • (𝟙 X : X ⟶ X)) =
          (s ^ (n + 1)) • (𝟙 X : X ⟶ X) := by
        rw [zsmul_comp, comp_zsmul, id_comp, smul_smul, ← pow_succ']
      obtain ⟨oct⟩ := IsTriangulated.octahedron_axiom hcomm hT₁ hTₙ hT
      exact P.ext_of_isTriangulatedClosed₂ _ oct.mem hC₁ hCₙ

/-- If a thick subcategory `P` of a triangulated category `D` contains a cone of `s • 𝟙 M` and
`(s ^ n) • 𝟙 M = 0`, then `M` belongs to `P`. -/
theorem prop_of_pow_zsmul_id_eq_zero_of_isThick_of_cone {P : ObjectProperty D} [P.IsThick]
    {s : ℤ} {M : D} {n : ℕ}
    (hcone : ∃ (C₁ : D) (v₁ : M ⟶ C₁) (w₁ : C₁ ⟶ M⟦(1 : ℤ)⟧),
      Triangle.mk (s • (𝟙 M : M ⟶ M)) v₁ w₁ ∈ distTriang D ∧ P C₁)
    (htors : (s ^ n) • (𝟙 M : M ⟶ M) = 0) : P M := by
  obtain ⟨Z, v, w, hT⟩ := distinguished_cocone_triangle ((s ^ n) • (𝟙 M : M ⟶ M))
  have hZ : P Z := prop_of_distTriang_pow_scalar_of_isThick hcone n hT
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hT (𝟙 M)
    (by change ((s ^ n) • 𝟙 M) ≫ 𝟙 M = 0; simp [htors])
  exact P.prop_of_retract { i := v, r := r, retract := hr.symm } hZ

/-- In a triangulated category `D`, any thick subcategory containing `singleScalarCone s` contains
all power-scalar cones `scalarConeClass (Submonoid.powers s)`. -/
theorem scalarConeClass_powers_le_of_isThick {P : ObjectProperty D} [P.IsThick] {s : ℤ}
    (hP : (singleScalarCone s : ObjectProperty D) ≤ P) :
    (scalarConeClass (Submonoid.powers s) : ObjectProperty D) ≤ P := by
  rintro Z ⟨X, Z', _, ⟨n, rfl⟩, v, w, hT, ⟨e⟩⟩
  obtain ⟨C₁, v₁, w₁, hT₁⟩ := distinguished_cocone_triangle (s • (𝟙 X : X ⟶ X))
  have hC₁ : P C₁ := hP C₁ ⟨X, C₁, v₁, w₁, hT₁, ⟨Iso.refl C₁⟩⟩
  exact P.prop_of_iso e.symm (prop_of_distTriang_pow_scalar_of_isThick ⟨C₁, v₁, w₁, hT₁, hC₁⟩ n hT)

/-- In a triangulated category `D`, any thick subcategory containing `singleScalarCone s` contains
every object annihilated by a power of `s` (`isStrictlyTorsion (Submonoid.powers s)`). -/
theorem isStrictlyTorsion_powers_le_of_isThick {P : ObjectProperty D} [P.IsThick] {s : ℤ}
    (hP : (singleScalarCone s : ObjectProperty D) ≤ P) :
    (isStrictlyTorsion (Submonoid.powers s) : ObjectProperty D) ≤ P := by
  rw [← retractClosure_scalarConeClass (Submonoid.powers s), retractClosure_le_iff]
  exact scalarConeClass_powers_le_of_isThick hP

/-- In a triangulated category `D`, the thick closure of `singleScalarCone s` equals
`isStrictlyTorsion (Submonoid.powers s)`. -/
@[simp, grind =]
theorem thickClosure_singleScalarCone (s : ℤ) :
    (singleScalarCone s : ObjectProperty D).thickClosure =
      isStrictlyTorsion (Submonoid.powers s) :=
  le_antisymm
    (thickClosure_le_iff.2 (singleScalarCone_le_isStrictlyTorsion s))
    (isStrictlyTorsion_powers_le_of_isThick (le_thickClosure (singleScalarCone s)))

/-- In a triangulated category `D`, any thick subcategory containing every `s ^ 2`-torsion object
contains all `s ^ n`-torsion objects (`isStrictlyTorsion (Submonoid.powers s)`). -/
theorem isStrictlyTorsion_powers_le_of_sq_zsmul_id_eq_zero {P : ObjectProperty D} [P.IsThick]
    {s : ℤ} (hP : ∀ M : D, (s ^ 2) • (𝟙 M : M ⟶ M) = 0 → P M) :
    (isStrictlyTorsion (Submonoid.powers s) : ObjectProperty D) ≤ P :=
  isStrictlyTorsion_powers_le_of_isThick fun _ hZ ↦
    hP _ (sq_zsmul_id_eq_zero_of_singleScalarCone hZ)

/-- In a triangulated category `D`, if a thick subcategory `P` contains every `s`-torsion object
and every distinguished cone of `s • 𝟙 X` is annihilated by `s`, then `P` contains all
`s ^ n`-torsion objects (`isStrictlyTorsion (Submonoid.powers s)`). -/
theorem isStrictlyTorsion_powers_le_of_zsmul_id_eq_zero {P : ObjectProperty D} [P.IsThick]
    {s : ℤ} (hP : ∀ M : D, s • (𝟙 M : M ⟶ M) = 0 → P M)
    (hcone : ∀ (X Z : D) (v : X ⟶ Z) (w : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk (s • (𝟙 X : X ⟶ X)) v w ∈ distTriang D → s • (𝟙 Z : Z ⟶ Z) = 0) :
    (isStrictlyTorsion (Submonoid.powers s) : ObjectProperty D) ≤ P :=
  isStrictlyTorsion_powers_le_of_isThick fun _ ⟨X, Z', v, w, hT, ⟨e⟩⟩ ↦
    P.prop_of_iso e.symm (hP Z' (hcone X Z' v w hT))

variable {E : Type u'} [Category.{v'} E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

/-- **Scalar-cone tower collapse (single-object cone hypothesis)**: for a triangulated
shift-commuting tower `Φ : ℕᵒᵖ ⥤ (D ⥤ E)` on a triangulated category `D`, if some cone of
`s • 𝟙 X` belongs to `eventuallyStepNullTower Φ`, then for every `n : ℕ` every cone `Z` of
`(s ^ n) • 𝟙 X` belongs to `eventuallyStepNullTower Φ` and every limit cone of `Φ.flip.obj Z`
has a zero vertex. -/
theorem isZero_of_isLimit_of_cone_scalar_pow (Φ : ℕᵒᵖ ⥤ (D ⥤ E))
    [∀ n : ℕᵒᵖ, (Φ.obj n).CommShift ℤ] [∀ n : ℕᵒᵖ, (Φ.obj n).IsTriangulated]
    [∀ {n m : ℕᵒᵖ} (f : n ⟶ m), NatTrans.CommShift (Φ.map f) ℤ]
    {s : ℤ} {X : D}
    (hcone : ∃ (C₁ : D) (v₁ : X ⟶ C₁) (w₁ : C₁ ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk (s • (𝟙 X : X ⟶ X)) v₁ w₁ ∈ distTriang D ∧ eventuallyStepNullTower Φ C₁)
    (n : ℕ) {Z : D} {v : X ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((s ^ n) • (𝟙 X : X ⟶ X)) v w ∈ distTriang D) :
    eventuallyStepNullTower Φ Z ∧ ∀ {c : Cone (Φ.flip.obj Z)}, IsLimit c → IsZero c.pt := by
  have hZ : eventuallyStepNullTower Φ Z :=
    prop_of_distTriang_pow_scalar_of_isThick hcone n hT
  exact ⟨hZ, fun hc ↦ isZero_of_isLimit_of_eventuallyStepNullTower hZ hc⟩

/-- **Scalar-cone tower collapse (`s ^ 2`-torsion hypothesis)**: if every `s ^ 2`-torsion object
lies in `eventuallyStepNullTower Φ`, then for every `n : ℕ`, every `X : D`, and every cone `Z` of
`(s ^ n) • 𝟙 X`, `Z` lies in `eventuallyStepNullTower Φ` and every limit cone of `Φ.flip.obj Z`
has a zero vertex. -/
theorem isZero_of_isLimit_of_cone_scalar_pow_of_sq_torsion (Φ : ℕᵒᵖ ⥤ (D ⥤ E))
    [∀ n : ℕᵒᵖ, (Φ.obj n).CommShift ℤ] [∀ n : ℕᵒᵖ, (Φ.obj n).IsTriangulated]
    [∀ {n m : ℕᵒᵖ} (f : n ⟶ m), NatTrans.CommShift (Φ.map f) ℤ]
    {s : ℤ} (hΦ : ∀ M : D, (s ^ 2) • (𝟙 M : M ⟶ M) = 0 → eventuallyStepNullTower Φ M)
    (n : ℕ) {X Z : D} {v : X ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((s ^ n) • (𝟙 X : X ⟶ X)) v w ∈ distTriang D) :
    eventuallyStepNullTower Φ Z ∧ ∀ {c : Cone (Φ.flip.obj Z)}, IsLimit c → IsZero c.pt := by
  obtain ⟨C₁, v₁, w₁, hT₁⟩ := distinguished_cocone_triangle (s • (𝟙 X : X ⟶ X))
  exact isZero_of_isLimit_of_cone_scalar_pow Φ
    ⟨C₁, v₁, w₁, hT₁, hΦ C₁ (sq_zsmul_id_eq_zero_of_distTriang_scalar hT₁)⟩ n hT

/-- **Scalar-cone tower collapse (`s`-torsion hypothesis with strict-torsion cones)**: if every
`s`-torsion object lies in `eventuallyStepNullTower Φ` and every cone of `s • 𝟙 X` is annihilated
by `s`, then for every `n : ℕ`, every `X : D`, and every cone `Z` of `(s ^ n) • 𝟙 X`, `Z` lies in
`eventuallyStepNullTower Φ` and every limit cone of `Φ.flip.obj Z` has a zero vertex. -/
theorem isZero_of_isLimit_of_cone_scalar_pow_of_torsion (Φ : ℕᵒᵖ ⥤ (D ⥤ E))
    [∀ n : ℕᵒᵖ, (Φ.obj n).CommShift ℤ] [∀ n : ℕᵒᵖ, (Φ.obj n).IsTriangulated]
    [∀ {n m : ℕᵒᵖ} (f : n ⟶ m), NatTrans.CommShift (Φ.map f) ℤ]
    {s : ℤ} (hΦ : ∀ M : D, s • (𝟙 M : M ⟶ M) = 0 → eventuallyStepNullTower Φ M)
    (hcone : ∀ (X Z : D) (v : X ⟶ Z) (w : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk (s • (𝟙 X : X ⟶ X)) v w ∈ distTriang D → s • (𝟙 Z : Z ⟶ Z) = 0)
    (n : ℕ) {X Z : D} {v : X ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((s ^ n) • (𝟙 X : X ⟶ X)) v w ∈ distTriang D) :
    eventuallyStepNullTower Φ Z ∧ ∀ {c : Cone (Φ.flip.obj Z)}, IsLimit c → IsZero c.pt := by
  obtain ⟨C₁, v₁, w₁, hT₁⟩ := distinguished_cocone_triangle (s • (𝟙 X : X ⟶ X))
  exact isZero_of_isLimit_of_cone_scalar_pow Φ
    ⟨C₁, v₁, w₁, hT₁, hΦ C₁ (hcone X C₁ v₁ w₁ hT₁)⟩ n hT

end TriangulatedOctahedralPropagation

section AbelianPrimePower
variable {A : Type u} [Category.{v} A] [Abelian A]

/-- **Abelian prime-power torsion filtration**: in any abelian category `A`, if an object property
`P` contains zero objects, is closed under extensions in short exact sequences, and contains every
`s`-torsion object (`s • 𝟙 M = 0`), then `P` contains every object annihilated by `s ^ n` for all
`n : ℕ`. -/
theorem prop_of_pow_zsmul_id_eq_zero_of_shortExact {P : ObjectProperty A} [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms]
    (hext : ∀ S : ShortComplex A, S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂)
    {s : ℤ} (hP : ∀ M : A, s • (𝟙 M : M ⟶ M) = 0 → P M) :
    ∀ (n : ℕ) {M : A}, (s ^ n) • (𝟙 M : M ⟶ M) = 0 → P M
  | 0, M, hM => by
      rw [pow_zero, one_smul] at hM
      exact P.prop_of_isZero ((IsZero.iff_id_eq_zero M).2 hM)
  | n + 1, M, hM => by
      let f : M ⟶ M := s • (𝟙 M : M ⟶ M)
      let S : ShortComplex A :=
        ShortComplex.mk (image.ι f) (cokernel.π (image.ι f)) (cokernel.condition _)
      have hS : S.ShortExact :=
        { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (image.ι f))
          mono_f := inferInstance
          epi_g := inferInstance }
      have hX₃ : s • (𝟙 (cokernel (image.ι f))) = 0 := by
        rw [← cancel_epi (cokernel.π (image.ι f)), comp_zero, comp_zsmul, comp_id,
          ← id_comp (cokernel.π (image.ι f)), ← zsmul_comp]
        calc f ≫ cokernel.π (image.ι f)
            = (factorThruImage f ≫ image.ι f) ≫ cokernel.π (image.ι f) := by rw [image.fac]
          _ = 0 := by rw [assoc, cokernel.condition, comp_zero]
      have hX₁ : (s ^ n) • (𝟙 (image f)) = 0 := by
        rw [← cancel_epi (factorThruImage f), comp_zero, ← cancel_mono (image.ι f), zero_comp,
          assoc, zsmul_comp, id_comp, comp_zsmul, image.fac f]
        dsimp [f]
        rw [smul_smul, mul_comm (s ^ n) s, ← pow_succ']
        exact hM
      exact hext S hS
        (prop_of_pow_zsmul_id_eq_zero_of_shortExact hext hP n hX₁)
        (hP _ hX₃)

/-- In any abelian category `A`, an isomorphism-closed extension-closed property containing zero
and all `s`-torsion objects contains `isStrictlyTorsion (Submonoid.powers s)`. -/
theorem isStrictlyTorsion_powers_le_of_shortExact {P : ObjectProperty A} [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms]
    (hext : ∀ S : ShortComplex A, S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂)
    {s : ℤ} (hP : ∀ M : A, s • (𝟙 M : M ⟶ M) = 0 → P M) :
    (isStrictlyTorsion (Submonoid.powers s) : ObjectProperty A) ≤ P := by
  rintro M ⟨_, ⟨n, rfl⟩, hM⟩
  exact prop_of_pow_zsmul_id_eq_zero_of_shortExact hext hP n hM

end AbelianPrimePower

end ObjectProperty
end CategoryTheory

/-! ### 4. Homotopy Category Strict-Torsion Scalar Cones and Examples -/

namespace HomotopyCategory
open CategoryTheory Category Limits Opposite Preadditive Pretriangulated ZeroObject

section StrictTorsionCones
variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]

/-- In `HomotopyCategory A (ComplexShape.up ℤ)`, every distinguished cone `Z` of `s • 𝟙 X` is
annihilated by `s` itself (`s • 𝟙 Z = 0`). -/
theorem zsmul_id_eq_zero_of_distTriang_scalar
    {X Z : HomotopyCategory A (ComplexShape.up ℤ)} {s : ℤ}
    {v : X ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (s • (𝟙 X : X ⟶ X)) v w ∈
      distTriang (HomotopyCategory A (ComplexShape.up ℤ))) :
    s • (𝟙 Z : Z ⟶ Z) = 0 := by
  cases X with | mk K =>
  let φ : K ⟶ K := s • (𝟙 K : K ⟶ K)
  have hqφ : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map φ =
      s • (𝟙 ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) := by
    change (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (s • 𝟙 K) = _
    rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]
  have hcone_dist : CochainComplex.mappingCone.triangleh φ ∈
      distTriang (HomotopyCategory A (ComplexShape.up ℤ)) :=
    mappingCone_triangleh_distinguished φ
  let e : Triangle.mk (s • (𝟙 ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K))) v w ≅
      CochainComplex.mappingCone.triangleh φ :=
    isoTriangleOfIso₁₂ _ _ hT hcone_dist (Iso.refl _) (Iso.refl _) (by
      dsimp [CochainComplex.mappingCone.triangleh, CochainComplex.mappingCone.triangle]
      rw [id_comp, comp_id, hqφ])
  let eZ : Z ≅ (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone φ) := Triangle.π₃.mapIso e
  have hH : Homotopy (s • (𝟙 (CochainComplex.mappingCone φ))) 0 :=
    CochainComplex.mappingCone.descHomotopy φ _ 0 0 (CochainComplex.mappingCone.inl φ)
      (by simp [φ]) (by simp [φ])
  have hmap : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
      (s • (𝟙 (CochainComplex.mappingCone φ))) = 0 := by
    rw [HomotopyCategory.eq_of_homotopy _ _ hH, CategoryTheory.Functor.map_zero]
  have hZ' : s • (𝟙 ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone φ))) = 0 := by
    simpa [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id] using hmap
  calc s • 𝟙 Z = s • (eZ.hom ≫ 𝟙 _ ≫ eZ.inv) := by rw [id_comp, eZ.hom_inv_id]
    _ = eZ.hom ≫ (s • 𝟙 _) ≫ eZ.inv := by rw [← comp_zsmul, ← zsmul_comp]
    _ = 0 := by rw [hZ', zero_comp, comp_zero]

/-- In `HomotopyCategory A (ComplexShape.up ℤ)`, the thick closure of `annihilatedBy s` equals
`ObjectProperty.isStrictlyTorsion (Submonoid.powers s)`. -/
@[simp]
theorem thickClosure_annihilatedBy_eq_isStrictlyTorsion (s : ℤ) :
    (ObjectProperty.annihilatedBy s :
      ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ))).thickClosure =
      ObjectProperty.isStrictlyTorsion (Submonoid.powers s) := by
  refine le_antisymm ?_ ?_
  · rw [ObjectProperty.thickClosure_le_iff]
    exact ObjectProperty.annihilatedBy_le_isStrictlyTorsion s
  · exact ObjectProperty.isStrictlyTorsion_powers_le_of_zsmul_id_eq_zero
      (fun M hM ↦ ObjectProperty.le_thickClosure _ M hM)
      (fun _ _ _ _ hT ↦ zsmul_id_eq_zero_of_distTriang_scalar hT)

/-- **Homotopy-category tower-limit collapse**: for any triangulated shift-commuting tower
`Φ : ℕᵒᵖ ⥤ (HomotopyCategory A (.up ℤ) ⥤ E)`, if every `s`-torsion object lies in
`eventuallyStepNullTower Φ`, then for every `n : ℕ`, every `X`, and every cone `Z` of
`(s ^ n) • 𝟙 X`, `Z` lies in `eventuallyStepNullTower Φ` and every limit cone of `Φ.flip.obj Z`
has a zero vertex. -/
theorem isZero_of_isLimit_of_cone_scalar_pow
    {E : Type u'} [Category.{v'} E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
    [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    (Φ : ℕᵒᵖ ⥤ (HomotopyCategory A (ComplexShape.up ℤ) ⥤ E))
    [∀ n : ℕᵒᵖ, (Φ.obj n).CommShift ℤ] [∀ n : ℕᵒᵖ, (Φ.obj n).IsTriangulated]
    [∀ {n m : ℕᵒᵖ} (f : n ⟶ m), NatTrans.CommShift (Φ.map f) ℤ]
    {s : ℤ}
    (hΦ : ∀ M : HomotopyCategory A (ComplexShape.up ℤ),
      s • (𝟙 M : M ⟶ M) = 0 → ObjectProperty.eventuallyStepNullTower Φ M)
    (n : ℕ) {X Z : HomotopyCategory A (ComplexShape.up ℤ)} {v : X ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((s ^ n) • (𝟙 X : X ⟶ X)) v w ∈
      distTriang (HomotopyCategory A (ComplexShape.up ℤ))) :
    ObjectProperty.eventuallyStepNullTower Φ Z ∧
      ∀ {c : Cone (Φ.flip.obj Z)}, IsLimit c → IsZero c.pt :=
  ObjectProperty.isZero_of_isLimit_of_cone_scalar_pow_of_torsion Φ hΦ
    (fun _ _ _ _ hT' ↦ zsmul_id_eq_zero_of_distTriang_scalar hT') n hT

end StrictTorsionCones

section Examples

/-- The sequential tower on `HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ)` with constant term
`(ZMod 4)[0]` and every transition equal to multiplication by `2`. -/
@[expose] noncomputable def zmodFourDoubleTower :
    ℕᵒᵖ ⥤ HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) :=
  Functor.ofOpSequence (X := fun _ ↦
      (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 4)))
    (fun _ ↦ (2 : ℤ) • 𝟙 _)

/-- Definitional unfolding of `HomotopyCategory.zmodFourDoubleTower`. -/
theorem zmodFourDoubleTower_def :
    zmodFourDoubleTower = Functor.ofOpSequence (X := fun _ ↦
        (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 4)))
      (fun _ ↦ (2 : ℤ) • 𝟙 _) := rfl

/-- `(ZMod 4)[0]` is annihilated by `2 ^ 2 = 4`. -/
theorem pow_two_zsmul_id_single_zmod_four :
    ((2 : ℤ) ^ 2) •
      𝟙 ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 4))) = 0 := by
  rw [← (singleFunctor (ModuleCat.{0} ℤ) 0).map_id, ← Functor.map_zsmul,
    show ((2 : ℤ) ^ 2) • 𝟙 (ModuleCat.of ℤ (ZMod 4)) = 0 by
      ext x; change (4 : ℤ) • x = 0
      rw [show (4 : ℤ) • x = (4 : ZMod 4) * x by simp [zsmul_eq_mul],
        show (4 : ZMod 4) = 0 by decide, zero_mul],
    Functor.map_zero]

/-- `(ZMod 4)[0]` is not annihilated by `2`. -/
theorem two_zsmul_id_single_zmod_four_ne_zero :
    (2 : ℤ) • 𝟙 ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 4))) ≠ 0 := by
  intro h
  rw [← (singleFunctor (ModuleCat.{0} ℤ) 0).map_id, ← Functor.map_zsmul,
    ← (singleFunctor (ModuleCat.{0} ℤ) 0).map_zero] at h
  have h1 := DFunLike.congr_fun
    (ModuleCat.hom_ext_iff.mp (singleFunctor_map_injective 0 h)) (1 : ZMod 4)
  change (2 : ZMod 4) = 0 at h1
  exact (by decide : (2 : ZMod 4) ≠ 0) h1

/-- Positive witness for `IsStepNullTower`: `zmodFourDoubleTower` is step-`2` null. -/
theorem isStepNullTower_zmodFourDoubleTower : IsStepNullTower zmodFourDoubleTower 2 := by
  refine ⟨by decide, fun k ↦ ?_⟩
  have hcomp : (homOfLE (Nat.le_add_right k 2)).op =
      (homOfLE (Nat.le_add_right (k + 1) 1)).op ≫ (homOfLE (Nat.le_add_right k 1)).op :=
    Subsingleton.elim _ _
  let X := (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 4))
  have hstep (n : ℕ) : zmodFourDoubleTower.map (homOfLE (Nat.le_add_right n 1)).op =
      ((2 : ℤ) • 𝟙 X) :=
    Functor.ofOpSequence_map_homOfLE_succ _ n
  rw [hcomp, zmodFourDoubleTower.map_comp, hstep (k + 1), hstep k]
  change ((2 : ℤ) • 𝟙 X) ≫ ((2 : ℤ) • 𝟙 X) = (0 : X ⟶ X)
  rw [zsmul_comp, comp_zsmul, id_comp, smul_smul, ← sq]
  exact pow_two_zsmul_id_single_zmod_four

/-- Sharpness witness: `zmodFourDoubleTower` is not step-`1` null. -/
theorem not_isStepNullTower_one_zmodFourDoubleTower :
    ¬ IsStepNullTower zmodFourDoubleTower 1 := by
  intro h
  have h0 := h.2 0
  rw [zmodFourDoubleTower_def, Functor.ofOpSequence_map_homOfLE_succ] at h0
  exact two_zsmul_id_single_zmod_four_ne_zero h0

/-- Every limit cone of `zmodFourDoubleTower` has a zero vertex. -/
theorem isZero_of_isLimit_zmodFourDoubleTower {c : Cone zmodFourDoubleTower}
    (hc : IsLimit c) : IsZero c.pt :=
  isZero_of_isLimit_of_isStepNullTower isStepNullTower_zmodFourDoubleTower hc

/-- Negative witness for `IsStepNullTower`: the constant identity tower on `(ZMod 2)[0]` is not
step-`d` null for any `d : ℕ`. -/
theorem not_isStepNullTower_const_zmod_two (d : ℕ) :
    ¬ IsStepNullTower
      ((Functor.const ℕᵒᵖ).obj
        ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 2)))) d := by
  intro h
  have h0 : 𝟙 ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 2))) = 0 := h.2 0
  exact isStrictlyTorsion_single_zmod_two.1 ((IsZero.iff_id_eq_zero _).2 h0)

/-- The constant identity tower on `(ZMod 2)[0]` admits a limit cone whose vertex is not zero. -/
theorem exists_nonZero_isLimit_const_zmod_two :
    ∃ c : Cone ((Functor.const ℕᵒᵖ).obj
        ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 2)))),
      Nonempty (IsLimit c) ∧ ¬ IsZero c.pt := by
  let X := (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 2))
  let c : Cone ((Functor.const ℕᵒᵖ).obj X) :=
    { pt := X
      π := { app := fun _ ↦ 𝟙 X } }
  refine ⟨c, ⟨{
    lift := fun s ↦ s.π.app (op 0)
    fac := fun s ⟨k⟩ ↦ by
      have hw := s.w (homOfLE (Nat.zero_le k)).op
      simpa [c] using hw.symm
    uniq := fun s m hm ↦ by simpa [c] using hm (op 0) }⟩, isStrictlyTorsion_single_zmod_two.1⟩

/-- Positive witness for prime-power thick closure: `(ZMod 4)[0]` is annihilated by `2 ^ 2` (and
not by `2`) and belongs to the thick subcategory generated by `2`-torsion objects. -/
theorem mem_thickClosure_two_torsion_single_zmod_four :
    (ObjectProperty.annihilatedBy (2 : ℤ) :
      ObjectProperty (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))).thickClosure
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 4))) := by
  rw [thickClosure_annihilatedBy_eq_isStrictlyTorsion (A := ModuleCat.{0} ℤ) 2]
  exact ⟨(2 : ℤ) ^ 2, ⟨2, rfl⟩, pow_two_zsmul_id_single_zmod_four⟩

/-- Negative witness for prime-power thick closure: `ℤ[0]` does not belong to the thick
subcategory generated by `2`-torsion objects. -/
theorem not_mem_thickClosure_two_torsion_single_int :
    ¬ (ObjectProperty.annihilatedBy (2 : ℤ) :
      ObjectProperty (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))).thickClosure
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) := by
  rw [thickClosure_annihilatedBy_eq_isStrictlyTorsion (A := ModuleCat.{0} ℤ) 2]
  exact not_isStrictlyTorsion_single_int

/-- The triangulated functor tower on `HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ)` whose every
stage is the identity functor and whose every step transition is `2 • 𝟙 (𝟭 _)`. -/
@[expose] noncomputable def doubleIdTower :
    ℕᵒᵖ ⥤ (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) ⥤
      HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) :=
  Functor.ofOpSequence
    (X := fun _ ↦ 𝟭 (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))
    (fun _ ↦ (2 : ℤ) • 𝟙 (𝟭 _))

/-- Definitional unfolding of `HomotopyCategory.doubleIdTower`. -/
theorem doubleIdTower_def :
    doubleIdTower = Functor.ofOpSequence
      (X := fun _ ↦ 𝟭 (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))
      (fun _ ↦ (2 : ℤ) • 𝟙 (𝟭 _)) := rfl

private lemma doubleIdTower_step (n : ℕ)
    (X : HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) :
    (doubleIdTower.map (homOfLE (Nat.le_add_right n 1)).op).app X = (2 : ℤ) • 𝟙 X := by
  have h : doubleIdTower.map (homOfLE (Nat.le_add_right n 1)).op = (2 : ℤ) • 𝟙 (𝟭 _) :=
    Functor.ofOpSequence_map_homOfLE_succ _ n
  exact congr_app h X

/-- Positive witness for `ObjectProperty.eventuallyStepNullTower`: `(ZMod 4)[0]` belongs to
`ObjectProperty.eventuallyStepNullTower doubleIdTower` (with step bound `2`). -/
theorem eventuallyStepNullTower_doubleIdTower_single_zmod_four :
    ObjectProperty.eventuallyStepNullTower doubleIdTower
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 4))) := by
  refine ⟨2, by decide, fun k ↦ ?_⟩
  let X := (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 4))
  have hcomp : (homOfLE (Nat.le_add_right k 2)).op =
      (homOfLE (Nat.le_add_right (k + 1) 1)).op ≫ (homOfLE (Nat.le_add_right k 1)).op :=
    Subsingleton.elim _ _
  change (doubleIdTower.map (homOfLE (Nat.le_add_right k 2)).op).app X = 0
  rw [hcomp, doubleIdTower.map_comp, NatTrans.comp_app,
    doubleIdTower_step (k + 1) X, doubleIdTower_step k X]
  change ((2 : ℤ) • 𝟙 X) ≫ ((2 : ℤ) • 𝟙 X) = (0 : X ⟶ X)
  rw [zsmul_comp, comp_zsmul, id_comp, smul_smul, ← sq]
  exact pow_two_zsmul_id_single_zmod_four

/-- Negative witness for `ObjectProperty.eventuallyStepNullTower`: `ℤ[0]` does not belong to
`ObjectProperty.eventuallyStepNullTower doubleIdTower`. -/
theorem not_eventuallyStepNullTower_doubleIdTower_single_int :
    ¬ ObjectProperty.eventuallyStepNullTower doubleIdTower
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) := by
  rintro ⟨d, _, h0⟩
  let X := (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)
  have hpow : ∀ m : ℕ, (doubleIdTower.map (homOfLE (Nat.le_add_right 0 m)).op).app X =
      ((2 : ℤ) ^ m) • 𝟙 X := by
    intro m
    induction m with
    | zero =>
        have h1 : (homOfLE (Nat.le_add_right 0 0)).op = 𝟙 (op 0) := Subsingleton.elim _ _
        rw [h1, doubleIdTower.map_id, pow_zero, one_smul]; rfl
    | succ m ih =>
        have hcomp : (homOfLE (Nat.le_add_right 0 (m + 1))).op =
            (homOfLE (Nat.le_add_right (0 + m) 1)).op ≫ (homOfLE (Nat.le_add_right 0 m)).op :=
          Subsingleton.elim _ _
        rw [hcomp, doubleIdTower.map_comp, NatTrans.comp_app, doubleIdTower_step (0 + m) X, ih]
        change ((2 : ℤ) • 𝟙 X) ≫ (((2 : ℤ) ^ m) • 𝟙 X) = ((2 : ℤ) ^ (m + 1)) • 𝟙 X
        rw [zsmul_comp, comp_zsmul, id_comp, smul_smul, ← pow_succ']
  have hd0 : ((2 : ℤ) ^ d) • 𝟙 X = 0 := by
    have h : (doubleIdTower.map (homOfLE (Nat.le_add_right 0 d)).op).app X = 0 := h0 0
    rwa [hpow d] at h
  exact not_isStrictlyTorsion_single_int ⟨(2 : ℤ) ^ d, ⟨d, rfl⟩, hd0⟩

end Examples
end HomotopyCategory
