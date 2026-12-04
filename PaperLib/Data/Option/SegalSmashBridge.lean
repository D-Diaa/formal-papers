module

public import PaperLib.AlgebraicTopology.SegalGammaSet.MonoidSmash
public import TauCeti.CategoryTheory.Category.Pointed.Smash.Basic

/-!
# Interoperability Bridge: Pointed `Option` Types, Smash Products, and `SegalGammaOp`

This module establishes the interoperability bridge between pointed `Option` types
`Pointed.of (none : Option α)` with their symmetric monoidal smash product in `Pointed`
(from `TauCeti.CategoryTheory.Category.Pointed.Smash.Basic`) and Segal's skeletal category
`SegalGammaOp` of finite pointed sets `k_+ = Fin (k + 1)` with its smash product and middle-four
interchange coherence (from `PaperLib.AlgebraicTopology.SegalGammaSet.MonoidSmash`).

## Main definitions

* `PaperLib.Data.Option.SegalSmashBridge.optionPointed`, `optionPointedMap`, `optionPointedIso`,
  `optionPointedFunctor`: free pointed `Option` carrier and functor `Type u ⥤ Pointed.{u}`.
* `PaperLib.Data.Option.SegalSmashBridge.optionFinEquivFinSucc`, `optionFinPointedIso`,
  `optionPUnitPointedIso`, `optionEmptyPointedIso`: canonical identifications `(Fin n)_+ ≅ n_+` in
  `Pointed`.
* `PaperLib.Data.Option.SegalSmashBridge.optionSmashIso`: universe-polymorphic symmetric monoidal
  isomorphism `optionPointed α ⊗ optionPointed β ≅ optionPointed (α × β)`.
* `PaperLib.Data.Option.SegalSmashBridge.segalGammaOpUnitToPointedIso`,
  `segalGammaOpSmashToPointedIso`: canonical monoidal comparison isomorphisms for
  `SegalGammaOp.toPointedFunctor`.
* `PaperLib.Data.Option.SegalSmashBridge.pointedSmashMiddleFour`: universe-polymorphic middle-four
  interchange isomorphism `(A ⊗ B) ⊗ (C ⊗ D) ≅ (A ⊗ C) ⊗ (B ⊗ D)` in `Pointed.{u}`.

## Main results

* `PaperLib.Data.Option.SegalSmashBridge.optionPointed_isZero_of_isEmpty`,
  `toPointed_isoOfNonzeroEquiv`, `toPointed_mapIso_isoOfNonzeroEquiv`: zero-object characterization
  and naturality under nonzero bijections.
* `PaperLib.Data.Option.SegalSmashBridge.optionSmashIso_naturality`, `optionSmashIso_associator`,
  `optionSmashIso_leftUnitor`, `optionSmashIso_rightUnitor`, `optionSmashIso_braiding`: symmetric
  monoidal coherence of `optionSmashIso` with `α_`, `λ_`, `ρ_`, `β_`.
* `PaperLib.Data.Option.SegalSmashBridge.segalGammaOpSmashToPointedIso_naturality`,
  `segalGammaOpSmashToPointedIso_leftUnitor`, `segalGammaOpSmashToPointedIso_rightUnitor`,
  `segalGammaOpSmashToPointedIso_braiding`, `segalGammaOpSmashToPointedIso_associator`,
  `segalGammaOp_toPointedOption_smashCompat`: monoidal coherence for
  `SegalGammaOp.toPointedFunctor` and exact compatibility with `optionSmashIso`.
* `PaperLib.Data.Option.SegalSmashBridge.pointedSmashMiddleFour_naturality`,
  `pointedSmashMiddleFour_optionSmash`, `segalSmashMiddleFour_pointedSmash_interchange`:
  coherence of `pointedSmashMiddleFour` and its exact agreement with `SegalGammaOp.smashMiddleFour`.

## References

* J. P. May, *The Geometry of Iterated Loop Spaces*, Lecture Notes in Mathematics, Springer, 1972,
  DOI `10.1007/bfb0067491`.
* G. Segal, *Categories and cohomology theories*, Topology, 1974,
  DOI `10.1016/0040-9383(74)90022-6`.
* A. Hatcher, *Algebraic topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`.
* E. Riehl, *Category Theory in Context*, Dover Publications, 2017, ISBN `048680903X`.

All results in this module are proved under standard Lean axioms.
-/

public section

universe u

namespace PaperLib.Data.Option.SegalSmashBridge

open CategoryTheory MonoidalCategory

/-! ### Section 1: Pointed `Option` Carrier and `Fin (n + 1)` Identification -/

section OptionCarrier

/-- The pointed type `Option α` distinguished at `none`. -/
@[expose]
def optionPointed (α : Type u) : Pointed.{u} := Pointed.of (none : Option α)

/-- Definitional characterization of `optionPointed`. -/
theorem optionPointed_def (α : Type u) : optionPointed α = Pointed.of (none : Option α) := rfl

/-- The distinguished basepoint of `optionPointed α` is `none`. -/
@[simp]
theorem optionPointed_point (α : Type u) : (optionPointed α).point = (none : Option α) := rfl

/-- `optionPointed α` coincides with `typeToPointed.obj α`. -/
theorem optionPointed_eq_typeToPointed_obj (α : Type u) :
    optionPointed α = typeToPointed.obj α := rfl

/-- The pointed `Option` on `PUnit.{u + 1}` is the monoidal unit `S⁰` of `Pointed.{u}`. -/
theorem optionPointed_unit_eq_tensorUnit : optionPointed PUnit.{u + 1} = 𝟙_ Pointed.{u} := by rfl

/-- Functorial action of `Option.map` on pointed `Option` types. -/
def optionPointedMap {α β : Type u} (f : α → β) : optionPointed α ⟶ optionPointed β where
  toFun := Option.map f
  map_point := rfl

/-- Definitional characterization of `optionPointedMap`. -/
theorem optionPointedMap_def {α β : Type u} (f : α → β) :
    optionPointedMap f = ⟨Option.map f, rfl⟩ := by rfl

/-- Unapplied evaluation formula for `optionPointedMap`. -/
theorem optionPointedMap_toFun {α β : Type u} (f : α → β) (x : Option α) :
    (optionPointedMap f).toFun x = Option.map f x := by rfl

/-- `optionPointedMap f` preserves `none`. -/
@[simp]
theorem optionPointedMap_none {α β : Type u} (f : α → β) :
    (optionPointedMap f).toFun none = none := by rfl

/-- `optionPointedMap f` maps `some a` to `some (f a)`. -/
@[simp]
theorem optionPointedMap_some {α β : Type u} (f : α → β) (a : α) :
    (optionPointedMap f).toFun (some a) = some (f a) := by rfl

/-- `optionPointedMap` sends the identity function to the identity morphism. -/
@[simp]
theorem optionPointedMap_id (α : Type u) :
    optionPointedMap (id : α → α) = 𝟙 (optionPointed α) := by
  apply Pointed.Hom.ext; funext x; cases x <;> rfl

/-- `optionPointedMap` preserves function composition. -/
@[simp]
theorem optionPointedMap_comp {α β γ : Type u} (f : α → β) (g : β → γ) :
    optionPointedMap (g ∘ f) = optionPointedMap f ≫ optionPointedMap g := by
  apply Pointed.Hom.ext; funext x; cases x <;> rfl

/-- Injectivity of `f` lifts to injectivity of `optionPointedMap f`. -/
theorem optionPointedMap_injective {α β : Type u} {f : α → β}
    (hf : Function.Injective f) : Function.Injective (optionPointedMap f).toFun := by
  intro x y hxy
  cases x <;> cases y
  · rfl
  · rw [optionPointedMap_none, optionPointedMap_some] at hxy; cases hxy
  · rw [optionPointedMap_some, optionPointedMap_none] at hxy; cases hxy
  · rw [optionPointedMap_some, optionPointedMap_some] at hxy
    exact congrArg some (hf (Option.some.inj hxy))

/-- Pointed isomorphism `optionPointed α ≅ optionPointed β` induced by an equivalence `α ≃ β`. -/
def optionPointedIso {α β : Type u} (e : α ≃ β) : optionPointed α ≅ optionPointed β where
  hom := optionPointedMap e
  inv := optionPointedMap e.symm
  hom_inv_id := by
    apply Pointed.Hom.ext; funext x
    cases x with
    | none => rfl
    | some a => exact (congrArg (optionPointedMap e.symm).toFun
        (optionPointedMap_some e a)).trans ((optionPointedMap_some e.symm (e a)).trans
        (congrArg some (Equiv.symm_apply_apply e a)))
  inv_hom_id := by
    apply Pointed.Hom.ext; funext y
    cases y with
    | none => rfl
    | some b => exact (congrArg (optionPointedMap e).toFun
        (optionPointedMap_some e.symm b)).trans ((optionPointedMap_some e (e.symm b)).trans
        (congrArg some (Equiv.apply_symm_apply e b)))

/-- Forward morphism of `optionPointedIso e`. -/
@[simp]
theorem optionPointedIso_hom {α β : Type u} (e : α ≃ β) :
    (optionPointedIso e).hom = optionPointedMap e := by rfl

/-- Inverse morphism of `optionPointedIso e`. -/
@[simp]
theorem optionPointedIso_inv {α β : Type u} (e : α ≃ β) :
    (optionPointedIso e).inv = optionPointedMap e.symm := by rfl

/-- `optionPointedIso` preserves `Equiv.refl`. -/
theorem optionPointedIso_refl (α : Type u) :
    optionPointedIso (Equiv.refl α) = Iso.refl (optionPointed α) :=
  Iso.ext (optionPointedMap_id α)

/-- `optionPointedIso` respects equivalence composition. -/
theorem optionPointedIso_trans {α β γ : Type u} (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    optionPointedIso (e₁.trans e₂) = optionPointedIso e₁ ≪≫ optionPointedIso e₂ :=
  Iso.ext (optionPointedMap_comp e₁ e₂)

/-- `optionPointedIso` commutes with `.symm`. -/
theorem optionPointedIso_symm {α β : Type u} (e : α ≃ β) :
    (optionPointedIso e).symm = optionPointedIso e.symm := by apply Iso.ext; rfl

/-- The free pointed-type functor `Type u ⥤ Pointed.{u}` sending `α` to `optionPointed α`. -/
@[expose]
def optionPointedFunctor : Type u ⥤ Pointed.{u} where
  obj := optionPointed
  map f := optionPointedMap f
  map_id := optionPointedMap_id
  map_comp f g := optionPointedMap_comp f g

/-- Object action of `optionPointedFunctor`. -/
@[simp]
theorem optionPointedFunctor_obj (α : Type u) :
    optionPointedFunctor.obj α = optionPointed α := by rfl

/-- Morphism action of `optionPointedFunctor`. -/
@[simp]
theorem optionPointedFunctor_map {α β : Type u} (f : α ⟶ β) :
    optionPointedFunctor.map f = optionPointedMap f := by rfl

/-- `optionPointedFunctor` is equal to Mathlib's `typeToPointed`. -/
theorem optionPointedFunctor_eq_typeToPointed :
    optionPointedFunctor.{u} = typeToPointed.{u} := by
  apply CategoryTheory.Functor.ext
  · intro _ _ f; apply Pointed.Hom.ext; funext x; cases x <;> rfl
  · intro _; rfl

end OptionCarrier

section OptionFinBridge

/-- Canonical equivalence `Option (Fin n) ≃ Fin (n + 1)` (`none ↦ 0`, `some i ↦ i.succ`). -/
def optionFinEquivFinSucc (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) := (finSuccEquiv n).symm

/-- Definitional characterization of `optionFinEquivFinSucc`. -/
theorem optionFinEquivFinSucc_def (n : ℕ) :
    optionFinEquivFinSucc n = (finSuccEquiv n).symm := by rfl

/-- `optionFinEquivFinSucc` sends `none` to `0`. -/
@[simp]
theorem optionFinEquivFinSucc_none (n : ℕ) :
    optionFinEquivFinSucc n none = 0 := by exact finSuccEquiv_symm_none

/-- `optionFinEquivFinSucc` sends `some i` to `i.succ`. -/
@[simp]
theorem optionFinEquivFinSucc_some (n : ℕ) (i : Fin n) :
    optionFinEquivFinSucc n (some i) = i.succ := by exact finSuccEquiv_symm_some i

/-- The inverse of `optionFinEquivFinSucc` sends `0` to `none`. -/
@[simp]
theorem optionFinEquivFinSucc_symm_zero (n : ℕ) :
    (optionFinEquivFinSucc n).symm 0 = none := by exact finSuccEquiv_zero

/-- The inverse of `optionFinEquivFinSucc` sends `i.succ` to `some i`. -/
@[simp]
theorem optionFinEquivFinSucc_symm_succ (n : ℕ) (i : Fin n) :
    (optionFinEquivFinSucc n).symm i.succ = some i := by exact finSuccEquiv_succ i

/-- Canonical pointed isomorphism `optionPointed (Fin n) ≅ (SegalGammaOp.mk n).toPointed`. -/
def optionFinPointedIso (n : ℕ) : optionPointed (Fin n) ≅ (SegalGammaOp.mk n).toPointed :=
  Pointed.Iso.mk (optionFinEquivFinSucc n) (optionFinEquivFinSucc_none n)

/-- Definitional characterization of `optionFinPointedIso`. -/
theorem optionFinPointedIso_def (n : ℕ) :
    optionFinPointedIso n =
      Pointed.Iso.mk (optionFinEquivFinSucc n) (optionFinEquivFinSucc_none n) := by rfl

/-- `optionFinPointedIso` maps `none` to `0`. -/
@[simp]
theorem optionFinPointedIso_hom_none (n : ℕ) :
    (optionFinPointedIso n).hom.toFun none = (0 : Fin (n + 1)) := by exact finSuccEquiv_symm_none

/-- `optionFinPointedIso` maps `some i` to `i.succ`. -/
@[simp]
theorem optionFinPointedIso_hom_some (n : ℕ) (i : Fin n) :
    (optionFinPointedIso n).hom.toFun (some i) = i.succ := by exact finSuccEquiv_symm_some i

/-- The inverse of `optionFinPointedIso` maps `0` to `none`. -/
@[simp]
theorem optionFinPointedIso_inv_zero (n : ℕ) :
    (optionFinPointedIso n).inv.toFun (0 : Fin (n + 1)) = none := by exact finSuccEquiv_zero

/-- The inverse of `optionFinPointedIso` maps `i.succ` to `some i`. -/
@[simp]
theorem optionFinPointedIso_inv_succ (n : ℕ) (i : Fin n) :
    (optionFinPointedIso n).inv.toFun i.succ = some i := by exact finSuccEquiv_succ i

/-- Private equivalence `PUnit.{1} ≃ Fin 1`. -/
private def punitEquivFinOne : PUnit.{1} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv i := (Fin.eq_zero i).symm

/-- Canonical pointed isomorphism `𝟙_ Pointed.{0} ≅ (SegalGammaOp.mk 1).toPointed`. -/
def optionPUnitPointedIso : 𝟙_ Pointed.{0} ≅ (SegalGammaOp.mk 1).toPointed :=
  (optionPointedIso punitEquivFinOne).trans (optionFinPointedIso 1)

/-- `optionPUnitPointedIso` maps `none` to `0`. -/
@[simp]
theorem optionPUnitPointedIso_hom_none : optionPUnitPointedIso.hom.toFun none = (0 : Fin 2) := by
  rfl

/-- `optionPUnitPointedIso` maps `some u` to `1`. -/
@[simp]
theorem optionPUnitPointedIso_hom_some (u : PUnit.{1}) :
    optionPUnitPointedIso.hom.toFun (some u) = (1 : Fin 2) := by rfl

/-- The inverse of `optionPUnitPointedIso` maps `0` to `none`. -/
@[simp]
theorem optionPUnitPointedIso_inv_zero : optionPUnitPointedIso.inv.toFun (0 : Fin 2) = none := by
  rfl

/-- The inverse of `optionPUnitPointedIso` maps `1` to `some PUnit.unit`. -/
@[simp]
theorem optionPUnitPointedIso_inv_one :
    optionPUnitPointedIso.inv.toFun (1 : Fin 2) = some PUnit.unit := by rfl

/-- Canonical pointed isomorphism `optionPointed (Fin 0) ≅ (SegalGammaOp.mk 0).toPointed`. -/
def optionEmptyPointedIso : optionPointed (Fin 0) ≅ (SegalGammaOp.mk 0).toPointed :=
  optionFinPointedIso 0

/-- Definitional characterization of `optionEmptyPointedIso`. -/
theorem optionEmptyPointedIso_def : optionEmptyPointedIso = optionFinPointedIso 0 := by rfl

/-- `optionEmptyPointedIso` maps `none` to `0`. -/
@[simp]
theorem optionEmptyPointedIso_hom_none :
    optionEmptyPointedIso.hom.toFun none = (0 : Fin 1) := optionFinPointedIso_hom_none 0

/-- The inverse of `optionEmptyPointedIso` maps `0` to `none`. -/
@[simp]
theorem optionEmptyPointedIso_inv_zero :
    optionEmptyPointedIso.inv.toFun (0 : Fin 1) = none := optionFinPointedIso_inv_zero 0

/-- Every empty type `α` yields a zero object `optionPointed α` in `Pointed`. -/
theorem optionPointed_isZero_of_isEmpty (α : Type u) [IsEmpty α] :
    Limits.IsZero (optionPointed α) := by
  refine ⟨fun Y ↦ ⟨⟨⟨⟨fun _ ↦ Y.point, rfl⟩⟩, fun f ↦ ?_⟩⟩,
    fun X ↦ ⟨⟨⟨⟨fun _ ↦ none, rfl⟩⟩, fun f ↦ ?_⟩⟩⟩
  · apply Pointed.Hom.ext; funext x
    cases x with | none => exact f.map_point | some a => exact isEmptyElim a
  · apply Pointed.Hom.ext; funext x
    cases f.toFun x with
    | none => rfl
    | some a => exact isEmptyElim a

/-- `optionPointed (Fin 0)` is a zero object in `Pointed.{0}`. -/
theorem optionEmptyPointed_isZero : Limits.IsZero (optionPointed (Fin 0)) :=
  optionPointed_isZero_of_isEmpty (Fin 0)

/-- Compatibility of `SegalGammaOp.isoOfNonzeroEquiv e` under `SegalGammaOp.toPointedFunctor`
with `optionFinPointedIso` and `optionPointedMap e`. -/
theorem toPointed_isoOfNonzeroEquiv {X Y : SegalGammaOp} (e : Fin X.arity ≃ Fin Y.arity) :
    (optionFinPointedIso X.arity).hom ≫
        SegalGammaOp.toPointedFunctor.map (SegalGammaOp.isoOfNonzeroEquiv e).hom =
      optionPointedMap e ≫ (optionFinPointedIso Y.arity).hom := by
  apply Pointed.Hom.ext; funext x
  cases x with
  | none =>
    exact ((congrArg (SegalGammaOp.isoOfNonzeroEquiv e).hom
      (optionFinPointedIso_hom_none X.arity)).trans (SegalGammaOp.map_zero _)).trans
      ((congrArg (optionFinPointedIso Y.arity).hom.toFun (optionPointedMap_none e)).trans
        (optionFinPointedIso_hom_none Y.arity)).symm
  | some i =>
    exact ((congrArg (SegalGammaOp.isoOfNonzeroEquiv e).hom
      (optionFinPointedIso_hom_some X.arity i)).trans
      (SegalGammaOp.isoOfNonzeroEquiv_hom_succ e i)).trans
      ((congrArg (optionFinPointedIso Y.arity).hom.toFun (optionPointedMap_some e i)).trans
        (optionFinPointedIso_hom_some Y.arity (e i))).symm

/-- Inverse compatibility of `SegalGammaOp.isoOfNonzeroEquiv e` under
`SegalGammaOp.toPointedFunctor`. -/
theorem toPointed_isoOfNonzeroEquiv_inv {X Y : SegalGammaOp} (e : Fin X.arity ≃ Fin Y.arity) :
    SegalGammaOp.toPointedFunctor.map (SegalGammaOp.isoOfNonzeroEquiv e).inv ≫
        (optionFinPointedIso X.arity).inv =
      (optionFinPointedIso Y.arity).inv ≫ optionPointedMap e.symm := by
  apply Pointed.Hom.ext; funext j
  change (optionFinPointedIso X.arity).inv.toFun ((SegalGammaOp.isoOfNonzeroEquiv e).inv j) =
    (optionPointedMap e.symm).toFun ((optionFinPointedIso Y.arity).inv.toFun j)
  rcases Fin.eq_zero_or_eq_succ (j : Fin (Y.arity + 1)) with rfl | ⟨i, rfl⟩
  · exact ((congrArg (optionFinPointedIso X.arity).inv.toFun (SegalGammaOp.map_zero _)).trans
      (optionFinPointedIso_inv_zero X.arity)).trans
      ((congrArg (optionPointedMap e.symm).toFun (optionFinPointedIso_inv_zero Y.arity)).trans
        (optionPointedMap_none e.symm)).symm
  · exact ((congrArg (optionFinPointedIso X.arity).inv.toFun
        (SegalGammaOp.isoOfNonzeroEquiv_inv_succ e i)).trans
      (optionFinPointedIso_inv_succ X.arity (e.symm i))).trans
      ((congrArg (optionPointedMap e.symm).toFun (optionFinPointedIso_inv_succ Y.arity i)).trans
        (optionPointedMap_some e.symm i)).symm

/-- Isomorphism-level compatibility of `SegalGammaOp.isoOfNonzeroEquiv e`. -/
theorem toPointed_mapIso_isoOfNonzeroEquiv {X Y : SegalGammaOp} (e : Fin X.arity ≃ Fin Y.arity) :
    SegalGammaOp.toPointedFunctor.mapIso (SegalGammaOp.isoOfNonzeroEquiv e) =
      (optionFinPointedIso X.arity).symm ≪≫ optionPointedIso e ≪≫ optionFinPointedIso Y.arity := by
  apply Iso.ext; apply Pointed.Hom.ext; funext j
  change (SegalGammaOp.isoOfNonzeroEquiv e).hom j = (optionFinPointedIso Y.arity).hom.toFun
    ((optionPointedMap e).toFun ((optionFinPointedIso X.arity).inv.toFun j))
  rcases Fin.eq_zero_or_eq_succ (j : Fin (X.arity + 1)) with rfl | ⟨i, rfl⟩
  · simp only [SegalGammaOp.map_zero, optionFinPointedIso_inv_zero, optionPointedMap_none,
      optionFinPointedIso_hom_none]
  · simp only [SegalGammaOp.isoOfNonzeroEquiv_hom_succ, optionFinPointedIso_inv_succ,
      optionPointedMap_some, optionFinPointedIso_hom_some]

end OptionFinBridge

/-! ### Section 2: Smash Product of `Option` Types -/

section OptionSmash

private def optionSmashHom (α β : Type u) :
    optionPointed α ⊗ optionPointed β ⟶ optionPointed (α × β) :=
  Pointed.smash.lift
    (fun (x : Option α) (y : Option β) ↦ x.elim none fun a ↦ y.elim none fun b ↦ some (a, b))
    (fun _ ↦ rfl) (fun x ↦ by cases x <;> rfl)

private def optionSmashInv (α β : Type u) :
    optionPointed (α × β) ⟶ optionPointed α ⊗ optionPointed β where
  toFun o := o.elim (optionPointed α ⊗ optionPointed β).point
    fun p ↦ Pointed.smash.mk (some p.1 : (optionPointed α).X) (some p.2 : (optionPointed β).X)
  map_point := rfl

/-- Canonical pointed isomorphism `optionPointed α ⊗ optionPointed β ≅ optionPointed (α × β)`. -/
def optionSmashIso (α β : Type u) :
    optionPointed α ⊗ optionPointed β ≅ optionPointed (α × β) where
  hom := optionSmashHom α β
  inv := optionSmashInv α β
  hom_inv_id := by
    refine Pointed.tensor_ext fun x y ↦ ?_
    have hL : (optionSmashHom α β ≫ optionSmashInv α β).toFun (Pointed.smash.mk x y) =
        ((x : Option α).elim none fun a ↦ (y : Option β).elim none fun b ↦ some (a, b)).elim
          (optionPointed α ⊗ optionPointed β).point
          fun p ↦ Pointed.smash.mk (some p.1 : (optionPointed α).X)
            (some p.2 : (optionPointed β).X) :=
      congrArg (optionSmashInv α β).toFun (Pointed.smash.lift_mk (X := optionPointed α)
        (Y := optionPointed β) (Z := optionPointed (α × β)) _ _ _ x y)
    refine hL.trans ?_
    cases x with
    | none => exact (Pointed.smash.mk_point_left y).symm
    | some a => cases y with
      | none => exact (Pointed.smash.mk_point_right (X := optionPointed α)
          (Y := optionPointed β) (some a)).symm
      | some b => rfl
  inv_hom_id := by
    apply Pointed.Hom.ext; funext o
    cases o with
    | none => exact Pointed.Hom.map_point _
    | some p =>
      exact Pointed.smash.lift_mk (X := optionPointed α) (Y := optionPointed β)
        (Z := optionPointed (α × β)) _ _ _ (some p.1 : (optionPointed α).X)
        (some p.2 : (optionPointed β).X)

/-- Raw evaluation of `(optionSmashIso α β).hom` on `Pointed.smash.mk x y`. -/
theorem optionSmashIso_hom_mk {α β : Type u} (x : Option α) (y : Option β) :
    (optionSmashIso α β).hom.toFun (Pointed.smash.mk x y) =
      x.elim none fun a ↦ y.elim none fun b ↦ some (a, b) := by
  exact Pointed.smash.lift_mk (X := optionPointed α) (Y := optionPointed β)
    (Z := optionPointed (α × β)) _ _ _ x y

/-- `(optionSmashIso α β).hom` pairs `some a` and `some b` into `some (a, b)`. -/
@[simp]
theorem optionSmashIso_hom_mk_some {α β : Type u} (a : α) (b : β) :
    (optionSmashIso α β).hom.toFun (Pointed.smash.mk (some a) (some b)) = some (a, b) :=
  optionSmashIso_hom_mk (some a) (some b)

/-- `(optionSmashIso α β).hom` collapses `none` on the left factor to `none`. -/
@[simp]
theorem optionSmashIso_hom_mk_none_left {α β : Type u} (y : Option β) :
    (optionSmashIso α β).hom.toFun (Pointed.smash.mk none y) = none :=
  optionSmashIso_hom_mk none y

/-- `(optionSmashIso α β).hom` collapses `none` on the right factor to `none`. -/
@[simp]
theorem optionSmashIso_hom_mk_none_right {α β : Type u} (x : Option α) :
    (optionSmashIso α β).hom.toFun (Pointed.smash.mk x none) = none := by
  rw [optionSmashIso_hom_mk]; cases x <;> rfl

/-- `(optionSmashIso α β).inv` sends `none` to the smash basepoint. -/
@[simp]
theorem optionSmashIso_inv_none (α β : Type u) :
    (optionSmashIso α β).inv.toFun none = (optionPointed α ⊗ optionPointed β).point := by rfl

/-- `(optionSmashIso α β).inv` sends `some p` to `Pointed.smash.mk (some p.1) (some p.2)`. -/
@[simp]
theorem optionSmashIso_inv_some {α β : Type u} (p : α × β) :
    (optionSmashIso α β).inv.toFun (some p) = Pointed.smash.mk (some p.1) (some p.2) := by rfl

private lemma optionSmash_hom_mk' {α β : Type u}
    (x : (optionPointed α).X) (y : (optionPointed β).X) :
    (optionSmashIso α β).hom.toFun (Pointed.smash.mk x y) =
      (x : Option α).elim none fun a ↦ (y : Option β).elim none fun b ↦ some (a, b) :=
  optionSmashIso_hom_mk x y

/-- Naturality of `optionSmashIso` in both type arguments. -/
theorem optionSmashIso_naturality {α α' β β' : Type u} (f : α → α') (g : β → β') :
    (optionPointedMap f ⊗ₘ optionPointedMap g) ≫ (optionSmashIso α' β').hom =
      (optionSmashIso α β).hom ≫ optionPointedMap (Prod.map f g) := by
  refine Pointed.tensor_ext fun x y ↦ ?_
  rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.tensorHom_mk,
    Pointed.Hom.comp_toFun', Function.comp_apply, optionSmash_hom_mk', optionSmash_hom_mk']
  cases x <;> cases y <;> rfl

/-- Inverse naturality of `optionSmashIso` in both type arguments. -/
theorem optionSmashIso_inv_naturality {α α' β β' : Type u} (f : α → α') (g : β → β') :
    (optionSmashIso α β).inv ≫ (optionPointedMap f ⊗ₘ optionPointedMap g) =
      optionPointedMap (Prod.map f g) ≫ (optionSmashIso α' β').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← optionSmashIso_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Associator compatibility of `optionSmashIso`. -/
theorem optionSmashIso_associator (α β γ : Type u) :
    ((optionSmashIso α β).hom ▷ optionPointed γ) ≫
        (optionSmashIso (α × β) γ).hom ≫ optionPointedMap (Equiv.prodAssoc α β γ) =
      (α_ (optionPointed α) (optionPointed β) (optionPointed γ)).hom ≫
        (optionPointed α ◁ (optionSmashIso β γ).hom) ≫ (optionSmashIso α (β × γ)).hom := by
  refine Pointed.tensor_ext₃' fun x y z ↦ ?_
  rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerRight_mk,
    Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.Hom.comp_toFun', Function.comp_apply,
    Pointed.associator_hom_mk, Pointed.Hom.comp_toFun', Function.comp_apply,
    Pointed.whiskerLeft_mk, optionSmash_hom_mk', optionSmash_hom_mk',
    optionSmash_hom_mk', optionSmash_hom_mk']
  cases x <;> cases y <;> cases z <;> rfl

/-- Left unitor compatibility of `optionSmashIso`. -/
theorem optionSmashIso_leftUnitor (α : Type u) :
    (optionSmashIso PUnit.{u + 1} α).hom ≫ optionPointedMap (Equiv.punitProd α) =
      (λ_ (optionPointed α)).hom := by
  refine Pointed.tensor_ext (X := 𝟙_ Pointed.{u}) (Y := optionPointed α) fun u x ↦ ?_
  have hL : ((optionSmashIso PUnit.{u + 1} α).hom ≫
        optionPointedMap (Equiv.punitProd α)).toFun (Pointed.smash.mk u x) =
      Option.map (Equiv.punitProd α) ((optionSmashIso PUnit.{u + 1} α).hom.toFun
        (Pointed.smash.mk (X := optionPointed PUnit.{u + 1}) (Y := optionPointed α) u x)) := rfl
  refine hL.trans ((congrArg (Option.map (Equiv.punitProd α)) (optionSmashIso_hom_mk u x)).trans
    ?_)
  rw [Pointed.leftUnitor_hom_mk]; cases u <;> cases x <;> rfl

/-- Inverse left unitor compatibility of `optionSmashIso`. -/
theorem optionSmashIso_leftUnitor_inv (α : Type u) :
    (λ_ (optionPointed α)).inv ≫ (optionSmashIso PUnit.{u + 1} α).hom =
      optionPointedMap (Equiv.punitProd α).symm := by
  apply Pointed.Hom.ext; funext x
  have hL : ((λ_ (optionPointed α)).inv ≫ (optionSmashIso PUnit.{u + 1} α).hom).toFun x =
      (optionSmashIso PUnit.{u + 1} α).hom.toFun ((λ_ (optionPointed α)).inv.toFun x) := rfl
  refine hL.trans ((congrArg (optionSmashIso PUnit.{u + 1} α).hom.toFun
    (Pointed.leftUnitor_inv_apply x)).trans ((optionSmashIso_hom_mk (some PUnit.unit) x).trans ?_))
  cases x <;> rfl

/-- Right unitor compatibility of `optionSmashIso`. -/
theorem optionSmashIso_rightUnitor (α : Type u) :
    (optionSmashIso α PUnit.{u + 1}).hom ≫ optionPointedMap (Equiv.prodPUnit α) =
      (ρ_ (optionPointed α)).hom := by
  refine Pointed.tensor_ext (X := optionPointed α) (Y := 𝟙_ Pointed.{u}) fun x u ↦ ?_
  have hL : ((optionSmashIso α PUnit.{u + 1}).hom ≫
        optionPointedMap (Equiv.prodPUnit α)).toFun (Pointed.smash.mk x u) =
      Option.map (Equiv.prodPUnit α) ((optionSmashIso α PUnit.{u + 1}).hom.toFun
        (Pointed.smash.mk (X := optionPointed α) (Y := optionPointed PUnit.{u + 1}) x u)) := rfl
  refine hL.trans ((congrArg (Option.map (Equiv.prodPUnit α)) (optionSmashIso_hom_mk x u)).trans
    ?_)
  rw [Pointed.rightUnitor_hom_mk]; cases x <;> cases u <;> rfl

/-- Inverse right unitor compatibility of `optionSmashIso`. -/
theorem optionSmashIso_rightUnitor_inv (α : Type u) :
    (ρ_ (optionPointed α)).inv ≫ (optionSmashIso α PUnit.{u + 1}).hom =
      optionPointedMap (Equiv.prodPUnit α).symm := by
  apply Pointed.Hom.ext; funext x
  have hL : ((ρ_ (optionPointed α)).inv ≫ (optionSmashIso α PUnit.{u + 1}).hom).toFun x =
      (optionSmashIso α PUnit.{u + 1}).hom.toFun ((ρ_ (optionPointed α)).inv.toFun x) := rfl
  refine hL.trans ((congrArg (optionSmashIso α PUnit.{u + 1}).hom.toFun
    (Pointed.rightUnitor_inv_apply x)).trans ((optionSmashIso_hom_mk x (some PUnit.unit)).trans ?_))
  cases x <;> rfl

/-- Braiding compatibility of `optionSmashIso`. -/
theorem optionSmashIso_braiding (α β : Type u) :
    (β_ (optionPointed α) (optionPointed β)).hom ≫ (optionSmashIso β α).hom =
      (optionSmashIso α β).hom ≫ optionPointedMap (Equiv.prodComm α β) := by
  refine Pointed.tensor_ext fun x y ↦ ?_
  rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.braiding_hom_mk,
    Pointed.Hom.comp_toFun', Function.comp_apply, optionSmash_hom_mk', optionSmash_hom_mk']
  cases x <;> cases y <;> rfl

end OptionSmash

/-! ### Section 3: Canonical Monoidal Comparison for `SegalGammaOp.toPointedFunctor` -/

section SegalGammaMonoidal

/-- Unit comparison isomorphism `𝟙_ Pointed.{0} ≅ (SegalGammaOp.mk 1).toPointed`. -/
def segalGammaOpUnitToPointedIso : 𝟙_ Pointed.{0} ≅ (SegalGammaOp.mk 1).toPointed :=
  optionPUnitPointedIso

/-- Definitional identification of `segalGammaOpUnitToPointedIso`. -/
theorem segalGammaOpUnitToPointedIso_def :
    segalGammaOpUnitToPointedIso = optionPUnitPointedIso := by rfl

/-- `segalGammaOpUnitToPointedIso` maps `none` to `0`. -/
@[simp]
theorem segalGammaOpUnitToPointedIso_hom_none :
    segalGammaOpUnitToPointedIso.hom.toFun none = (0 : Fin 2) := by rfl

/-- `segalGammaOpUnitToPointedIso` maps `some u` to `1`. -/
@[simp]
theorem segalGammaOpUnitToPointedIso_hom_some (u : PUnit.{1}) :
    segalGammaOpUnitToPointedIso.hom.toFun (some u) = (1 : Fin 2) := by rfl

/-- The inverse of `segalGammaOpUnitToPointedIso` maps `0` to `none`. -/
@[simp]
theorem segalGammaOpUnitToPointedIso_inv_zero :
    segalGammaOpUnitToPointedIso.inv.toFun (0 : Fin 2) = none := by rfl

/-- The inverse of `segalGammaOpUnitToPointedIso` maps `1` to `some PUnit.unit`. -/
@[simp]
theorem segalGammaOpUnitToPointedIso_inv_one :
    segalGammaOpUnitToPointedIso.inv.toFun (1 : Fin 2) = some PUnit.unit := by rfl

/-- Canonical smash comparison isomorphism
`X.toPointed ⊗ Y.toPointed ≅ (SegalGammaOp.smash X Y).toPointed`. -/
def segalGammaOpSmashToPointedIso (X Y : SegalGammaOp) :
    X.toPointed ⊗ Y.toPointed ≅ (SegalGammaOp.smash X Y).toPointed :=
  ((optionFinPointedIso X.arity).symm ⊗ᵢ (optionFinPointedIso Y.arity).symm) ≪≫
    optionSmashIso (Fin X.arity) (Fin Y.arity) ≪≫
    optionPointedIso finProdFinEquiv ≪≫
    optionFinPointedIso (X.arity * Y.arity)

/-- Helper lemma: `Fin.cases` on `X.toPointed ⊗ Y.toPointed` reduces morphism equality to
generators `Pointed.smash.mk i.succ j.succ`. -/
theorem segalGammaOp_toPointed_tensor_ext {X Y : SegalGammaOp} {Z : Pointed.{0}}
    {f g : X.toPointed ⊗ Y.toPointed ⟶ Z}
    (h : ∀ (i : Fin X.arity) (j : Fin Y.arity),
      f.toFun (Pointed.smash.mk (X := X.toPointed) (Y := Y.toPointed) i.succ j.succ) =
        g.toFun (Pointed.smash.mk (X := X.toPointed) (Y := Y.toPointed) i.succ j.succ)) :
    f = g := by
  refine Pointed.tensor_ext fun x y ↦ ?_
  rcases Fin.eq_zero_or_eq_succ (x : Fin (X.arity + 1)) with hx | ⟨i, hx⟩
  · have hx' : x = X.toPointed.point := hx
    rw [hx', Pointed.smash.mk_point_left, ← Pointed.tensorObj_point, f.map_point, g.map_point]
  · rcases Fin.eq_zero_or_eq_succ (y : Fin (Y.arity + 1)) with hy | ⟨j, hy⟩
    · have hy' : y = Y.toPointed.point := hy
      rw [hy', Pointed.smash.mk_point_right, ← Pointed.tensorObj_point, f.map_point, g.map_point]
    · rw [show x = i.succ from hx, show y = j.succ from hy]; exact h i j

/-- `(segalGammaOpSmashToPointedIso X Y).hom` maps `Pointed.smash.mk i.succ j.succ` to
`SegalGammaOp.smashPair i j`. -/
@[simp]
theorem segalGammaOpSmashToPointedIso_hom_mk_succ (X Y : SegalGammaOp)
    (i : Fin X.arity) (j : Fin Y.arity) :
    (segalGammaOpSmashToPointedIso X Y).hom.toFun
        (Pointed.smash.mk (X := X.toPointed) (Y := Y.toPointed) i.succ j.succ) =
      SegalGammaOp.smashPair i j := by
  dsimp only [segalGammaOpSmashToPointedIso, Iso.trans_hom, tensorIso_hom]
  let si : (optionPointed (Fin X.arity)).X := some i
  let sj : (optionPointed (Fin Y.arity)).X := some j
  have h1 : (((optionFinPointedIso X.arity).symm.hom ⊗ₘ
        (optionFinPointedIso Y.arity).symm.hom).toFun
      (Pointed.smash.mk (X := X.toPointed) (Y := Y.toPointed) i.succ j.succ)) =
      Pointed.smash.mk si sj :=
    (Pointed.tensorHom_mk _ _ _ _).trans
      (congrArg₂ (Pointed.smash.mk (X := optionPointed (Fin X.arity))
        (Y := optionPointed (Fin Y.arity)))
        (optionFinPointedIso_inv_succ X.arity i) (optionFinPointedIso_inv_succ Y.arity j))
  have h2 : (optionFinPointedIso (X.arity * Y.arity)).hom.toFun
      ((optionPointedIso finProdFinEquiv).hom.toFun
        ((optionSmashIso (Fin X.arity) (Fin Y.arity)).hom.toFun (Pointed.smash.mk si sj))) =
      SegalGammaOp.smashPair i j := by
    rw [optionSmashIso_hom_mk_some, optionPointedIso_hom, optionPointedMap_some,
      optionFinPointedIso_hom_some, SegalGammaOp.smashPair_def]
  exact (congrArg (fun z ↦ (optionFinPointedIso (X.arity * Y.arity)).hom.toFun
    ((optionPointedIso finProdFinEquiv).hom.toFun
      ((optionSmashIso (Fin X.arity) (Fin Y.arity)).hom.toFun z))) h1).trans h2

/-- `(segalGammaOpSmashToPointedIso X Y).hom` maps `Pointed.smash.mk 0 y` to `0`. -/
@[simp]
theorem segalGammaOpSmashToPointedIso_hom_mk_zero_left (X Y : SegalGammaOp) (y : Y.toPointed) :
    (segalGammaOpSmashToPointedIso X Y).hom.toFun
        (Pointed.smash.mk (X := X.toPointed) (Y := Y.toPointed) (0 : Fin (X.arity + 1)) y) =
      (0 : Fin (X.arity * Y.arity + 1)) := by
  have h : (0 : Fin (X.arity + 1)) = X.toPointed.point := rfl
  rw [h, Pointed.smash.mk_point_left, ← Pointed.tensorObj_point, Pointed.Hom.map_point]; rfl

/-- `(segalGammaOpSmashToPointedIso X Y).hom` maps `Pointed.smash.mk x 0` to `0`. -/
@[simp]
theorem segalGammaOpSmashToPointedIso_hom_mk_zero_right (X Y : SegalGammaOp) (x : X.toPointed) :
    (segalGammaOpSmashToPointedIso X Y).hom.toFun
        (Pointed.smash.mk (X := X.toPointed) (Y := Y.toPointed) x (0 : Fin (Y.arity + 1))) =
      (0 : Fin (X.arity * Y.arity + 1)) := by
  have h : (0 : Fin (Y.arity + 1)) = Y.toPointed.point := rfl
  rw [h, Pointed.smash.mk_point_right, ← Pointed.tensorObj_point, Pointed.Hom.map_point]; rfl

/-- `(segalGammaOpSmashToPointedIso X Y).inv` maps `0` to the smash basepoint. -/
@[simp]
theorem segalGammaOpSmashToPointedIso_inv_zero (X Y : SegalGammaOp) :
    (segalGammaOpSmashToPointedIso X Y).inv.toFun (0 : Fin (X.arity * Y.arity + 1)) =
      (X.toPointed ⊗ Y.toPointed).point :=
  (segalGammaOpSmashToPointedIso X Y).inv.map_point

/-- Evaluation of `(segalGammaOpSmashToPointedIso X Y).inv` at any successor index `z.succ`. -/
theorem segalGammaOpSmashToPointedIso_inv_succ (X Y : SegalGammaOp)
    (z : Fin (X.arity * Y.arity)) :
    (segalGammaOpSmashToPointedIso X Y).inv.toFun z.succ =
      Pointed.smash.mk ((finProdFinEquiv.symm z).1.succ : X.toPointed)
        ((finProdFinEquiv.symm z).2.succ : Y.toPointed) := by
  dsimp only [segalGammaOpSmashToPointedIso, Iso.trans_inv, tensorIso_inv]
  let p := finProdFinEquiv.symm z
  have h1 : (optionPointedMap finProdFinEquiv.symm).toFun
      ((optionFinPointedIso (X.arity * Y.arity)).inv.toFun z.succ) = some p := by
    rw [optionFinPointedIso_inv_succ, optionPointedMap_some]
  have h3 := Pointed.tensorHom_mk (optionFinPointedIso X.arity).hom
    (optionFinPointedIso Y.arity).hom (some p.1) (some p.2)
  have h4 : Pointed.smash.mk (X := X.toPointed) (Y := Y.toPointed)
      ((optionFinPointedIso X.arity).hom.toFun (some p.1))
      ((optionFinPointedIso Y.arity).hom.toFun (some p.2)) =
      Pointed.smash.mk (p.1.succ : X.toPointed) (p.2.succ : Y.toPointed) :=
    congrArg₂ (Pointed.smash.mk (X := X.toPointed) (Y := Y.toPointed))
      (optionFinPointedIso_hom_some _ _) (optionFinPointedIso_hom_some _ _)
  exact (congrArg ((optionFinPointedIso X.arity).hom ⊗ₘ (optionFinPointedIso Y.arity).hom).toFun
    ((congrArg (optionSmashIso (Fin X.arity) (Fin Y.arity)).inv.toFun h1).trans
      (optionSmashIso_inv_some p))).trans (h3.trans h4)

/-- `(segalGammaOpSmashToPointedIso X Y).inv` maps `SegalGammaOp.smashPair i j` to
`Pointed.smash.mk i.succ j.succ`. -/
@[simp]
theorem segalGammaOpSmashToPointedIso_inv_smashPair (X Y : SegalGammaOp)
    (i : Fin X.arity) (j : Fin Y.arity) :
    (segalGammaOpSmashToPointedIso X Y).inv.toFun (SegalGammaOp.smashPair i j) =
      Pointed.smash.mk (i.succ : X.toPointed) (j.succ : Y.toPointed) := by
  rw [SegalGammaOp.smashPair_def, segalGammaOpSmashToPointedIso_inv_succ, Equiv.symm_apply_apply]

private lemma segalGammaOp_smash_hom_mk_succ {X Y : SegalGammaOp}
    {x : X.toPointed.X} {y : Y.toPointed.X} {i : Fin X.arity} {j : Fin Y.arity}
    (hx : x = i.succ) (hy : y = j.succ) :
    (segalGammaOpSmashToPointedIso X Y).hom.toFun (Pointed.smash.mk x y) =
      SegalGammaOp.smashPair i j :=
  (congrArg (segalGammaOpSmashToPointedIso X Y).hom.toFun (congrArg₂ _ hx hy)).trans
    (segalGammaOpSmashToPointedIso_hom_mk_succ X Y i j)

private lemma segalGammaOp_smash_hom_mk_zero_left {X Y : SegalGammaOp}
    {x : X.toPointed.X} (y : Y.toPointed.X) (hx : x = (0 : Fin (X.arity + 1))) :
    (segalGammaOpSmashToPointedIso X Y).hom.toFun (Pointed.smash.mk x y) =
      (0 : Fin (X.arity * Y.arity + 1)) :=
  (congrArg (segalGammaOpSmashToPointedIso X Y).hom.toFun
    (congrArg (Pointed.smash.mk (X := X.toPointed) (Y := Y.toPointed) · y) hx)).trans
    (segalGammaOpSmashToPointedIso_hom_mk_zero_left X Y y)

private lemma segalGammaOp_smash_hom_mk_zero_right {X Y : SegalGammaOp}
    (x : X.toPointed.X) {y : Y.toPointed.X} (hy : y = (0 : Fin (Y.arity + 1))) :
    (segalGammaOpSmashToPointedIso X Y).hom.toFun (Pointed.smash.mk x y) =
      (0 : Fin (X.arity * Y.arity + 1)) :=
  (congrArg (segalGammaOpSmashToPointedIso X Y).hom.toFun
    (congrArg (Pointed.smash.mk (X := X.toPointed) (Y := Y.toPointed) x) hy)).trans
    (segalGammaOpSmashToPointedIso_hom_mk_zero_right X Y x)

/-- Naturality of `segalGammaOpSmashToPointedIso` with respect to morphisms in `SegalGammaOp`. -/
theorem segalGammaOpSmashToPointedIso_naturality {X₁ X₂ Y₁ Y₂ : SegalGammaOp}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    (SegalGammaOp.toPointedFunctor.map f ⊗ₘ SegalGammaOp.toPointedFunctor.map g) ≫
        (segalGammaOpSmashToPointedIso X₂ Y₂).hom =
      (segalGammaOpSmashToPointedIso X₁ Y₁).hom ≫
        SegalGammaOp.toPointedFunctor.map (SegalGammaOp.smashMap f g) := by
  change (SegalGammaOp.toPointedHomEquiv X₁ X₂ f ⊗ₘ SegalGammaOp.toPointedHomEquiv Y₁ Y₂ g) ≫
      (segalGammaOpSmashToPointedIso X₂ Y₂).hom =
    (segalGammaOpSmashToPointedIso X₁ Y₁).hom ≫
      SegalGammaOp.toPointedHomEquiv _ _ (SegalGammaOp.smashMap f g)
  refine Pointed.tensor_ext fun x y ↦ ?_
  have hR : ((segalGammaOpSmashToPointedIso X₁ Y₁).hom ≫
        SegalGammaOp.toPointedHomEquiv _ _ (SegalGammaOp.smashMap f g)).toFun
      (Pointed.smash.mk x y) = SegalGammaOp.smashMap f g
        ((segalGammaOpSmashToPointedIso X₁ Y₁).hom.toFun (Pointed.smash.mk x y)) := rfl
  rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.tensorHom_mk, hR]
  rcases Fin.eq_zero_or_eq_succ (x : Fin (X₁.arity + 1)) with hx | ⟨i, hx⟩
  · have hfx : (SegalGammaOp.toPointedHomEquiv X₁ X₂ f).toFun x = (0 : Fin (X₂.arity + 1)) :=
      (congrArg f hx).trans (SegalGammaOp.map_zero f)
    rw [segalGammaOp_smash_hom_mk_zero_left _ hfx, segalGammaOp_smash_hom_mk_zero_left _ hx]
    exact (SegalGammaOp.map_zero _).symm
  · rcases Fin.eq_zero_or_eq_succ (y : Fin (Y₁.arity + 1)) with hy | ⟨j, hy⟩
    · have hgy : (SegalGammaOp.toPointedHomEquiv Y₁ Y₂ g).toFun y = (0 : Fin (Y₂.arity + 1)) :=
        (congrArg g hy).trans (SegalGammaOp.map_zero g)
      rw [segalGammaOp_smash_hom_mk_zero_right _ hgy, segalGammaOp_smash_hom_mk_zero_right _ hy]
      exact (SegalGammaOp.map_zero _).symm
    · rw [segalGammaOp_smash_hom_mk_succ hx hy]
      rcases Fin.eq_zero_or_eq_succ (f i.succ) with hf | ⟨i', hf⟩
      · have hfx : (SegalGammaOp.toPointedHomEquiv X₁ X₂ f).toFun x = (0 : Fin (X₂.arity + 1)) :=
          (congrArg f hx).trans hf
        rw [segalGammaOp_smash_hom_mk_zero_left _ hfx,
          SegalGammaOp.smashMap_smashPair_of_left_zero f g j hf]
      · rcases Fin.eq_zero_or_eq_succ (g j.succ) with hg | ⟨j', hg⟩
        · have hgy : (SegalGammaOp.toPointedHomEquiv Y₁ Y₂ g).toFun y =
              (0 : Fin (Y₂.arity + 1)) :=
            (congrArg g hy).trans hg
          rw [segalGammaOp_smash_hom_mk_zero_right _ hgy,
            SegalGammaOp.smashMap_smashPair_of_right_zero f g i hg]
        · have hfx : (SegalGammaOp.toPointedHomEquiv X₁ X₂ f).toFun x = i'.succ :=
            (congrArg f hx).trans hf
          have hgy : (SegalGammaOp.toPointedHomEquiv Y₁ Y₂ g).toFun y = j'.succ :=
            (congrArg g hy).trans hg
          rw [segalGammaOp_smash_hom_mk_succ hfx hgy,
            SegalGammaOp.smashMap_smashPair_of_succ_succ f g hf hg]

/-- Inverse naturality of `segalGammaOpSmashToPointedIso`. -/
theorem segalGammaOpSmashToPointedIso_inv_naturality {X₁ X₂ Y₁ Y₂ : SegalGammaOp}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    (segalGammaOpSmashToPointedIso X₁ Y₁).inv ≫
        (SegalGammaOp.toPointedFunctor.map f ⊗ₘ SegalGammaOp.toPointedFunctor.map g) =
      SegalGammaOp.toPointedFunctor.map (SegalGammaOp.smashMap f g) ≫
        (segalGammaOpSmashToPointedIso X₂ Y₂).inv := by
  have h : (SegalGammaOp.toPointedHomEquiv X₁ X₂ f ⊗ₘ SegalGammaOp.toPointedHomEquiv Y₁ Y₂ g) ≫
        (segalGammaOpSmashToPointedIso X₂ Y₂).hom =
      (segalGammaOpSmashToPointedIso X₁ Y₁).hom ≫
        SegalGammaOp.toPointedHomEquiv _ _ (SegalGammaOp.smashMap f g) :=
    segalGammaOpSmashToPointedIso_naturality f g
  change (segalGammaOpSmashToPointedIso X₁ Y₁).inv ≫
      (SegalGammaOp.toPointedHomEquiv X₁ X₂ f ⊗ₘ SegalGammaOp.toPointedHomEquiv Y₁ Y₂ g) =
    SegalGammaOp.toPointedHomEquiv _ _ (SegalGammaOp.smashMap f g) ≫
      (segalGammaOpSmashToPointedIso X₂ Y₂).inv
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Left unitor compatibility of `segalGammaOpSmashToPointedIso` and `segalGammaOpUnitToPointedIso`
with `SegalGammaOp.smashLeftUnitor`. -/
theorem segalGammaOpSmashToPointedIso_leftUnitor (X : SegalGammaOp) :
    (segalGammaOpUnitToPointedIso.hom ▷ X.toPointed) ≫
        (segalGammaOpSmashToPointedIso (SegalGammaOp.mk 1) X).hom ≫
        SegalGammaOp.toPointedFunctor.map (SegalGammaOp.smashLeftUnitor X).hom =
      (λ_ X.toPointed).hom := by
  change (segalGammaOpUnitToPointedIso.hom ▷ X.toPointed) ≫
      (segalGammaOpSmashToPointedIso (SegalGammaOp.mk 1) X).hom ≫
      SegalGammaOp.toPointedHomEquiv _ _ (SegalGammaOp.smashLeftUnitor X).hom = _
  refine Pointed.tensor_ext fun u x ↦ ?_
  rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerRight_mk,
    Pointed.Hom.comp_toFun', Function.comp_apply, SegalGammaOp.toPointedHomEquiv_apply,
    Pointed.leftUnitor_hom_mk]
  cases u with
  | none =>
    rw [segalGammaOp_smash_hom_mk_zero_left _ segalGammaOpUnitToPointedIso_hom_none]
    exact SegalGammaOp.map_zero _
  | some _ =>
    rcases Fin.eq_zero_or_eq_succ (x : Fin (X.arity + 1)) with hx | ⟨j, hx⟩
    · rw [segalGammaOp_smash_hom_mk_zero_right _ hx]; exact (SegalGammaOp.map_zero _).trans hx.symm
    · have h1 : segalGammaOpUnitToPointedIso.hom.toFun (some PUnit.unit) = (0 : Fin 1).succ := rfl
      rw [segalGammaOp_smash_hom_mk_succ h1 hx]
      exact (SegalGammaOp.smashLeftUnitor_hom_smashPair X 0 j).trans hx.symm

/-- Right unitor compatibility of `segalGammaOpSmashToPointedIso` and `segalGammaOpUnitToPointedIso`
with `SegalGammaOp.smashRightUnitor`. -/
theorem segalGammaOpSmashToPointedIso_rightUnitor (X : SegalGammaOp) :
    (X.toPointed ◁ segalGammaOpUnitToPointedIso.hom) ≫
        (segalGammaOpSmashToPointedIso X (SegalGammaOp.mk 1)).hom ≫
        SegalGammaOp.toPointedFunctor.map (SegalGammaOp.smashRightUnitor X).hom =
      (ρ_ X.toPointed).hom := by
  change (X.toPointed ◁ segalGammaOpUnitToPointedIso.hom) ≫
      (segalGammaOpSmashToPointedIso X (SegalGammaOp.mk 1)).hom ≫
      SegalGammaOp.toPointedHomEquiv _ _ (SegalGammaOp.smashRightUnitor X).hom = _
  refine Pointed.tensor_ext fun x u ↦ ?_
  rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerLeft_mk,
    Pointed.Hom.comp_toFun', Function.comp_apply, SegalGammaOp.toPointedHomEquiv_apply,
    Pointed.rightUnitor_hom_mk]
  rcases Fin.eq_zero_or_eq_succ (x : Fin (X.arity + 1)) with hx | ⟨i, hx⟩
  · rw [segalGammaOp_smash_hom_mk_zero_left _ hx]
    cases u with
    | none => exact SegalGammaOp.map_zero _
    | some _ => exact (SegalGammaOp.map_zero _).trans hx.symm
  · cases u with
    | none =>
      rw [segalGammaOp_smash_hom_mk_zero_right _ segalGammaOpUnitToPointedIso_hom_none]
      exact SegalGammaOp.map_zero _
    | some _ =>
      have h1 : segalGammaOpUnitToPointedIso.hom.toFun (some PUnit.unit) = (0 : Fin 1).succ := rfl
      rw [segalGammaOp_smash_hom_mk_succ hx h1]
      exact (SegalGammaOp.smashRightUnitor_hom_smashPair X i 0).trans hx.symm

/-- Braiding compatibility of `segalGammaOpSmashToPointedIso` with `SegalGammaOp.smashBraiding`. -/
theorem segalGammaOpSmashToPointedIso_braiding (X Y : SegalGammaOp) :
    (β_ X.toPointed Y.toPointed).hom ≫ (segalGammaOpSmashToPointedIso Y X).hom =
      (segalGammaOpSmashToPointedIso X Y).hom ≫
        SegalGammaOp.toPointedFunctor.map (SegalGammaOp.smashBraiding X Y).hom := by
  change _ = (segalGammaOpSmashToPointedIso X Y).hom ≫
      SegalGammaOp.toPointedHomEquiv _ _ (SegalGammaOp.smashBraiding X Y).hom
  refine Pointed.tensor_ext fun x y ↦ ?_
  rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.braiding_hom_mk,
    Pointed.Hom.comp_toFun', Function.comp_apply, SegalGammaOp.toPointedHomEquiv_apply]
  rcases Fin.eq_zero_or_eq_succ (x : Fin (X.arity + 1)) with hx | ⟨i, hx⟩
  · rw [segalGammaOp_smash_hom_mk_zero_right _ hx, segalGammaOp_smash_hom_mk_zero_left _ hx,
      SegalGammaOp.map_zero]
  · rcases Fin.eq_zero_or_eq_succ (y : Fin (Y.arity + 1)) with hy | ⟨j, hy⟩
    · rw [segalGammaOp_smash_hom_mk_zero_left _ hy, segalGammaOp_smash_hom_mk_zero_right _ hy,
        SegalGammaOp.map_zero]
    · rw [segalGammaOp_smash_hom_mk_succ hy hx, segalGammaOp_smash_hom_mk_succ hx hy]
      exact (SegalGammaOp.smashBraiding_hom_smashPair X Y i j).symm

/-- Associator compatibility of `segalGammaOpSmashToPointedIso` with
`SegalGammaOp.smashAssociator`. -/
theorem segalGammaOpSmashToPointedIso_associator (X Y Z : SegalGammaOp) :
    ((segalGammaOpSmashToPointedIso X Y).hom ▷ Z.toPointed) ≫
        (segalGammaOpSmashToPointedIso (SegalGammaOp.smash X Y) Z).hom ≫
        SegalGammaOp.toPointedFunctor.map (SegalGammaOp.smashAssociator X Y Z).hom =
      (α_ X.toPointed Y.toPointed Z.toPointed).hom ≫
        (X.toPointed ◁ (segalGammaOpSmashToPointedIso Y Z).hom) ≫
        (segalGammaOpSmashToPointedIso X (SegalGammaOp.smash Y Z)).hom := by
  change ((segalGammaOpSmashToPointedIso X Y).hom ▷ Z.toPointed) ≫
      (segalGammaOpSmashToPointedIso (SegalGammaOp.smash X Y) Z).hom ≫
      SegalGammaOp.toPointedHomEquiv _ _ (SegalGammaOp.smashAssociator X Y Z).hom = _
  refine Pointed.tensor_ext₃' fun x y z ↦ ?_
  rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerRight_mk,
    Pointed.Hom.comp_toFun', Function.comp_apply, SegalGammaOp.toPointedHomEquiv_apply,
    Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.associator_hom_mk,
    Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.whiskerLeft_mk]
  rcases Fin.eq_zero_or_eq_succ (x : Fin (X.arity + 1)) with hx | ⟨i, hx⟩
  · rw [segalGammaOp_smash_hom_mk_zero_left _ hx, segalGammaOp_smash_hom_mk_zero_left _ rfl,
      segalGammaOp_smash_hom_mk_zero_left _ hx]; exact SegalGammaOp.map_zero _
  · rcases Fin.eq_zero_or_eq_succ (y : Fin (Y.arity + 1)) with hy | ⟨j, hy⟩
    · rw [segalGammaOp_smash_hom_mk_zero_right _ hy, segalGammaOp_smash_hom_mk_zero_left _ rfl,
        segalGammaOp_smash_hom_mk_zero_left _ hy, segalGammaOp_smash_hom_mk_zero_right _ rfl]
      exact SegalGammaOp.map_zero _
    · rcases Fin.eq_zero_or_eq_succ (z : Fin (Z.arity + 1)) with hz | ⟨m, hz⟩
      · rw [segalGammaOp_smash_hom_mk_zero_right _ hz, segalGammaOp_smash_hom_mk_zero_right _ hz,
          segalGammaOp_smash_hom_mk_zero_right _ rfl]; exact SegalGammaOp.map_zero _
      · have hxy : (segalGammaOpSmashToPointedIso X Y).hom.toFun (Pointed.smash.mk x y) =
            (finProdFinEquiv (i, j)).succ :=
          (segalGammaOp_smash_hom_mk_succ hx hy).trans (SegalGammaOp.smashPair_def i j)
        have hyz : (segalGammaOpSmashToPointedIso Y Z).hom.toFun (Pointed.smash.mk y z) =
            (finProdFinEquiv (j, m)).succ :=
          (segalGammaOp_smash_hom_mk_succ hy hz).trans (SegalGammaOp.smashPair_def j m)
        have hL := congrArg (SegalGammaOp.smashAssociator X Y Z).hom
          (segalGammaOp_smash_hom_mk_succ hxy hz)
        exact hL.trans ((SegalGammaOp.smashAssociator_hom_smashPair X Y Z i j m).trans
          (segalGammaOp_smash_hom_mk_succ hx hyz).symm)

/-- Exact commutative comparison between `optionSmashIso (Fin X.arity) (Fin Y.arity)` and
`segalGammaOpSmashToPointedIso X Y` via `optionFinPointedIso` and `finProdFinEquiv`
(forward morphisms). -/
theorem segalGammaOp_toPointedOption_smashCompat (X Y : SegalGammaOp) :
    ((optionFinPointedIso X.arity).hom ⊗ₘ (optionFinPointedIso Y.arity).hom) ≫
        (segalGammaOpSmashToPointedIso X Y).hom =
      (optionSmashIso (Fin X.arity) (Fin Y.arity)).hom ≫
        optionPointedMap finProdFinEquiv ≫
        (optionFinPointedIso (X.arity * Y.arity)).hom := by
  refine Pointed.tensor_ext fun x y ↦ ?_
  rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.tensorHom_mk,
    Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.Hom.comp_toFun', Function.comp_apply,
    optionSmash_hom_mk']
  cases x with
  | none =>
    exact (segalGammaOp_smash_hom_mk_zero_left _ (optionFinPointedIso_hom_none X.arity)).trans
      (optionFinPointedIso_hom_none (X.arity * Y.arity)).symm
  | some i =>
    cases y with
    | none =>
      exact (segalGammaOp_smash_hom_mk_zero_right _ (optionFinPointedIso_hom_none Y.arity)).trans
        (optionFinPointedIso_hom_none (X.arity * Y.arity)).symm
    | some j =>
      exact (segalGammaOp_smash_hom_mk_succ (optionFinPointedIso_hom_some X.arity i)
        (optionFinPointedIso_hom_some Y.arity j)).trans
        ((SegalGammaOp.smashPair_def i j).trans
          (optionFinPointedIso_hom_some (X.arity * Y.arity) (finProdFinEquiv (i, j))).symm)

/-- Inverse-morphism form of `segalGammaOp_toPointedOption_smashCompat`. -/
theorem segalGammaOp_toPointedOption_smashCompat_inv (X Y : SegalGammaOp) :
    (segalGammaOpSmashToPointedIso X Y).inv ≫
        ((optionFinPointedIso X.arity).inv ⊗ₘ (optionFinPointedIso Y.arity).inv) =
      (optionFinPointedIso (X.arity * Y.arity)).inv ≫
        optionPointedMap finProdFinEquiv.symm ≫
        (optionSmashIso (Fin X.arity) (Fin Y.arity)).inv := by
  apply Pointed.Hom.ext; funext z
  rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.Hom.comp_toFun', Function.comp_apply,
    Pointed.Hom.comp_toFun', Function.comp_apply]
  rcases Fin.eq_zero_or_eq_succ (z : Fin (X.arity * Y.arity + 1)) with hz | ⟨z', hz⟩
  · have hz' : z = (SegalGammaOp.smash X Y).toPointed.point := hz
    rw [hz', Pointed.Hom.map_point, Pointed.Hom.map_point]
    have h0 : (SegalGammaOp.smash X Y).toPointed.point = (0 : Fin (X.arity * Y.arity + 1)) := rfl
    rw [h0, optionFinPointedIso_inv_zero]; rfl
  · rw [show z = z'.succ from hz]
    refine (congrArg _ (segalGammaOpSmashToPointedIso_inv_succ X Y z')).trans ?_
    refine (Pointed.tensorHom_mk _ _ _ _).trans ?_
    rw [optionFinPointedIso_inv_succ, optionFinPointedIso_inv_succ,
      optionFinPointedIso_inv_succ, optionPointedMap_some, optionSmashIso_inv_some]

/-- Isomorphism-level form of `segalGammaOp_toPointedOption_smashCompat`. -/
theorem segalGammaOp_toPointedOption_smashCompat_iso (X Y : SegalGammaOp) :
    (optionFinPointedIso X.arity ⊗ᵢ optionFinPointedIso Y.arity) ≪≫
        segalGammaOpSmashToPointedIso X Y =
      optionSmashIso (Fin X.arity) (Fin Y.arity) ≪≫
        optionPointedIso finProdFinEquiv ≪≫
        optionFinPointedIso (X.arity * Y.arity) :=
  Iso.ext (segalGammaOp_toPointedOption_smashCompat X Y)

/-- Pointwise forward evaluation of `segalGammaOp_toPointedOption_smashCompat`. -/
theorem segalGammaOp_toPointedOption_smashCompat_apply (X Y : SegalGammaOp)
    (x : Option (Fin X.arity)) (y : Option (Fin Y.arity)) :
    (segalGammaOpSmashToPointedIso X Y).hom.toFun
        (Pointed.smash.mk (X := X.toPointed) (Y := Y.toPointed)
          ((optionFinPointedIso X.arity).hom.toFun x)
          ((optionFinPointedIso Y.arity).hom.toFun y)) =
      (optionFinPointedIso (X.arity * Y.arity)).hom.toFun
        ((optionPointedMap finProdFinEquiv).toFun
          ((optionSmashIso (Fin X.arity) (Fin Y.arity)).hom.toFun
            (Pointed.smash.mk (X := optionPointed (Fin X.arity))
              (Y := optionPointed (Fin Y.arity)) x y))) := by
  have h := congrArg (fun f : optionPointed (Fin X.arity) ⊗ optionPointed (Fin Y.arity) ⟶
      (SegalGammaOp.smash X Y).toPointed ↦
        f.toFun (Pointed.smash.mk (X := optionPointed (Fin X.arity))
          (Y := optionPointed (Fin Y.arity)) x y))
    (segalGammaOp_toPointedOption_smashCompat X Y)
  exact (congrArg (segalGammaOpSmashToPointedIso X Y).hom.toFun
    (Pointed.tensorHom_mk (optionFinPointedIso X.arity).hom
      (optionFinPointedIso Y.arity).hom x y)).symm.trans h

/-- Pointwise inverse evaluation of `segalGammaOp_toPointedOption_smashCompat`. -/
theorem segalGammaOp_toPointedOption_smashCompat_inv_apply (X Y : SegalGammaOp)
    (z : Fin (X.arity * Y.arity + 1)) :
    (((optionFinPointedIso X.arity).inv ⊗ₘ (optionFinPointedIso Y.arity).inv).toFun
        ((segalGammaOpSmashToPointedIso X Y).inv.toFun z)) =
      (optionSmashIso (Fin X.arity) (Fin Y.arity)).inv.toFun
        ((optionPointedMap finProdFinEquiv.symm).toFun
          ((optionFinPointedIso (X.arity * Y.arity)).inv.toFun z)) :=
  congrArg (fun f : (SegalGammaOp.smash X Y).toPointed ⟶
      optionPointed (Fin X.arity) ⊗ optionPointed (Fin Y.arity) ↦ f.toFun z)
    (segalGammaOp_toPointedOption_smashCompat_inv X Y)

end SegalGammaMonoidal

/-! ### Section 4: Middle-Four Interchange Coherence -/

section MiddleFourInterchange

/-- Canonical middle-four interchange isomorphism
`(A ⊗ B) ⊗ (C ⊗ D) ≅ (A ⊗ C) ⊗ (B ⊗ D)` in `Pointed.{u}`. -/
def pointedSmashMiddleFour (A B C D : Pointed.{u}) :
    (A ⊗ B) ⊗ (C ⊗ D) ≅ (A ⊗ C) ⊗ (B ⊗ D) where
  hom := MonoidalCategory.tensorμ A B C D
  inv := MonoidalCategory.tensorδ A B C D
  hom_inv_id := MonoidalCategory.tensorμ_tensorδ A B C D
  inv_hom_id := MonoidalCategory.tensorδ_tensorμ A B C D

/-- Definitional characterization of `pointedSmashMiddleFour`. -/
theorem pointedSmashMiddleFour_def (A B C D : Pointed.{u}) :
    pointedSmashMiddleFour A B C D =
      ⟨MonoidalCategory.tensorμ A B C D, MonoidalCategory.tensorδ A B C D,
        MonoidalCategory.tensorμ_tensorδ A B C D,
        MonoidalCategory.tensorδ_tensorμ A B C D⟩ := by
  rfl

/-- Associator-braiding decomposition of `pointedSmashMiddleFour`, matching
`SegalGammaOp.smashMiddleFour_eq_associator_braiding`. -/
theorem pointedSmashMiddleFour_eq_associator_braiding (A B C D : Pointed.{u}) :
    (pointedSmashMiddleFour A B C D).hom =
      (α_ A B (C ⊗ D)).hom ≫ (A ◁ (α_ B C D).inv) ≫
        (A ◁ (β_ B C).hom ▷ D) ≫ (A ◁ (α_ C B D).hom) ≫
        (α_ A C (B ⊗ D)).inv := by
  rfl

/-- Forward evaluation of `pointedSmashMiddleFour` on smash generators. -/
@[simp]
theorem pointedSmashMiddleFour_hom_mk {A B C D : Pointed.{u}}
    (a : A) (b : B) (c : C) (d : D) :
    (pointedSmashMiddleFour A B C D).hom.toFun
        (Pointed.smash.mk (Pointed.smash.mk a b) (Pointed.smash.mk c d)) =
      Pointed.smash.mk (Pointed.smash.mk a c) (Pointed.smash.mk b d) := by
  rw [pointedSmashMiddleFour_eq_associator_braiding]
  simp

/-- Inverse evaluation of `pointedSmashMiddleFour` on smash generators. -/
@[simp]
theorem pointedSmashMiddleFour_inv_mk {A B C D : Pointed.{u}}
    (a : A) (b : B) (c : C) (d : D) :
    (pointedSmashMiddleFour A B C D).inv.toFun
        (Pointed.smash.mk (Pointed.smash.mk a c) (Pointed.smash.mk b d)) =
      Pointed.smash.mk (Pointed.smash.mk a b) (Pointed.smash.mk c d) := by
  rw [pointedSmashMiddleFour_def]
  dsimp only [MonoidalCategory.tensorδ]
  simp

/-- Helper lemma: four-fold smash extensionality for maps out of `(A ⊗ B) ⊗ (C ⊗ D)`. -/
private lemma pointed_tensor_ext₄ {A B C D Z : Pointed.{u}}
    {f g : (A ⊗ B) ⊗ (C ⊗ D) ⟶ Z}
    (h : ∀ (a : A) (b : B) (c : C) (d : D),
      f.toFun (Pointed.smash.mk (Pointed.smash.mk a b) (Pointed.smash.mk c d)) =
        g.toFun (Pointed.smash.mk (Pointed.smash.mk a b) (Pointed.smash.mk c d))) :
    f = g := by
  refine Pointed.tensor_ext fun ab cd ↦ ?_
  induction ab using Pointed.smash.ind with
  | h a b =>
    induction cd using Pointed.smash.ind with
    | h c d => exact h a b c d

/-- Quadrifunctorial naturality of `pointedSmashMiddleFour`. -/
theorem pointedSmashMiddleFour_naturality {A B C D A' B' C' D' : Pointed.{u}}
    (f₁ : A ⟶ A') (f₂ : B ⟶ B') (g₁ : C ⟶ C') (g₂ : D ⟶ D') :
    ((f₁ ⊗ₘ f₂) ⊗ₘ (g₁ ⊗ₘ g₂)) ≫ (pointedSmashMiddleFour A' B' C' D').hom =
      (pointedSmashMiddleFour A B C D).hom ≫ ((f₁ ⊗ₘ g₁) ⊗ₘ (f₂ ⊗ₘ g₂)) :=
  MonoidalCategory.tensorμ_natural f₁ f₂ g₁ g₂

/-- Involution symmetry of `pointedSmashMiddleFour` at the isomorphism level. -/
theorem pointedSmashMiddleFour_symm (A B C D : Pointed.{u}) :
    (pointedSmashMiddleFour A B C D).symm = pointedSmashMiddleFour A C B D := by
  apply Iso.ext
  refine pointed_tensor_ext₄ fun a c b d ↦ ?_
  simp

/-- Involution symmetry of `pointedSmashMiddleFour` at the morphism level. -/
theorem pointedSmashMiddleFour_comp_self (A B C D : Pointed.{u}) :
    (pointedSmashMiddleFour A B C D).hom ≫ (pointedSmashMiddleFour A C B D).hom =
      𝟙 ((A ⊗ B) ⊗ (C ⊗ D)) := by
  rw [← pointedSmashMiddleFour_symm A B C D, Iso.symm_hom, Iso.hom_inv_id]

/-- Left unitor compatibility for `pointedSmashMiddleFour`. -/
theorem pointedSmashMiddleFour_leftUnitor (A B : Pointed.{u}) :
    (pointedSmashMiddleFour (𝟙_ Pointed.{u}) A (𝟙_ Pointed.{u}) B).hom ≫
        ((λ_ (𝟙_ Pointed.{u})).hom ▷ (A ⊗ B)) ≫ (λ_ (A ⊗ B)).hom =
      (λ_ A).hom ⊗ₘ (λ_ B).hom :=
  (MonoidalCategory.leftUnitor_monoidal A B).symm

/-- Right unitor compatibility for `pointedSmashMiddleFour`. -/
theorem pointedSmashMiddleFour_rightUnitor (A B : Pointed.{u}) :
    (pointedSmashMiddleFour A (𝟙_ Pointed.{u}) B (𝟙_ Pointed.{u})).hom ≫
        ((A ⊗ B) ◁ (λ_ (𝟙_ Pointed.{u})).hom) ≫ (ρ_ (A ⊗ B)).hom =
      (ρ_ A).hom ⊗ₘ (ρ_ B).hom :=
  (MonoidalCategory.rightUnitor_monoidal A B).symm

/-- Braiding compatibility for `pointedSmashMiddleFour`. -/
theorem pointedSmashMiddleFour_braiding (A B C D : Pointed.{u}) :
    (pointedSmashMiddleFour A B C D).hom ≫ (β_ (A ⊗ C) (B ⊗ D)).hom =
      ((β_ A B).hom ⊗ₘ (β_ C D).hom) ≫ (pointedSmashMiddleFour B A D C).hom := by
  refine pointed_tensor_ext₄ fun a b c d ↦ ?_
  simp

/-- Associator compatibility for `pointedSmashMiddleFour`. -/
theorem pointedSmashMiddleFour_assoc (A₁ A₂ A₃ B₁ B₂ B₃ : Pointed.{u}) :
    (pointedSmashMiddleFour (A₁ ⊗ A₂) A₃ (B₁ ⊗ B₂) B₃).hom ≫
        ((pointedSmashMiddleFour A₁ A₂ B₁ B₂).hom ▷ (A₃ ⊗ B₃)) ≫
        (α_ (A₁ ⊗ B₁) (A₂ ⊗ B₂) (A₃ ⊗ B₃)).hom =
      ((α_ A₁ A₂ A₃).hom ⊗ₘ (α_ B₁ B₂ B₃).hom) ≫
        (pointedSmashMiddleFour A₁ (A₂ ⊗ A₃) B₁ (B₂ ⊗ B₃)).hom ≫
        ((A₁ ⊗ B₁) ◁ (pointedSmashMiddleFour A₂ A₃ B₂ B₃).hom) :=
  MonoidalCategory.associator_monoidal A₁ A₂ A₃ B₁ B₂ B₃

/-- Compatibility of `pointedSmashMiddleFour` with `optionSmashIso` and
`Equiv.prodProdProdComm`. -/
theorem pointedSmashMiddleFour_optionSmash (α β γ δ : Type u) :
    (pointedSmashMiddleFour (optionPointed α) (optionPointed β)
          (optionPointed γ) (optionPointed δ)).hom ≫
        ((optionSmashIso α γ).hom ⊗ₘ (optionSmashIso β δ).hom) ≫
        (optionSmashIso (α × γ) (β × δ)).hom =
      ((optionSmashIso α β).hom ⊗ₘ (optionSmashIso γ δ).hom) ≫
        (optionSmashIso (α × β) (γ × δ)).hom ≫
        optionPointedMap (Equiv.prodProdProdComm α β γ δ) := by
  refine pointed_tensor_ext₄ fun x y z w ↦ ?_
  rw [Pointed.Hom.comp_toFun', Function.comp_apply, pointedSmashMiddleFour_hom_mk,
    Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.tensorHom_mk,
    Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.tensorHom_mk,
    Pointed.Hom.comp_toFun', Function.comp_apply, optionSmash_hom_mk', optionSmash_hom_mk',
    optionSmash_hom_mk', optionSmash_hom_mk', optionSmash_hom_mk', optionSmash_hom_mk']
  cases x <;> cases y <;> cases z <;> cases w <;> rfl

/-- Exact interchange theorem relating `pointedSmashMiddleFour` on `Pointed` to
`SegalGammaOp.smashMiddleFour` across `segalGammaOpSmashToPointedIso`. -/
theorem segalSmashMiddleFour_pointedSmash_interchange (X₁ X₂ Y₁ Y₂ : SegalGammaOp) :
    ((segalGammaOpSmashToPointedIso X₁ X₂).hom ⊗ₘ
          (segalGammaOpSmashToPointedIso Y₁ Y₂).hom) ≫
        (segalGammaOpSmashToPointedIso (SegalGammaOp.smash X₁ X₂)
          (SegalGammaOp.smash Y₁ Y₂)).hom ≫
        SegalGammaOp.toPointedFunctor.map (SegalGammaOp.smashMiddleFour X₁ X₂ Y₁ Y₂).hom =
      (pointedSmashMiddleFour X₁.toPointed X₂.toPointed Y₁.toPointed Y₂.toPointed).hom ≫
        ((segalGammaOpSmashToPointedIso X₁ Y₁).hom ⊗ₘ
          (segalGammaOpSmashToPointedIso X₂ Y₂).hom) ≫
        (segalGammaOpSmashToPointedIso (SegalGammaOp.smash X₁ Y₁)
          (SegalGammaOp.smash X₂ Y₂)).hom := by
  change ((segalGammaOpSmashToPointedIso X₁ X₂).hom ⊗ₘ
        (segalGammaOpSmashToPointedIso Y₁ Y₂).hom) ≫
      (segalGammaOpSmashToPointedIso (SegalGammaOp.smash X₁ X₂)
        (SegalGammaOp.smash Y₁ Y₂)).hom ≫
      SegalGammaOp.toPointedHomEquiv _ _ (SegalGammaOp.smashMiddleFour X₁ X₂ Y₁ Y₂).hom = _
  refine pointed_tensor_ext₄ fun x₁ x₂ y₁ y₂ ↦ ?_
  rw [Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.tensorHom_mk,
    Pointed.Hom.comp_toFun', Function.comp_apply, SegalGammaOp.toPointedHomEquiv_apply,
    Pointed.Hom.comp_toFun', Function.comp_apply, pointedSmashMiddleFour_hom_mk,
    Pointed.Hom.comp_toFun', Function.comp_apply, Pointed.tensorHom_mk]
  rcases Fin.eq_zero_or_eq_succ (x₁ : Fin (X₁.arity + 1)) with hx₁ | ⟨i₁, hx₁⟩
  · rw [segalGammaOp_smash_hom_mk_zero_left _ hx₁, segalGammaOp_smash_hom_mk_zero_left _ rfl,
      segalGammaOp_smash_hom_mk_zero_left _ hx₁, segalGammaOp_smash_hom_mk_zero_left _ rfl]
    exact SegalGammaOp.map_zero _
  · rcases Fin.eq_zero_or_eq_succ (x₂ : Fin (X₂.arity + 1)) with hx₂ | ⟨i₂, hx₂⟩
    · rw [segalGammaOp_smash_hom_mk_zero_right _ hx₂, segalGammaOp_smash_hom_mk_zero_left _ rfl,
        segalGammaOp_smash_hom_mk_zero_left _ hx₂, segalGammaOp_smash_hom_mk_zero_right _ rfl]
      exact SegalGammaOp.map_zero _
    · rcases Fin.eq_zero_or_eq_succ (y₁ : Fin (Y₁.arity + 1)) with hy₁ | ⟨j₁, hy₁⟩
      · rw [segalGammaOp_smash_hom_mk_zero_left _ hy₁, segalGammaOp_smash_hom_mk_zero_right _ rfl,
          segalGammaOp_smash_hom_mk_zero_right _ hy₁, segalGammaOp_smash_hom_mk_zero_left _ rfl]
        exact SegalGammaOp.map_zero _
      · rcases Fin.eq_zero_or_eq_succ (y₂ : Fin (Y₂.arity + 1)) with hy₂ | ⟨j₂, hy₂⟩
        · rw [segalGammaOp_smash_hom_mk_zero_right _ hy₂,
            segalGammaOp_smash_hom_mk_zero_right _ rfl,
            segalGammaOp_smash_hom_mk_zero_right _ hy₂,
            segalGammaOp_smash_hom_mk_zero_right _ rfl]
          exact SegalGammaOp.map_zero _
        · have hL := congrArg (SegalGammaOp.smashMiddleFour X₁ X₂ Y₁ Y₂).hom
            (segalGammaOp_smash_hom_mk_succ
              ((segalGammaOp_smash_hom_mk_succ hx₁ hx₂).trans (SegalGammaOp.smashPair_def i₁ i₂))
              ((segalGammaOp_smash_hom_mk_succ hy₁ hy₂).trans (SegalGammaOp.smashPair_def j₁ j₂)))
          have hR := segalGammaOp_smash_hom_mk_succ
            ((segalGammaOp_smash_hom_mk_succ hx₁ hy₁).trans (SegalGammaOp.smashPair_def i₁ j₁))
            ((segalGammaOp_smash_hom_mk_succ hx₂ hy₂).trans (SegalGammaOp.smashPair_def i₂ j₂))
          exact hL.trans ((SegalGammaOp.smashMiddleFour_hom_smashPair
            X₁ X₂ Y₁ Y₂ i₁ i₂ j₁ j₂).trans hR.symm)

/-- Inverse-morphism form of `segalSmashMiddleFour_pointedSmash_interchange`. -/
theorem segalSmashMiddleFour_pointedSmash_interchange_inv (X₁ X₂ Y₁ Y₂ : SegalGammaOp) :
    SegalGammaOp.toPointedFunctor.map (SegalGammaOp.smashMiddleFour X₁ X₂ Y₁ Y₂).inv ≫
        (segalGammaOpSmashToPointedIso (SegalGammaOp.smash X₁ X₂)
          (SegalGammaOp.smash Y₁ Y₂)).inv ≫
        ((segalGammaOpSmashToPointedIso X₁ X₂).inv ⊗ₘ
          (segalGammaOpSmashToPointedIso Y₁ Y₂).inv) =
      (segalGammaOpSmashToPointedIso (SegalGammaOp.smash X₁ Y₁)
          (SegalGammaOp.smash X₂ Y₂)).inv ≫
        ((segalGammaOpSmashToPointedIso X₁ Y₁).inv ⊗ₘ
          (segalGammaOpSmashToPointedIso X₂ Y₂).inv) ≫
        (pointedSmashMiddleFour X₁.toPointed X₂.toPointed Y₁.toPointed Y₂.toPointed).inv := by
  let A := (X₁.toPointed ⊗ X₂.toPointed) ⊗ (Y₁.toPointed ⊗ Y₂.toPointed)
  let B := (SegalGammaOp.smash (SegalGammaOp.smash X₁ Y₁) (SegalGammaOp.smash X₂ Y₂)).toPointed
  let L : A ⟶ B := ((segalGammaOpSmashToPointedIso X₁ X₂).hom ⊗ₘ
      (segalGammaOpSmashToPointedIso Y₁ Y₂).hom) ≫
    (segalGammaOpSmashToPointedIso (SegalGammaOp.smash X₁ X₂) (SegalGammaOp.smash Y₁ Y₂)).hom ≫
    SegalGammaOp.toPointedHomEquiv _ _ (SegalGammaOp.smashMiddleFour X₁ X₂ Y₁ Y₂).hom
  let L' : B ⟶ A := SegalGammaOp.toPointedHomEquiv _ _
      (SegalGammaOp.smashMiddleFour X₁ X₂ Y₁ Y₂).inv ≫
    (segalGammaOpSmashToPointedIso (SegalGammaOp.smash X₁ X₂) (SegalGammaOp.smash Y₁ Y₂)).inv ≫
    ((segalGammaOpSmashToPointedIso X₁ X₂).inv ⊗ₘ (segalGammaOpSmashToPointedIso Y₁ Y₂).inv)
  let R : A ⟶ B := (pointedSmashMiddleFour X₁.toPointed X₂.toPointed
      Y₁.toPointed Y₂.toPointed).hom ≫
    ((segalGammaOpSmashToPointedIso X₁ Y₁).hom ⊗ₘ (segalGammaOpSmashToPointedIso X₂ Y₂).hom) ≫
    (segalGammaOpSmashToPointedIso (SegalGammaOp.smash X₁ Y₁) (SegalGammaOp.smash X₂ Y₂)).hom
  let R' : B ⟶ A := (segalGammaOpSmashToPointedIso (SegalGammaOp.smash X₁ Y₁)
      (SegalGammaOp.smash X₂ Y₂)).inv ≫
    ((segalGammaOpSmashToPointedIso X₁ Y₁).inv ⊗ₘ (segalGammaOpSmashToPointedIso X₂ Y₂).inv) ≫
    (pointedSmashMiddleFour X₁.toPointed X₂.toPointed Y₁.toPointed Y₂.toPointed).inv
  change L' = R'
  have h : L = R := segalSmashMiddleFour_pointedSmash_interchange X₁ X₂ Y₁ Y₂
  have hM : SegalGammaOp.toPointedHomEquiv _ _ (SegalGammaOp.smashMiddleFour X₁ X₂ Y₁ Y₂).hom ≫
      SegalGammaOp.toPointedHomEquiv _ _ (SegalGammaOp.smashMiddleFour X₁ X₂ Y₁ Y₂).inv =
      𝟙 _ := by
    apply Pointed.Hom.ext; funext z
    let S := SegalGammaOp.smash (SegalGammaOp.smash X₁ X₂) (SegalGammaOp.smash Y₁ Y₂)
    exact congrArg (fun (φ : S ⟶ S) ↦ φ z)
      (Iso.hom_inv_id (SegalGammaOp.smashMiddleFour X₁ X₂ Y₁ Y₂))
  have hLL' : L ≫ L' = 𝟙 A := by
    dsimp only [L, L']
    rw [Category.assoc, Category.assoc,
      ← Category.assoc (SegalGammaOp.toPointedHomEquiv _ _ _), hM, Category.id_comp,
      ← Category.assoc (segalGammaOpSmashToPointedIso _ _).hom, Iso.hom_inv_id, Category.id_comp,
      tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id]
  have hR'R : R' ≫ R = 𝟙 B := by
    dsimp only [R, R']
    rw [Category.assoc, Category.assoc, ← Category.assoc (pointedSmashMiddleFour _ _ _ _).inv,
      Iso.inv_hom_id, Category.id_comp, ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom,
      Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]
  calc L' = (R' ≫ R) ≫ L' := by rw [hR'R, Category.id_comp]
    _ = R' ≫ (L ≫ L') := by rw [Category.assoc, h]
    _ = R' := by rw [hLL', Category.comp_id]

/-- Generator evaluation of `segalSmashMiddleFour_pointedSmash_interchange`. -/
theorem segalSmashMiddleFour_pointedSmash_interchange_apply (X₁ X₂ Y₁ Y₂ : SegalGammaOp)
    (i₁ : Fin X₁.arity) (i₂ : Fin X₂.arity) (j₁ : Fin Y₁.arity) (j₂ : Fin Y₂.arity) :
    (SegalGammaOp.toPointedFunctor.map (SegalGammaOp.smashMiddleFour X₁ X₂ Y₁ Y₂).hom).toFun
        ((segalGammaOpSmashToPointedIso (SegalGammaOp.smash X₁ X₂)
            (SegalGammaOp.smash Y₁ Y₂)).hom.toFun
          (((segalGammaOpSmashToPointedIso X₁ X₂).hom ⊗ₘ
              (segalGammaOpSmashToPointedIso Y₁ Y₂).hom).toFun
            (Pointed.smash.mk (Pointed.smash.mk (i₁.succ : X₁.toPointed) (i₂.succ : X₂.toPointed))
              (Pointed.smash.mk (j₁.succ : Y₁.toPointed) (j₂.succ : Y₂.toPointed))))) =
      SegalGammaOp.smashPair (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂)) := by
  let x₁ : X₁.toPointed.X := i₁.succ; let x₂ : X₂.toPointed.X := i₂.succ
  let y₁ : Y₁.toPointed.X := j₁.succ; let y₂ : Y₂.toPointed.X := j₂.succ
  let p := Pointed.smash.mk (Pointed.smash.mk x₁ x₂) (Pointed.smash.mk y₁ y₂)
  have h := congrArg (fun f : (X₁.toPointed ⊗ X₂.toPointed) ⊗ (Y₁.toPointed ⊗ Y₂.toPointed) ⟶
      (SegalGammaOp.smash (SegalGammaOp.smash X₁ Y₁) (SegalGammaOp.smash X₂ Y₂)).toPointed ↦
      f.toFun p) (segalSmashMiddleFour_pointedSmash_interchange X₁ X₂ Y₁ Y₂)
  have hL : ((segalGammaOpSmashToPointedIso (SegalGammaOp.smash X₁ X₂)
          (SegalGammaOp.smash Y₁ Y₂)).hom ≫
        SegalGammaOp.toPointedFunctor.map (SegalGammaOp.smashMiddleFour X₁ X₂ Y₁ Y₂).hom).toFun
        (((segalGammaOpSmashToPointedIso X₁ X₂).hom ⊗ₘ
            (segalGammaOpSmashToPointedIso Y₁ Y₂).hom).toFun p) = _ := rfl
  exact hL.symm.trans (h.trans ((congrArg
    (segalGammaOpSmashToPointedIso (SegalGammaOp.smash X₁ Y₁) (SegalGammaOp.smash X₂ Y₂)).hom.toFun
    ((congrArg _ (pointedSmashMiddleFour_hom_mk x₁ x₂ y₁ y₂)).trans
      (Pointed.tensorHom_mk _ _ _ _))).trans (segalGammaOp_smash_hom_mk_succ
    ((segalGammaOpSmashToPointedIso_hom_mk_succ X₁ Y₁ i₁ j₁).trans
      (SegalGammaOp.smashPair_def i₁ j₁))
    ((segalGammaOpSmashToPointedIso_hom_mk_succ X₂ Y₂ i₂ j₂).trans
      (SegalGammaOp.smashPair_def i₂ j₂)))))

end MiddleFourInterchange

/-! ### Section 5: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `SegalGammaOp.mk 2` and `SegalGammaOp.mk 3`. -/
private theorem optionSmash_mk2_mk3_witness :
    (optionFinPointedIso 2).hom.toFun (some (1 : Fin 2)) = (2 : Fin 3) ∧
      (optionFinPointedIso 3).hom.toFun (some (2 : Fin 3)) = (3 : Fin 4) ∧
      (segalGammaOpSmashToPointedIso (SegalGammaOp.mk 2) (SegalGammaOp.mk 3)).hom.toFun
          (Pointed.smash.mk (X := (SegalGammaOp.mk 2).toPointed)
            (Y := (SegalGammaOp.mk 3).toPointed) (2 : Fin 3) (3 : Fin 4)) =
        SegalGammaOp.smashPair (1 : Fin 2) (2 : Fin 3) ∧
      SegalGammaOp.smashPair (1 : Fin 2) (2 : Fin 3) ≠ 0 ∧
      Pointed.smash.mk (X := optionPointed (Fin 2)) (Y := optionPointed (Fin 3))
          (some (0 : Fin 2)) (some (0 : Fin 3)) ≠
        Pointed.smash.mk (X := optionPointed (Fin 2)) (Y := optionPointed (Fin 3))
          (some (1 : Fin 2)) (some (2 : Fin 3)) ∧
      Nontrivial ↥(optionPointed (Fin 2) ⊗ optionPointed (Fin 3)) := by
  have hDistinct :
      Pointed.smash.mk (X := optionPointed (Fin 2)) (Y := optionPointed (Fin 3))
          (some (0 : Fin 2)) (some (0 : Fin 3)) ≠
        Pointed.smash.mk (X := optionPointed (Fin 2)) (Y := optionPointed (Fin 3))
          (some (1 : Fin 2)) (some (2 : Fin 3)) := by
    intro hEq
    apply_fun (optionSmashIso (Fin 2) (Fin 3)).hom.toFun at hEq
    simp only [optionSmashIso_hom_mk_some] at hEq
    exact absurd (congrArg _root_.Prod.fst (Option.some.inj hEq)) (by decide)
  exact ⟨optionFinPointedIso_hom_some 2 1, optionFinPointedIso_hom_some 3 2,
    segalGammaOpSmashToPointedIso_hom_mk_succ (SegalGammaOp.mk 2) (SegalGammaOp.mk 3) 1 2,
    SegalGammaOp.smashPair_ne_zero 1 2, hDistinct, ⟨⟨_, _, hDistinct⟩⟩⟩

/-- Concrete middle-four interchange witness on explicit arities `(2, 3, 4, 5)` and
non-identity sharpness on `optionPointed (Fin 2)`. -/
private theorem segalSmashMiddleFour_mk2_mk3_mk4_mk5_witness :
    (SegalGammaOp.toPointedFunctor.map
          (SegalGammaOp.smashMiddleFour (SegalGammaOp.mk 2) (SegalGammaOp.mk 3)
            (SegalGammaOp.mk 4) (SegalGammaOp.mk 5)).hom).toFun
        ((segalGammaOpSmashToPointedIso (SegalGammaOp.smash (SegalGammaOp.mk 2) (SegalGammaOp.mk 3))
            (SegalGammaOp.smash (SegalGammaOp.mk 4) (SegalGammaOp.mk 5))).hom.toFun
          (((segalGammaOpSmashToPointedIso (SegalGammaOp.mk 2) (SegalGammaOp.mk 3)).hom ⊗ₘ
              (segalGammaOpSmashToPointedIso (SegalGammaOp.mk 4) (SegalGammaOp.mk 5)).hom).toFun
            (Pointed.smash.mk
              (Pointed.smash.mk (X := (SegalGammaOp.mk 2).toPointed)
                (Y := (SegalGammaOp.mk 3).toPointed) (1 : Fin 2).succ (2 : Fin 3).succ)
              (Pointed.smash.mk (X := (SegalGammaOp.mk 4).toPointed)
                (Y := (SegalGammaOp.mk 5).toPointed) (3 : Fin 4).succ (4 : Fin 5).succ)))) =
      SegalGammaOp.smashPair (finProdFinEquiv ((1 : Fin 2), (3 : Fin 4)))
        (finProdFinEquiv ((2 : Fin 3), (4 : Fin 5))) ∧
      SegalGammaOp.smashPair (finProdFinEquiv ((1 : Fin 2), (3 : Fin 4)))
        (finProdFinEquiv ((2 : Fin 3), (4 : Fin 5))) ≠ 0 ∧
      (pointedSmashMiddleFour (optionPointed (Fin 2)) (optionPointed (Fin 2))
        (optionPointed (Fin 2)) (optionPointed (Fin 2))).hom ≠
        𝟙 ((optionPointed (Fin 2) ⊗ optionPointed (Fin 2)) ⊗
          (optionPointed (Fin 2) ⊗ optionPointed (Fin 2))) := by
  refine ⟨segalSmashMiddleFour_pointedSmash_interchange_apply
      (SegalGammaOp.mk 2) (SegalGammaOp.mk 3) (SegalGammaOp.mk 4) (SegalGammaOp.mk 5) 1 2 3 4,
    SegalGammaOp.smashPair_ne_zero _ _, ?_⟩
  intro hEq
  let a0 : (optionPointed (Fin 2)).X := some (0 : Fin 2)
  let a1 : (optionPointed (Fin 2)).X := some (1 : Fin 2)
  let x := Pointed.smash.mk (Pointed.smash.mk a0 a1) (Pointed.smash.mk a0 a0)
  have hx := congrArg (fun f : (optionPointed (Fin 2) ⊗ optionPointed (Fin 2)) ⊗
      (optionPointed (Fin 2) ⊗ optionPointed (Fin 2)) ⟶
      (optionPointed (Fin 2) ⊗ optionPointed (Fin 2)) ⊗
        (optionPointed (Fin 2) ⊗ optionPointed (Fin 2)) ↦ f.toFun x) hEq
  have hx' := (pointedSmashMiddleFour_hom_mk a0 a1 a0 a0).symm.trans hx
  let p := ((optionSmashIso (Fin 2) (Fin 2)).hom ⊗ₘ (optionSmashIso (Fin 2) (Fin 2)).hom) ≫
    (optionSmashIso (Fin 2 × Fin 2) (Fin 2 × Fin 2)).hom
  have hpL : p.toFun (Pointed.smash.mk (Pointed.smash.mk a0 a0) (Pointed.smash.mk a1 a0)) =
      some ((0, 0), (1, 0)) :=
    (congrArg (optionSmashIso (Fin 2 × Fin 2) (Fin 2 × Fin 2)).hom.toFun
      ((Pointed.tensorHom_mk _ _ _ _).trans (congrArg₂ (Pointed.smash.mk
        (X := optionPointed (Fin 2 × Fin 2)) (Y := optionPointed (Fin 2 × Fin 2)))
        (optionSmashIso_hom_mk_some (0 : Fin 2) (0 : Fin 2))
        (optionSmashIso_hom_mk_some (1 : Fin 2) (0 : Fin 2))))).trans
      (optionSmashIso_hom_mk_some (0, 0) (1, 0))
  have hpR : p.toFun x = some ((0, 1), (0, 0)) :=
    (congrArg (optionSmashIso (Fin 2 × Fin 2) (Fin 2 × Fin 2)).hom.toFun
      ((Pointed.tensorHom_mk _ _ _ _).trans (congrArg₂ (Pointed.smash.mk
        (X := optionPointed (Fin 2 × Fin 2)) (Y := optionPointed (Fin 2 × Fin 2)))
        (optionSmashIso_hom_mk_some (0 : Fin 2) (1 : Fin 2))
        (optionSmashIso_hom_mk_some (0 : Fin 2) (0 : Fin 2))))).trans
      (optionSmashIso_hom_mk_some (0, 1) (0, 0))
  have hPair : ((0 : Fin 2), (0 : Fin 2)) = (0, 1) :=
    congrArg _root_.Prod.fst (Option.some.inj (hpL.symm.trans ((congrArg p.toFun hx').trans hpR)))
  exact absurd (congrArg _root_.Prod.snd hPair) (by decide)

/-- Basepoint collapse and arity-0 sharpness witness. -/
private theorem optionSmash_basepoint_collapse_witness :
    Pointed.smash.mk (X := optionPointed (Fin 2)) (Y := optionPointed (Fin 3))
          none (some (2 : Fin 3)) =
        Pointed.smash.mk (X := optionPointed (Fin 2)) (Y := optionPointed (Fin 3))
          (some (1 : Fin 2)) none ∧
      (segalGammaOpSmashToPointedIso (SegalGammaOp.mk 2) (SegalGammaOp.mk 3)).hom.toFun
          (Pointed.smash.mk (X := (SegalGammaOp.mk 2).toPointed)
            (Y := (SegalGammaOp.mk 3).toPointed) (0 : Fin 3) (3 : Fin 4)) = (0 : Fin 7) ∧
      (segalGammaOpSmashToPointedIso (SegalGammaOp.mk 2) (SegalGammaOp.mk 3)).hom.toFun
          (Pointed.smash.mk (X := (SegalGammaOp.mk 2).toPointed)
            (Y := (SegalGammaOp.mk 3).toPointed) (2 : Fin 3) (0 : Fin 4)) = (0 : Fin 7) ∧
      (none : Option (Fin 2)) ≠ some 1 ∧
      (some (2 : Fin 3)) ≠ none ∧
      Subsingleton ↥(optionPointed (Fin 0) ⊗ optionPointed (Fin 3)) ∧
      Nontrivial ↥(optionPointed (Fin 2) ⊗ optionPointed (Fin 3)) := by
  have hSub : Subsingleton ↥(optionPointed (Fin 0) ⊗ optionPointed (Fin 3)) := by
    refine ⟨fun a b ↦ ?_⟩
    induction a using Pointed.smash.ind with
    | h x₁ y₁ =>
      induction b using Pointed.smash.ind with
      | h x₂ y₂ =>
        rcases x₁ with _ | i₁
        · rcases x₂ with _ | i₂
          · exact (Pointed.smash.mk_point_left y₁).trans (Pointed.smash.mk_point_left y₂).symm
          · exact Fin.elim0 i₂
        · exact Fin.elim0 i₁
  exact ⟨(Pointed.smash.mk_point_left (X := optionPointed (Fin 2)) (Y := optionPointed (Fin 3))
      (some (2 : Fin 3))).trans (Pointed.smash.mk_point_right (X := optionPointed (Fin 2))
      (Y := optionPointed (Fin 3)) (some (1 : Fin 2))).symm,
    segalGammaOpSmashToPointedIso_hom_mk_zero_left (SegalGammaOp.mk 2) (SegalGammaOp.mk 3) _,
    segalGammaOpSmashToPointedIso_hom_mk_zero_right (SegalGammaOp.mk 2) (SegalGammaOp.mk 3) _,
    (Option.some_ne_none _).symm, Option.some_ne_none _, hSub,
    optionSmash_mk2_mk3_witness.2.2.2.2.2⟩

end Witnesses

end PaperLib.Data.Option.SegalSmashBridge
