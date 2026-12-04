module

public import Mathlib.CategoryTheory.Functor.Basic

import Mathlib.Data.Fin.Basic

/-!
# Skeletal Category of Pointed Finite Sets

This module develops the skeletal category `CategoryTheory.PointedFinSet` ($\mathrm{Fin}_*$) of
pointed finite sets, its canonical inert projections, unique active maps, permutations,
inert/active predicates, closure and right-cancellation laws, separation witnesses, and universe
lifting functor.

## Main declarations

- `CategoryTheory.PointedFinSet`, `CategoryTheory.PointedFinSet.mkObj`,
  `CategoryTheory.PointedFinSet.Hom`: objects $\langle n \rangle$ and basepoint-preserving maps
  of $\mathrm{Fin}_*$.
- `CategoryTheory.PointedFinSet.inertProj`, `CategoryTheory.PointedFinSet.activeUnique`,
  `CategoryTheory.PointedFinSet.permHom`: canonical inert projections, unique active maps, and
  permutations.
- `CategoryTheory.PointedFinSet.IsInert`, `CategoryTheory.PointedFinSet.IsActive`,
  `CategoryTheory.PointedFinSet.uliftFunctor`: inert and active morphisms, closure and
  right-cancellation laws, separation witnesses, and universe lifting.
-/

public section

universe u v

namespace CategoryTheory

/-- An object $\langle n \rangle = \{*, 1, \dots, n\}$ of the skeletal category $\mathrm{Fin}_*$ of
pointed finite sets in universe `u`, represented by its universe-lifted arity `n : ℕ`. -/
@[ext]
structure PointedFinSet : Type u where
  /-- The number of non-basepoint elements, lifted to universe `u`. -/
  arity : ULift.{u} ℕ

namespace PointedFinSet

/-- The object $\langle n \rangle$ of `PointedFinSet.{u}` with `n` non-basepoint elements. -/
abbrev mkObj (n : ℕ) : PointedFinSet.{u} := ⟨ULift.up n⟩

/-- The object constructor `PointedFinSet.mkObj` is injective. -/
lemma mkObj_injective : Function.Injective (mkObj.{u}) :=
  fun _ _ h ↦ congrArg (fun x ↦ x.arity.down) h

/-- Two objects `mkObj m` and `mkObj n` of `PointedFinSet` are equal iff `m = n`. -/
lemma mkObj_inj {m n : ℕ} : mkObj.{u} m = mkObj.{u} n ↔ m = n :=
  mkObj_injective.eq_iff

/-- A basepoint-preserving map $\langle m \rangle \to \langle n \rangle$ in `PointedFinSet.{u}`,
where `none` is the basepoint $*$ and `some i` is the $i$-th non-basepoint element. -/
@[ext]
structure Hom (m n : PointedFinSet.{u}) : Type u where
  /-- The underlying function on pointed finite sets, lifted to universe `u`. -/
  toFun : ULift.{u} (Option (Fin m.arity.down) → Option (Fin n.arity.down))
  /-- Preservation of the basepoint `none`. -/
  map_none : toFun.down none = none

/-- The skeletal category $\mathrm{Fin}_*$ of pointed finite sets in universe `u`. -/
instance : Category PointedFinSet.{u} where
  Hom := Hom
  id m := ⟨ULift.up id, rfl⟩
  comp f g := ⟨ULift.up (g.toFun.down ∘ f.toFun.down), by simp [f.map_none, g.map_none]⟩

@[simp]
lemma hom_map_none {m n : PointedFinSet.{u}} (f : m ⟶ n) : f.toFun.down none = none :=
  f.map_none

@[simp]
lemma id_apply (m : PointedFinSet.{u}) (x : Option (Fin m.arity.down)) :
    (𝟙 m : m ⟶ m).toFun.down x = x := by rfl

@[simp]
lemma comp_apply {k m n : PointedFinSet.{u}} (f : k ⟶ m) (g : m ⟶ n)
    (x : Option (Fin k.arity.down)) :
    (f ≫ g).toFun.down x = g.toFun.down (f.toFun.down x) := by rfl

/-- The canonical inert projection $\rho^i : \langle n \rangle \to \langle 1 \rangle$ sending
`some i` to `some 0` and all other elements to the basepoint `none`. -/
def inertProj (n : ℕ) (i : Fin n) : mkObj.{u} n ⟶ mkObj.{u} 1 where
  toFun := ULift.up fun
    | some j => if j = i then some 0 else none
    | none => none
  map_none := rfl

/-- Action of `PointedFinSet.inertProj n i` on non-basepoint elements `some j`. -/
lemma inertProj_apply_some (n : ℕ) (i : Fin n) (j : Fin (mkObj.{u} n).arity.down) :
    (inertProj.{u} n i).toFun.down (some j) =
      if j = i then some (0 : Fin (mkObj.{u} 1).arity.down) else none := by rfl

/-- The unique active morphism $\langle n \rangle \to \langle 1 \rangle$ sending every
non-basepoint element to `some 0`. -/
def activeUnique (n : ℕ) : mkObj.{u} n ⟶ mkObj.{u} 1 where
  toFun := ULift.up fun
    | some _ => some 0
    | none => none
  map_none := rfl

/-- Action of `PointedFinSet.activeUnique n` on non-basepoint elements `some i`. -/
lemma activeUnique_apply_some (n : ℕ) (i : Fin (mkObj.{u} n).arity.down) :
    (activeUnique.{u} n).toFun.down (some i) = some (0 : Fin (mkObj.{u} 1).arity.down) := by rfl

/-- The permutation morphism $\langle n \rangle \to \langle n \rangle$ induced by
`σ : Equiv.Perm (Fin n)`. -/
def permHom (n : ℕ) (σ : Equiv.Perm (Fin n)) : mkObj.{u} n ⟶ mkObj.{u} n where
  toFun := ULift.up fun
    | some i => some (σ i)
    | none => none
  map_none := rfl

/-- Action of `PointedFinSet.permHom n σ` on non-basepoint elements `some i`. -/
lemma permHom_apply_some (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin (mkObj.{u} n).arity.down) :
    (permHom.{u} n σ).toFun.down (some i) = some (σ i : Fin (mkObj.{u} n).arity.down) := by rfl

/-- A morphism `α : m ⟶ n` in `PointedFinSet` is *inert* if every non-basepoint element of `n`
has a unique preimage under `α`. -/
def IsInert {m n : PointedFinSet.{u}} (α : m ⟶ n) : Prop :=
  ∀ j : Fin n.arity.down, ∃! i : Fin m.arity.down, α.toFun.down (some i) = some j

lemma isInert_iff {m n : PointedFinSet.{u}} (α : m ⟶ n) :
    IsInert α ↔ ∀ j : Fin n.arity.down, ∃! i : Fin m.arity.down, α.toFun.down (some i) = some j :=
  by rfl

/-- A morphism `α : m ⟶ n` in `PointedFinSet` is *active* if no non-basepoint element of `m` is
sent to the basepoint `none`. -/
def IsActive {m n : PointedFinSet.{u}} (α : m ⟶ n) : Prop :=
  ∀ i : Fin m.arity.down, α.toFun.down (some i) ≠ none

lemma isActive_iff {m n : PointedFinSet.{u}} (α : m ⟶ n) :
    IsActive α ↔ ∀ i : Fin m.arity.down, α.toFun.down (some i) ≠ none := by rfl

@[simp]
lemma isInert_id (m : PointedFinSet.{u}) : IsInert (𝟙 m) :=
  fun j ↦ ⟨j, rfl, fun _ h ↦ Option.some.inj h⟩

@[simp]
lemma isActive_id (m : PointedFinSet.{u}) : IsActive (𝟙 m) :=
  fun _ ↦ Option.some_ne_none _

/-- Inert morphisms in `PointedFinSet` are closed under composition. -/
lemma IsInert.comp {k m n : PointedFinSet.{u}} {α : k ⟶ m} {β : m ⟶ n}
    (hα : IsInert α) (hβ : IsInert β) : IsInert (α ≫ β) := by
  intro l
  obtain ⟨j, hj, hj_uniq⟩ := hβ l
  obtain ⟨i, hi, hi_uniq⟩ := hα j
  refine ⟨i, by simp [hi, hj], fun i' hi' ↦ ?_⟩
  simp only [comp_apply] at hi'
  cases h : α.toFun.down (some i') with
  | none => rw [h, hom_map_none] at hi'; exact nomatch hi'
  | some j' => rw [h] at hi'; exact hi_uniq i' (h.trans (congrArg some (hj_uniq j' hi')))

/-- Active morphisms in `PointedFinSet` are closed under composition. -/
lemma IsActive.comp {k m n : PointedFinSet.{u}} {α : k ⟶ m} {β : m ⟶ n}
    (hα : IsActive α) (hβ : IsActive β) : IsActive (α ≫ β) := by
  intro i
  cases h : α.toFun.down (some i) with
  | none => exact absurd h (hα i)
  | some j => simpa [comp_apply, h] using hβ j

/-- Right cancellation for inert morphisms: if `α` and `α ≫ β` are inert, then `β` is inert. -/
lemma IsInert.of_comp_left {k m n : PointedFinSet.{u}} {α : k ⟶ m} {β : m ⟶ n}
    (hα : IsInert α) (hαβ : IsInert (α ≫ β)) : IsInert β := by
  intro l
  obtain ⟨i, hi, hi_uniq⟩ := hαβ l
  simp only [comp_apply] at hi
  cases h : α.toFun.down (some i) with
  | none => rw [h, hom_map_none] at hi; exact nomatch hi
  | some j =>
    rw [h] at hi
    refine ⟨j, hi, fun j' hj' ↦ ?_⟩
    obtain ⟨i', hi', -⟩ := hα j'
    have hEq : i' = i := hi_uniq i' (by simp [comp_apply, hi', hj'])
    exact Option.some.inj (hi'.symm.trans (hEq ▸ h))

@[simp]
lemma isInert_inertProj (n : ℕ) (i : Fin n) : IsInert (inertProj.{u} n i) := by
  intro j
  obtain rfl : j = 0 := Fin.eq_zero j
  refine ⟨i, by dsimp only; rw [inertProj_apply_some]; simp, fun k hk ↦ ?_⟩
  dsimp only at hk
  rw [inertProj_apply_some] at hk
  split_ifs at hk with hki
  exact hki

@[simp]
lemma isActive_activeUnique (n : ℕ) : IsActive (activeUnique.{u} n) :=
  fun i ↦ by rw [activeUnique_apply_some]; exact Option.some_ne_none _

@[simp]
lemma isInert_permHom (n : ℕ) (σ : Equiv.Perm (Fin n)) : IsInert (permHom.{u} n σ) := by
  intro j
  refine ⟨σ.symm j,
    by dsimp only; rw [permHom_apply_some]; exact congrArg some (σ.apply_symm_apply j),
    fun i hi ↦ ?_⟩
  dsimp only at hi
  rw [permHom_apply_some] at hi
  exact (σ.symm_apply_apply i).symm.trans (congrArg σ.symm (Option.some.inj hi))

@[simp]
lemma isActive_permHom (n : ℕ) (σ : Equiv.Perm (Fin n)) : IsActive (permHom.{u} n σ) :=
  fun i ↦ by rw [permHom_apply_some]; exact Option.some_ne_none _

/-- A morphism `α : m ⟶ mkObj n` is inert if and only if its composite with every canonical inert
projection `inertProj n i` is inert. -/
lemma isInert_iff_forall_comp_inertProj {m : PointedFinSet.{u}} {n : ℕ} (α : m ⟶ mkObj.{u} n) :
    IsInert α ↔ ∀ i : Fin n, IsInert (α ≫ inertProj.{u} n i) := by
  refine ⟨fun hα i ↦ hα.comp (isInert_inertProj n i), fun h i ↦ ?_⟩
  obtain ⟨k, hk, hk_uniq⟩ := h i 0
  have heq : ∀ r : Fin m.arity.down,
      (α ≫ inertProj.{u} n i).toFun.down (some r) = some 0 ↔ α.toFun.down (some r) = some i := by
    intro r
    simp only [comp_apply]
    cases hr : α.toFun.down (some r) with
    | none => rw [hom_map_none]; exact by simp
    | some j =>
      rw [inertProj_apply_some]
      split_ifs with hji <;> simp [hji]
  exact ⟨k, (heq k).1 hk, fun r hr ↦ hk_uniq r ((heq r).2 hr)⟩

/-- Whenever `n ≠ 1`, the inert projection `inertProj n i` is not active. -/
theorem not_isActive_inertProj_of_ne_one {n : ℕ} (hn : n ≠ 1) (i : Fin n) :
    ¬ IsActive (inertProj.{u} n i) := by
  intro hact
  have hge : 2 ≤ n := by have := i.2; omega
  let j : Fin (mkObj.{u} n).arity.down :=
    if i.1 = 0 then ⟨1, by dsimp [mkObj]; omega⟩ else ⟨0, by dsimp [mkObj]; omega⟩
  have hji : j ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [j] at hv
    split_ifs at hv with hi0 <;> simp at hv <;> omega
  have hj := hact j
  rw [inertProj_apply_some] at hj
  simp [hji] at hj

/-- Whenever `n ≠ 1`, the unique active morphism `activeUnique n` is not inert. -/
theorem not_isInert_activeUnique_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    ¬ IsInert (activeUnique.{u} n) := by
  intro hin
  obtain ⟨i, -, hi_uniq⟩ := hin 0
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Fin.elim0 i
  · have hge : 2 ≤ n := by omega
    have h0 : (⟨0, by dsimp [mkObj]; omega⟩ : Fin (mkObj.{u} n).arity.down) = i :=
      hi_uniq _ (activeUnique_apply_some n _)
    have h1 : (⟨1, by dsimp [mkObj]; omega⟩ : Fin (mkObj.{u} n).arity.down) = i :=
      hi_uniq _ (activeUnique_apply_some n _)
    have h01 := congrArg Fin.val (h0.trans h1.symm)
    simp at h01

/-- The universe-lifting functor `PointedFinSet.{u} ⥤ PointedFinSet.{max u v}`. -/
@[expose]
def uliftFunctor : PointedFinSet.{u} ⥤ PointedFinSet.{max u v} where
  obj m := ⟨ULift.up m.arity.down⟩
  map f := ⟨ULift.up f.toFun.down, f.map_none⟩

@[simp]
lemma uliftFunctor_obj_arity (m : PointedFinSet.{u}) :
    (uliftFunctor.{u, v}.obj m).arity = ULift.up m.arity.down := by rfl

@[simp]
lemma uliftFunctor_map_toFun {m n : PointedFinSet.{u}} (f : m ⟶ n) :
    (uliftFunctor.{u, v}.map f).toFun = ULift.up f.toFun.down := by rfl

end PointedFinSet

end CategoryTheory

