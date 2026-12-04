module

public import PaperLib.AlgebraicTopology.SimplicialObject.Decalage
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal

import PaperLib.AlgebraicTopology.SimplexCategory.ActiveInert
import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Grothendieck–Segal Objects, Two-Segal Path Spaces, and the Décalage Criterion

This module develops Grothendieck–Segal (`1`-Segal) and path-space `2`-Segal simplicial objects in
an arbitrary category `C` with no ambient limit or pullback assumptions:

1. **Front-back inert squares (`IsSegal`, `IsTwoSegal`)**: `frontSubintervalMap` and
   `backSubintervalMap` form the commutative `(p, q)` Segal square `segalCommSq` over
   `finalVertexMap` and `initialVertexMap` (`X.δ 2, X.δ 0` over `X.δ 0, X.δ 1` at `(1, 1)`),
   defining `IsSegal` and, via `decalage` and `finalDecalage`, `IsTwoSegal`.
2. **One-step criteria, symmetries, canonical examples, and `SSet`**: `(0, q)` and `(p, 0)` squares
   are pullbacks, reducing `IsSegal` to `(p + 1, 1)` or `(1, q + 1)` squares; `IsSegal` and
   `IsTwoSegal` respect isomorphisms and `opFunctor`; constant objects and Čech nerves are
   `1`-Segal; in `SSet`, `IsSegal` matches `IsStrictSegal` and spine bijectivity, making `nerve D`
   `1`-Segal and pointwise `2`-coskeletal.
3. **Décalage criterion and strict separation in `SSet`**: `X` is `1`-Segal iff `(decalage C).obj X`
   (or `(finalDecalage C).obj X`) is `1`-Segal and the `(1, 1)` square of `X` is a pullback
   (`isSegal_tfae`, `IsSegal.isTwoSegal`), while `Δ[2]`, `Λ[2, 1]`, and `∂Δ[3]` strictly separate
   `1`-Segal and `2`-Segal simplicial sets.

## Main declarations

* `CategoryTheory.SimplicialObject.frontSubintervalMap`, `backSubintervalMap`, `initialVertexMap`,
  `finalVertexMap`, `segalCommSq`, `isPullback_segal_one_one_iff`, `IsSegal`, `IsTwoSegal`,
  `isPullback_segal_zero_left`, `isPullback_segal_zero_right`,
  `isSegal_iff_forall_isPullback_succ_one`, `isSegal_iff_forall_isPullback_one_succ`,
  `IsSegal.of_iso`, `isSegal_opFunctor_obj_iff`, `IsTwoSegal.of_iso`,
  `isTwoSegal_opFunctor_obj_iff`, `isSegal_const`, `isSegal_cechNerve`,
  `isSegal_cechNerveTerminalFrom`, `isSegal_iff_decalage`, `isSegal_iff_finalDecalage`,
  `isSegal_tfae`, `IsSegal.isTwoSegal`
* `SSet.isSegal_iff_isStrictSegal`, `SSet.isSegal_iff_forall_bijective_spine`,
  `CategoryTheory.Nerve.instIsSegal`, `CategoryTheory.Nerve.isPointwiseRightKanExtensionTwo`,
  `SSet.isTwoSegal_and_not_isSegal_horn_two_one`, `SSet.not_isTwoSegal_boundary_three`
-/

public section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

namespace SimplexCategory

private lemma isIso_subinterval_zero_add (q : ℕ) : IsIso (subinterval (n := 0 + q) 0 q le_rfl) := by
  have : IsActive (subinterval (n := 0 + q) 0 q le_rfl) := ⟨rfl, by ext; simp⟩
  exact isIso_of_isActive_of_isInert _

private lemma subinterval_comp_eqToHom {n n' : ℕ} (j l : ℕ) (hjl : j + l ≤ n) (hn : n = n') :
    (subinterval j l hjl : ⦋l⦌ ⟶ ⦋n⦌) ≫ CategoryTheory.eqToHom (congrArg SimplexCategory.mk hn) =
      subinterval j l (hn ▸ hjl) := by subst hn; exact Category.comp_id _

private lemma joinInitialVertex_map_subinterval_zero {n p : ℕ} (hp : 0 + p ≤ n) :
    joinInitialVertex.map (subinterval (n := n) 0 p hp) =
      subinterval (n := n + 1) 0 (p + 1) (by omega) := by
  ext k : 3; cases k using Fin.cases with
  | zero => rfl
  | succ i =>
    let i' : Fin (p + 1) := i
    change Fin.succ ((subinterval (n := n) 0 p hp).toOrderHom i') =
      (subinterval (n := n + 1) 0 (p + 1) (by omega)).toOrderHom i'.succ
    rw [Fin.ext_iff, Fin.val_succ, val_subinterval_toOrderHom_apply,
      val_subinterval_toOrderHom_apply, Fin.val_succ]

private lemma δ_zero_comp_joinInitialVertex_map_subinterval {n p q : ℕ} (hpq : p + q ≤ n) :
    δ 0 ≫ joinInitialVertex.map (subinterval (n := n) p q hpq) =
      subinterval (n := n + 1) (p + 1) q (by omega) := by
  let f : ⦋q⦌ ⟶ ⦋n⦌ := subinterval (n := n) p q hpq
  have hnat : (δ 0 : ⦋q⦌ ⟶ ⦋q + 1⦌) ≫ joinInitialVertex.map f = f ≫ (δ 0 : ⦋n⦌ ⟶ ⦋n + 1⦌) := by
    rw [← joinInitialVertexInr_mk q, ← joinInitialVertexInr_mk n]
    exact joinInitialVertexInr_comp_joinInitialVertex_map f
  exact hnat.trans (subinterval_comp_δ_of_le (0 : Fin (n + 2)) (Nat.zero_le p) hpq)

private lemma joinInitialVertex_map_subinterval_last_zero (p : ℕ) :
    joinInitialVertex.map (subinterval (n := p) p 0 le_rfl) =
      mkOfLe 0 (Fin.last (p + 1)) (Fin.zero_le _) := by
  ext k : 3; fin_cases k
  · rfl
  · change Fin.succ ((subinterval (n := p) p 0 le_rfl).toOrderHom 0) = Fin.last (p + 1)
    rw [Fin.ext_iff, Fin.val_succ, val_subinterval_toOrderHom_apply]; simp

private lemma joinVertex_map_subinterval_back (p q : ℕ) :
    joinVertex.map (subinterval (n := p + q) p q le_rfl) =
      subinterval (n := (p + q) + 1) p (q + 1) le_rfl := by
  let f : ⦋q⦌ ⟶ ⦋p + q⦌ := subinterval (n := p + q) p q le_rfl
  ext k : 3; let k' : Fin ((q + 1) + 1) := k
  change (joinVertex.map f).toOrderHom k' =
    (subinterval (n := (p + q) + 1) p (q + 1) le_rfl).toOrderHom k'
  cases k' using Fin.lastCases with
  | last =>
    exact (joinVertex_map_last f).trans (Fin.ext (by
      change p + q + 1 = ((subinterval p (q + 1) le_rfl).toOrderHom (Fin.last (q + 1)) : ℕ)
      rw [val_subinterval_toOrderHom_apply]; simp; omega))
  | cast i =>
    exact (joinVertex_map_castSucc f i).trans (Fin.ext (by
      change ((subinterval p q le_rfl).toOrderHom i : ℕ) = _
      rw [val_subinterval_toOrderHom_apply, val_subinterval_toOrderHom_apply, Fin.val_castSucc]))

private lemma joinVertex_map_subinterval_zero_zero (q : ℕ) :
    joinVertex.map (subinterval (n := q) 0 0 (Nat.zero_le q)) =
      mkOfLe 0 (Fin.last (q + 1)) (Fin.zero_le _) := by
  let f : ⦋0⦌ ⟶ ⦋q⦌ := subinterval (n := q) 0 0 (Nat.zero_le q)
  ext k : 3; fin_cases k
  exacts [(joinVertex_map_castSucc f 0).trans rfl, (joinVertex_map_last f).trans rfl]

end SimplexCategory

namespace CategoryTheory.SimplicialObject

open SimplexCategory
open _root_.SimplicialObject (opFunctor opObjIso opFunctor_obj_map opFunctorCompOpFunctorIso)

section Defs

variable {C : Type u} [Category.{v} C]

/-- Front contiguous subinterval restriction `X _⦋p + q⦌ ⟶ X _⦋p⦌` (`i ↦ i`). -/
def frontSubintervalMap (X : SimplicialObject C) (p q : ℕ) : X _⦋p + q⦌ ⟶ X _⦋p⦌ :=
  X.map (SimplexCategory.subinterval 0 p (by omega)).op

/-- Unfolded definition of `frontSubintervalMap` via `SimplexCategory.subinterval`. -/
theorem frontSubintervalMap_def (X : SimplicialObject C) (p q : ℕ) :
    X.frontSubintervalMap p q = X.map (SimplexCategory.subinterval 0 p (by omega)).op := (rfl)

/-- Back contiguous subinterval restriction `X _⦋p + q⦌ ⟶ X _⦋q⦌` (`j ↦ p + j`). -/
def backSubintervalMap (X : SimplicialObject C) (p q : ℕ) : X _⦋p + q⦌ ⟶ X _⦋q⦌ :=
  X.map (SimplexCategory.subinterval p q le_rfl).op

/-- Unfolded definition of `backSubintervalMap` via `SimplexCategory.subinterval`. -/
theorem backSubintervalMap_def (X : SimplicialObject C) (p q : ℕ) :
    X.backSubintervalMap p q = X.map (SimplexCategory.subinterval p q le_rfl).op := (rfl)

/-- Initial-vertex restriction `X _⦋q⦌ ⟶ X _⦋0⦌` (`0 ↦ 0`). -/
def initialVertexMap (X : SimplicialObject C) (q : ℕ) : X _⦋q⦌ ⟶ X _⦋0⦌ :=
  X.map (SimplexCategory.subinterval 0 0 (Nat.zero_le q)).op

/-- Unfolded definition of `initialVertexMap` via `SimplexCategory.subinterval`. -/
theorem initialVertexMap_def (X : SimplicialObject C) (q : ℕ) :
    X.initialVertexMap q = X.map (SimplexCategory.subinterval 0 0 (Nat.zero_le q)).op := (rfl)

/-- Final-vertex restriction `X _⦋p⦌ ⟶ X _⦋0⦌` (`0 ↦ p`). -/
def finalVertexMap (X : SimplicialObject C) (p : ℕ) : X _⦋p⦌ ⟶ X _⦋0⦌ :=
  X.map (SimplexCategory.subinterval p 0 le_rfl).op

/-- Unfolded definition of `finalVertexMap` via `SimplexCategory.subinterval`. -/
theorem finalVertexMap_def (X : SimplicialObject C) (p : ℕ) :
    X.finalVertexMap p = X.map (SimplexCategory.subinterval p 0 le_rfl).op := (rfl)

/-- At `q = 0`, `X.backSubintervalMap p 0` coincides with `X.finalVertexMap p`. -/
theorem backSubintervalMap_zero_right (X : SimplicialObject C) (p : ℕ) :
    X.backSubintervalMap p 0 = X.finalVertexMap p := (rfl)

private lemma map_subinterval_comp (X : SimplicialObject C) (n m i l j j' : ℕ)
    (h : i + l ≤ m) (h' : j + m ≤ n) (hj' : j + i = j') :
    (X.map (SimplexCategory.subinterval j m h').op : X _⦋n⦌ ⟶ X _⦋m⦌) ≫
        (X.map (SimplexCategory.subinterval i l h).op : X _⦋m⦌ ⟶ X _⦋l⦌) =
      X.map (SimplexCategory.subinterval j' l (by omega)).op :=
  (X.map_comp _ _).symm.trans (congrArg (fun g : ⦋l⦌ ⟶ ⦋n⦌ ↦ (X.map g.op : X _⦋n⦌ ⟶ X _⦋l⦌))
    (TauCeti.SimplexCategory.subinterval_comp_subinterval i l j j' h h' hj'))

/-- At `q = 0`, `X.frontSubintervalMap p 0` is the identity on `X _⦋p⦌`. -/
@[simp, grind =] theorem frontSubintervalMap_zero_right (X : SimplicialObject C) (p : ℕ) :
    X.frontSubintervalMap p 0 = 𝟙 (X _⦋p⦌) :=
  (congrArg (fun g : ⦋p⦌ ⟶ ⦋p⦌ ↦ (X.map g.op : X _⦋p⦌ ⟶ X _⦋p⦌))
    (TauCeti.SimplexCategory.subinterval_zero_eq_id _)).trans (X.map_id (op ⦋p⦌))

/-- In degree `0`, `X.initialVertexMap 0` is the identity on `X _⦋0⦌`. -/
@[simp, grind =] theorem initialVertexMap_zero (X : SimplicialObject C) :
    X.initialVertexMap 0 = 𝟙 (X _⦋0⦌) := frontSubintervalMap_zero_right X 0

/-- In degree `0`, `X.finalVertexMap 0` is the identity on `X _⦋0⦌`. -/
@[simp, grind =] theorem finalVertexMap_zero (X : SimplicialObject C) :
    X.finalVertexMap 0 = 𝟙 (X _⦋0⦌) := frontSubintervalMap_zero_right X 0

/-- At `(1, 1)`, `X.frontSubintervalMap 1 1` is the face map `X.δ 2`. -/
@[simp, grind =] theorem frontSubintervalMap_one_one (X : SimplicialObject C) :
    X.frontSubintervalMap 1 1 = X.δ 2 :=
  congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ ↦ (X.map g.op : X _⦋2⦌ ⟶ X _⦋1⦌)) (by ext i : 3; fin_cases i <;> rfl)

/-- At `(1, 1)`, `X.backSubintervalMap 1 1` is the face map `X.δ 0`. -/
@[simp, grind =] theorem backSubintervalMap_one_one (X : SimplicialObject C) :
    X.backSubintervalMap 1 1 = X.δ 0 :=
  congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ ↦ (X.map g.op : X _⦋2⦌ ⟶ X _⦋1⦌)) (by ext i : 3; fin_cases i <;> rfl)

/-- In degree `1`, `X.finalVertexMap 1` is the face map `X.δ 0`. -/
@[simp, grind =] theorem finalVertexMap_one (X : SimplicialObject C) :
    X.finalVertexMap 1 = X.δ 0 :=
  congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ ↦ (X.map g.op : X _⦋1⦌ ⟶ X _⦋0⦌)) (Hom.ext_zero_left _ _ rfl)

/-- In degree `1`, `X.initialVertexMap 1` is the face map `X.δ 1`. -/
@[simp, grind =] theorem initialVertexMap_one (X : SimplicialObject C) :
    X.initialVertexMap 1 = X.δ 1 :=
  congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ ↦ (X.map g.op : X _⦋1⦌ ⟶ X _⦋0⦌)) (Hom.ext_zero_left _ _ rfl)

/-- Naturality of `frontSubintervalMap` with respect to morphisms of simplicial objects. -/
@[reassoc (attr := simp)] theorem app_comp_frontSubintervalMap {X Y : SimplicialObject C}
    (φ : X ⟶ Y) (p q : ℕ) :
    φ.app (op ⦋p + q⦌) ≫ Y.frontSubintervalMap p q = X.frontSubintervalMap p q ≫ φ.app (op ⦋p⦌) :=
  (φ.naturality _).symm

/-- Naturality of `backSubintervalMap` with respect to morphisms of simplicial objects. -/
@[reassoc (attr := simp)] theorem app_comp_backSubintervalMap {X Y : SimplicialObject C}
    (φ : X ⟶ Y) (p q : ℕ) :
    φ.app (op ⦋p + q⦌) ≫ Y.backSubintervalMap p q = X.backSubintervalMap p q ≫ φ.app (op ⦋q⦌) :=
  (φ.naturality _).symm

/-- Naturality of `initialVertexMap` with respect to morphisms of simplicial objects. -/
@[reassoc (attr := simp)] theorem app_comp_initialVertexMap {X Y : SimplicialObject C}
    (φ : X ⟶ Y) (q : ℕ) :
    φ.app (op ⦋q⦌) ≫ Y.initialVertexMap q = X.initialVertexMap q ≫ φ.app (op ⦋0⦌) :=
  (φ.naturality _).symm

/-- Naturality of `finalVertexMap` with respect to morphisms of simplicial objects. -/
@[reassoc (attr := simp)] theorem app_comp_finalVertexMap {X Y : SimplicialObject C}
    (φ : X ⟶ Y) (p : ℕ) :
    φ.app (op ⦋p⦌) ≫ Y.finalVertexMap p = X.finalVertexMap p ≫ φ.app (op ⦋0⦌) :=
  (φ.naturality _).symm

/-- For every `p, q : ℕ`, the `(p, q)` front-back inert square (Segal square) of `X` commutes. -/
theorem segalCommSq (X : SimplicialObject C) (p q : ℕ) :
    CommSq (X.frontSubintervalMap p q) (X.backSubintervalMap p q)
      (X.finalVertexMap p) (X.initialVertexMap q) where
  w := (map_subinterval_comp X (p + q) p p 0 0 p le_rfl (by omega) (Nat.zero_add p)).trans
    (map_subinterval_comp X (p + q) q 0 0 p p (Nat.zero_le q) le_rfl (Nat.add_zero p)).symm

/-- At `(p, q) = (1, 1)`, the Segal pullback condition on `X` coincides with the pullback condition
for `X.δ 2, X.δ 0 : X _⦋2⦌ ⟶ X _⦋1⦌` over `X.δ 0, X.δ 1 : X _⦋1⦌ ⟶ X _⦋0⦌`. -/
theorem isPullback_segal_one_one_iff (X : SimplicialObject C) :
    IsPullback (X.frontSubintervalMap 1 1) (X.backSubintervalMap 1 1)
        (X.finalVertexMap 1) (X.initialVertexMap 1) ↔
      IsPullback (X.δ (n := 1) 2) (X.δ 0) (X.δ 0) (X.δ 1) := by simp

/-- A simplicial object `X` in `C` is *`1`-Segal* (or *Grothendieck–Segal*) if for all `p, q : ℕ`,
its `(p, q)` front-back inert square is a pullback square in `C`. -/
class IsSegal (X : SimplicialObject C) : Prop where
  /-- Every `(p, q)` front-back inert square of `X` is a pullback square in `C`. -/
  isPullback (p q : ℕ) : IsPullback (X.frontSubintervalMap p q) (X.backSubintervalMap p q)
    (X.finalVertexMap p) (X.initialVertexMap q)

/-- Characterization of `X.IsSegal` as the pullback condition on all `(p, q)` Segal squares. -/
@[simp, grind =] theorem isSegal_iff (X : SimplicialObject C) :
    X.IsSegal ↔ ∀ p q : ℕ, IsPullback (X.frontSubintervalMap p q) (X.backSubintervalMap p q)
      (X.finalVertexMap p) (X.initialVertexMap q) := ⟨fun h ↦ h.isPullback, fun h ↦ ⟨h⟩⟩

/-- The `(1, 1)` face square `X.δ 2, X.δ 0` over `X.δ 0, X.δ 1` of a `1`-Segal `X` is a pullback. -/
theorem IsSegal.isPullback_one_one (X : SimplicialObject C) [X.IsSegal] :
    IsPullback (X.δ (n := 1) 2) (X.δ 0) (X.δ 0) (X.δ 1) :=
  (isPullback_segal_one_one_iff X).mp (IsSegal.isPullback (X := X) 1 1)

/-- A simplicial object `X` in `C` is *path-space `2`-Segal* (or *`2`-Segal*) if both
`(decalage C).obj X` and `(finalDecalage C).obj X` are `1`-Segal. -/
class IsTwoSegal (X : SimplicialObject C) : Prop where
  /-- The initial décalage `(decalage C).obj X` is `1`-Segal. -/
  decalage : ((SimplicialObject.decalage C).obj X).IsSegal
  /-- The final décalage `(finalDecalage C).obj X` is `1`-Segal. -/
  finalDecalage : ((SimplicialObject.finalDecalage C).obj X).IsSegal

attribute [instance] IsTwoSegal.decalage IsTwoSegal.finalDecalage

/-- Characterization of `X.IsTwoSegal` via `1`-Segality of both initial and final décalages. -/
@[simp, grind =] theorem isTwoSegal_iff (X : SimplicialObject C) :
    X.IsTwoSegal ↔ ((decalage C).obj X).IsSegal ∧ ((finalDecalage C).obj X).IsSegal :=
  ⟨fun h ↦ ⟨h.decalage, h.finalDecalage⟩, fun ⟨h₀, h₁⟩ ↦ ⟨h₀, h₁⟩⟩

end Defs

section OneStepAndExamples

variable {C : Type u} [Category.{v} C]

/-- For every simplicial object `X` and `q : ℕ`, the `(0, q)` Segal square of `X` is a pullback. -/
theorem isPullback_segal_zero_left (X : SimplicialObject C) (q : ℕ) :
    IsPullback (X.frontSubintervalMap 0 q) (X.backSubintervalMap 0 q)
      (X.finalVertexMap 0) (X.initialVertexMap q) := by
  have : IsIso (SimplexCategory.subinterval (n := 0 + q) 0 q le_rfl) := isIso_subinterval_zero_add q
  have : IsIso (X.backSubintervalMap 0 q) := by rw [backSubintervalMap_def]; infer_instance
  have : IsIso (X.finalVertexMap 0) := by rw [finalVertexMap_zero]; infer_instance
  exact IsPullback.of_vert_isIso (X.segalCommSq 0 q)

/-- For every simplicial object `X` and `p : ℕ`, the `(p, 0)` Segal square of `X` is a pullback. -/
theorem isPullback_segal_zero_right (X : SimplicialObject C) (p : ℕ) :
    IsPullback (X.frontSubintervalMap p 0) (X.backSubintervalMap p 0)
      (X.finalVertexMap p) (X.initialVertexMap 0) := by
  have : IsIso (X.frontSubintervalMap p 0) := by rw [frontSubintervalMap_zero_right]; infer_instance
  have : IsIso (X.initialVertexMap 0) := by rw [initialVertexMap_zero]; infer_instance
  exact IsPullback.of_horiz_isIso (X.segalCommSq p 0)

/-- Right one-step criterion: `X` is `1`-Segal iff every `(p, 1)` Segal square is a pullback. -/
theorem isSegal_iff_forall_isPullback_one_right (X : SimplicialObject C) :
    X.IsSegal ↔ ∀ p : ℕ, IsPullback (X.frontSubintervalMap p 1) (X.backSubintervalMap p 1)
      (X.finalVertexMap p) (X.initialVertexMap 1) := by
  refine ⟨fun h p ↦ h.isPullback p 1, fun h1 ↦ ⟨fun p q ↦ ?_⟩⟩
  induction q generalizing p with
  | zero => exact isPullback_segal_zero_right X p
  | succ q ih =>
    have houter : IsPullback (X.frontSubintervalMap (p + q) 1)
        (X.backSubintervalMap p (q + 1) ≫ X.backSubintervalMap q 1)
        (X.backSubintervalMap p q ≫ X.finalVertexMap q) (X.initialVertexMap 1) := by
      rw [show X.backSubintervalMap p (q + 1) ≫ X.backSubintervalMap q 1 =
          X.backSubintervalMap (p + q) 1 from
            map_subinterval_comp X (p + q + 1) (q + 1) q 1 p (p + q) le_rfl le_rfl rfl,
        show X.backSubintervalMap p q ≫ X.finalVertexMap q = X.finalVertexMap (p + q) from
          map_subinterval_comp X (p + q) q q 0 p (p + q) le_rfl le_rfl rfl]
      exact h1 (p + q)
    have htop_comm : X.frontSubintervalMap (p + q) 1 ≫ X.backSubintervalMap p q =
        X.backSubintervalMap p (q + 1) ≫ X.frontSubintervalMap q 1 :=
      (map_subinterval_comp X (p + q + 1) (p + q) p q 0 p le_rfl (by omega) (Nat.zero_add p)).trans
        (map_subinterval_comp X (p + q + 1) (q + 1) 0 q p p (by omega) le_rfl
          (Nat.add_zero p)).symm
    have hpasted := (houter.of_bot htop_comm (h1 q)).paste_horiz (ih p)
    rwa [show X.frontSubintervalMap (p + q) 1 ≫ X.frontSubintervalMap p q =
        X.frontSubintervalMap p (q + 1) from
          map_subinterval_comp X (p + q + 1) (p + q) 0 p 0 0 (by omega) (by omega) rfl,
      show X.frontSubintervalMap q 1 ≫ X.initialVertexMap q = X.initialVertexMap (q + 1) from
        map_subinterval_comp X (q + 1) q 0 0 0 0 (Nat.zero_le q) (by omega) rfl] at hpasted

/-- Sharp right one-step criterion: `X` is `1`-Segal iff every `(p + 1, 1)` square is a pullback. -/
theorem isSegal_iff_forall_isPullback_succ_one (X : SimplicialObject C) :
    X.IsSegal ↔ ∀ p : ℕ, IsPullback (X.frontSubintervalMap (p + 1) 1)
      (X.backSubintervalMap (p + 1) 1) (X.finalVertexMap (p + 1)) (X.initialVertexMap 1) := by
  rw [isSegal_iff_forall_isPullback_one_right]
  exact ⟨fun h p ↦ h (p + 1), fun h p ↦ by cases p with
    | zero => exact isPullback_segal_zero_left X 1
    | succ p => exact h p⟩

/-- `IsSegal` is preserved across isomorphisms of simplicial objects. -/
theorem IsSegal.of_iso {X Y : SimplicialObject C} [X.IsSegal] (e : X ≅ Y) : Y.IsSegal where
  isPullback p q := (IsSegal.isPullback (X := X) p q).of_iso
    (e.app (op ⦋p + q⦌)) (e.app (op ⦋p⦌)) (e.app (op ⦋q⦌)) (e.app (op ⦋0⦌))
    (app_comp_frontSubintervalMap e.hom p q).symm (app_comp_backSubintervalMap e.hom p q).symm
    (app_comp_finalVertexMap e.hom p).symm (app_comp_initialVertexMap e.hom q).symm

/-- Isomorphic simplicial objects satisfy `IsSegal` simultaneously. -/
theorem isSegal_iff_of_iso {X Y : SimplicialObject C} (e : X ≅ Y) : X.IsSegal ↔ Y.IsSegal :=
  ⟨fun _ ↦ IsSegal.of_iso e, fun _ ↦ IsSegal.of_iso e.symm⟩

private lemma opFunctor_obj_map_subinterval (X : SimplicialObject C) {n n' : ℕ} (j l j' : ℕ)
    (hjl : j + l ≤ n) (hn : n' = n) (hj' : n - (j + l) = j') :
    ((opFunctor.obj X).map (SimplexCategory.subinterval j l hjl).op :
        (opFunctor.obj X) _⦋n⦌ ⟶ (opFunctor.obj X) _⦋l⦌) ≫ opObjIso.hom =
      opObjIso.hom ≫ X.map (CategoryTheory.eqToHom (congrArg SimplexCategory.mk hn)).op ≫
        (X.map (SimplexCategory.subinterval j' l (by omega)).op : X _⦋n'⦌ ⟶ X _⦋l⦌) := by
  subst hn
  have hsub := (rev_map_subinterval j l hjl).trans ((subinterval_eq_iff _ (by omega)).mpr hj')
  rw [opFunctor_obj_map, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    eqToHom_refl, op_id, X.map_id, Category.id_comp]
  exact congrArg (fun g : ⦋l⦌ ⟶ ⦋n'⦌ ↦ opObjIso.hom ≫ (X.map g.op : X _⦋n'⦌ ⟶ X _⦋l⦌)) hsub

/-- Orientation reversal transposes the `(p, q)` Segal square of `opFunctor.obj X` onto the `(q, p)`
Segal square of `X`. -/
theorem isPullback_segal_opFunctor_obj_iff (X : SimplicialObject C) (p q : ℕ) :
    IsPullback ((opFunctor.obj X).frontSubintervalMap p q)
        ((opFunctor.obj X).backSubintervalMap p q) ((opFunctor.obj X).finalVertexMap p)
        ((opFunctor.obj X).initialVertexMap q) ↔
      IsPullback (X.frontSubintervalMap q p) (X.backSubintervalMap q p)
        (X.finalVertexMap q) (X.initialVertexMap p) := by
  let hn : q + p = p + q := Nat.add_comm q p
  let u : ⦋q + p⦌ ≅ ⦋p + q⦌ := CategoryTheory.eqToIso (congrArg SimplexCategory.mk hn)
  let e₁ : (opFunctor.obj X) _⦋p + q⦌ ≅ X _⦋q + p⦌ := opObjIso ≪≫ X.mapIso u.op
  have hfst : (opFunctor.obj X).frontSubintervalMap p q ≫ opObjIso.hom =
      e₁.hom ≫ X.backSubintervalMap q p := by
    simpa [e₁, u, frontSubintervalMap_def, backSubintervalMap_def, Category.assoc] using
      opFunctor_obj_map_subinterval X 0 p q (by omega) hn (by omega)
  have hsnd : (opFunctor.obj X).backSubintervalMap p q ≫ opObjIso.hom =
      e₁.hom ≫ X.frontSubintervalMap q p := by
    simpa [e₁, u, backSubintervalMap_def, frontSubintervalMap_def, Category.assoc] using
      opFunctor_obj_map_subinterval X p q 0 le_rfl hn (by omega)
  have hf : (opFunctor.obj X).finalVertexMap p ≫ opObjIso.hom =
      opObjIso.hom ≫ X.initialVertexMap p := by
    simpa [finalVertexMap_def, initialVertexMap_def] using
      opFunctor_obj_map_subinterval X p 0 0 le_rfl rfl (by omega)
  have hg : (opFunctor.obj X).initialVertexMap q ≫ opObjIso.hom =
      opObjIso.hom ≫ X.finalVertexMap q := by
    simpa [initialVertexMap_def, finalVertexMap_def] using
      opFunctor_obj_map_subinterval X 0 0 q (Nat.zero_le q) rfl (by omega)
  exact ⟨fun h ↦ (h.of_iso e₁ opObjIso opObjIso opObjIso hfst hsnd hf hg).flip,
    fun h ↦ h.flip.of_iso' e₁ opObjIso opObjIso opObjIso hfst.symm hsnd.symm hf.symm hg.symm⟩

namespace IsSegal

/-- Orientation reversal preserves `1`-Segal simplicial objects. -/
instance opFunctor_obj (X : SimplicialObject C) [X.IsSegal] :
    (opFunctor.obj X).IsSegal :=
  ⟨fun p q ↦ (isPullback_segal_opFunctor_obj_iff X p q).mpr (IsSegal.isPullback (X := X) q p)⟩

end IsSegal

/-- A simplicial object `X` is `1`-Segal iff its opposite `opFunctor.obj X` is `1`-Segal. -/
theorem isSegal_opFunctor_obj_iff (X : SimplicialObject C) :
    (opFunctor.obj X).IsSegal ↔ X.IsSegal :=
  ⟨fun _ ↦ @IsSegal.of_iso _ _ _ _ (inferInstanceAs ((opFunctor.obj (opFunctor.obj X)).IsSegal))
    (opFunctorCompOpFunctorIso.app X), fun _ ↦ inferInstance⟩

/-- Left one-step criterion: `X` is `1`-Segal iff every `(1, q)` Segal square is a pullback. -/
theorem isSegal_iff_forall_isPullback_one_left (X : SimplicialObject C) :
    X.IsSegal ↔ ∀ q : ℕ, IsPullback (X.frontSubintervalMap 1 q) (X.backSubintervalMap 1 q)
      (X.finalVertexMap 1) (X.initialVertexMap q) := by
  rw [← isSegal_opFunctor_obj_iff, isSegal_iff_forall_isPullback_one_right]
  exact forall_congr' fun q ↦ isPullback_segal_opFunctor_obj_iff X q 1

/-- Sharp left one-step criterion: `X` is `1`-Segal iff every `(1, q + 1)` square is a pullback. -/
theorem isSegal_iff_forall_isPullback_one_succ (X : SimplicialObject C) :
    X.IsSegal ↔ ∀ q : ℕ, IsPullback (X.frontSubintervalMap 1 (q + 1))
      (X.backSubintervalMap 1 (q + 1)) (X.finalVertexMap 1) (X.initialVertexMap (q + 1)) := by
  rw [← isSegal_opFunctor_obj_iff, isSegal_iff_forall_isPullback_succ_one]
  exact forall_congr' fun q ↦ isPullback_segal_opFunctor_obj_iff X (q + 1) 1

/-- `IsTwoSegal` is preserved across isomorphisms of simplicial objects. -/
theorem IsTwoSegal.of_iso {X Y : SimplicialObject C} [X.IsTwoSegal] (e : X ≅ Y) : Y.IsTwoSegal :=
  ⟨IsSegal.of_iso ((SimplicialObject.decalage C).mapIso e),
    IsSegal.of_iso ((SimplicialObject.finalDecalage C).mapIso e)⟩

/-- Isomorphic simplicial objects satisfy `IsTwoSegal` simultaneously. -/
theorem isTwoSegal_iff_of_iso {X Y : SimplicialObject C} (e : X ≅ Y) :
    X.IsTwoSegal ↔ Y.IsTwoSegal := ⟨fun _ ↦ IsTwoSegal.of_iso e, fun _ ↦ IsTwoSegal.of_iso e.symm⟩

private lemma isSegal_decalage_opFunctor_iff (X : SimplicialObject C) :
    ((decalage C).obj (opFunctor.obj X)).IsSegal ↔ ((finalDecalage C).obj X).IsSegal :=
  (isSegal_iff_of_iso ((opFunctorCompDecalageIso C).app X)).trans
    (isSegal_opFunctor_obj_iff ((finalDecalage C).obj X))

private lemma isSegal_finalDecalage_opFunctor_iff (X : SimplicialObject C) :
    ((finalDecalage C).obj (opFunctor.obj X)).IsSegal ↔ ((decalage C).obj X).IsSegal :=
  (isSegal_iff_of_iso ((opFunctorCompFinalDecalageIso C).app X)).trans
    (isSegal_opFunctor_obj_iff ((decalage C).obj X))

namespace IsTwoSegal

/-- Orientation reversal preserves path-space `2`-Segal simplicial objects. -/
instance opFunctor_obj (X : SimplicialObject C) [h : X.IsTwoSegal] :
    (opFunctor.obj X).IsTwoSegal :=
  ⟨(isSegal_decalage_opFunctor_iff X).mpr h.finalDecalage,
    (isSegal_finalDecalage_opFunctor_iff X).mpr h.decalage⟩

end IsTwoSegal

/-- A simplicial object `X` is `2`-Segal iff its opposite `opFunctor.obj X` is `2`-Segal. -/
theorem isTwoSegal_opFunctor_obj_iff (X : SimplicialObject C) :
    (opFunctor.obj X).IsTwoSegal ↔ X.IsTwoSegal :=
  ⟨fun _ ↦ @IsTwoSegal.of_iso _ _ _ _
    (inferInstanceAs ((opFunctor.obj (opFunctor.obj X)).IsTwoSegal))
    (opFunctorCompOpFunctorIso.app X), fun _ ↦ inferInstance⟩

/-- Every constant simplicial object `(const C).obj A` is `1`-Segal. -/
instance isSegal_const (A : C) : ((const C).obj A).IsSegal := ⟨fun _ _ ↦ IsPullback.id_horiz (𝟙 A)⟩

/-- Every Čech nerve `f.cechNerve` of a morphism `f : Arrow C` admitting `(n + 1)`-fold wide
pullbacks for all `n : ℕ` is `1`-Segal. -/
instance isSegal_cechNerve (f : Arrow C)
    [∀ n : ℕ, HasWidePullback.{0} f.right (fun _ : Fin (n + 1) ↦ f.left) fun _ ↦ f.hom] :
    f.cechNerve.IsSegal where
  isPullback p q := by
    have hbase (s : PullbackCone (f.cechNerve.finalVertexMap p) (f.cechNerve.initialVertexMap q)) :
        s.fst ≫ WidePullback.base _ = s.snd ≫ WidePullback.base _ := by
      simpa only [finalVertexMap_def, initialVertexMap_def, Category.assoc,
        Arrow.cechNerve_map, WidePullback.lift_base] using s.condition =≫ WidePullback.base _
    refine IsPullback.of_isLimit' (f.cechNerve.segalCommSq p q)
      (PullbackCone.IsLimit.mk _
        (fun s ↦ WidePullback.lift (s.fst ≫ WidePullback.base _)
          (fun k : Fin ((p + q) + 1) ↦ if hk : (k : ℕ) ≤ p then
              s.fst ≫ WidePullback.π _ (⟨k, by omega⟩ : Fin (p + 1))
            else s.snd ≫ WidePullback.π _ (⟨(k : ℕ) - p, by omega⟩ : Fin (q + 1)))
          (fun k ↦ by split_ifs <;> simp [hbase s]))
        (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_))
    · refine WidePullback.hom_ext _ _ _ (fun i : Fin (p + 1) ↦ ?_)
        (by simp [frontSubintervalMap_def])
      rw [Category.assoc, frontSubintervalMap_def, Arrow.cechNerve_map, WidePullback.lift_π,
        WidePullback.lift_π]; split_ifs with hi
      · exact congrArg (s.fst ≫ WidePullback.π _ ·)
          (Fin.ext (by dsimp; rw [val_subinterval_toOrderHom_apply]; simp))
      · exfalso; apply hi; dsimp; rw [val_subinterval_toOrderHom_apply]; omega
    · have hp0 : s.fst ≫ WidePullback.π _ (⟨p, by omega⟩ : Fin (p + 1)) =
          s.snd ≫ WidePullback.π _ (0 : Fin (q + 1)) := by
        have hπ := s.condition =≫ WidePullback.π _ (0 : Fin 1)
        simp only [finalVertexMap_def, initialVertexMap_def, Category.assoc,
          Arrow.cechNerve_map, WidePullback.lift_π] at hπ
        exact (congrArg (s.fst ≫ WidePullback.π _ ·)
          (Fin.ext (by dsimp; rw [val_subinterval_toOrderHom_apply]; simp))).trans
          (hπ.trans (congrArg (s.snd ≫ WidePullback.π _ ·)
            (Fin.ext (by dsimp; rw [val_subinterval_toOrderHom_apply]; simp))))
      refine WidePullback.hom_ext _ _ _ (fun j : Fin (q + 1) ↦ ?_)
        (by simp [backSubintervalMap_def, hbase s])
      rw [Category.assoc, backSubintervalMap_def, Arrow.cechNerve_map, WidePullback.lift_π,
        WidePullback.lift_π]; split_ifs with hj
      · have hj0 : j = 0 := Fin.ext
          (show (j : ℕ) = 0 by dsimp at hj; rw [val_subinterval_toOrderHom_apply] at hj; omega)
        subst hj0
        exact (congrArg (s.fst ≫ WidePullback.π _ ·)
          (Fin.ext (by dsimp; rw [val_subinterval_toOrderHom_apply]; simp))).trans hp0
      · exact congrArg (s.snd ≫ WidePullback.π _ ·)
          (Fin.ext (by dsimp; rw [val_subinterval_toOrderHom_apply]; simp))
    · refine WidePullback.hom_ext _ _ _ (fun k : Fin ((p + q) + 1) ↦ ?_)
        (by rw [WidePullback.lift_base, ← hm₁, Category.assoc, frontSubintervalMap_def,
          Arrow.cechNerve_map, WidePullback.lift_base])
      rw [WidePullback.lift_π]; split_ifs with hk
      · rw [← hm₁, Category.assoc, frontSubintervalMap_def, Arrow.cechNerve_map,
          WidePullback.lift_π]
        exact congrArg (m ≫ WidePullback.π _ ·)
          (Fin.ext (by dsimp; rw [val_subinterval_toOrderHom_apply]; simp))
      · rw [← hm₂, Category.assoc, backSubintervalMap_def, Arrow.cechNerve_map, WidePullback.lift_π]
        exact congrArg (m ≫ WidePullback.π _ ·)
          (Fin.ext (by dsimp; rw [val_subinterval_toOrderHom_apply]; simp; omega))

/-- Every terminal Čech nerve `cechNerveTerminalFrom U` (`[HasFiniteProducts C]`) is `1`-Segal. -/
instance isSegal_cechNerveTerminalFrom [HasFiniteProducts C] (U : C) :
    (cechNerveTerminalFrom U).IsSegal := IsSegal.of_iso (CechNerveTerminalFrom.iso U)

end OneStepAndExamples

section DecalageCriterion

variable {C : Type u} [Category.{v} C]

/-- On `(decalage C).obj X`, `frontSubintervalMap p q` restricts to `0, …, p + 1`. -/
theorem decalage_obj_frontSubintervalMap (X : SimplicialObject C) (p q : ℕ) :
    ((decalage C).obj X).frontSubintervalMap p q =
      X.map (SimplexCategory.subinterval (n := (p + q) + 1) 0 (p + 1) (by omega)).op :=
  congrArg (fun g : ⦋p + 1⦌ ⟶ ⦋(p + q) + 1⦌ ↦ X.map g.op)
    (joinInitialVertex_map_subinterval_zero (by omega))

/-- On `(decalage C).obj X`, `initialVertexMap q` is the front edge `{0, 1}` of `X _⦋q + 1⦌`. -/
theorem decalage_obj_initialVertexMap (X : SimplicialObject C) (q : ℕ) :
    ((decalage C).obj X).initialVertexMap q =
      X.map (SimplexCategory.subinterval (n := q + 1) 0 1 (by omega)).op :=
  congrArg (fun g : ⦋1⦌ ⟶ ⦋q + 1⦌ ↦ X.map g.op)
    (joinInitialVertex_map_subinterval_zero (Nat.zero_le q))

/-- On `(decalage C).obj X`, `finalVertexMap p` is the chord `{0, p + 1}` of `X _⦋p + 1⦌`. -/
theorem decalage_obj_finalVertexMap (X : SimplicialObject C) (p : ℕ) :
    ((decalage C).obj X).finalVertexMap p =
      X.map (SimplexCategory.mkOfLe 0 (Fin.last (p + 1)) (Fin.zero_le _)).op :=
  congrArg (fun g : ⦋1⦌ ⟶ ⦋p + 1⦌ ↦ X.map g.op) (joinInitialVertex_map_subinterval_last_zero p)

/-- On `(finalDecalage C).obj X`, `backSubintervalMap p q` restricts to `p, …, p + q + 1`. -/
theorem finalDecalage_obj_backSubintervalMap (X : SimplicialObject C) (p q : ℕ) :
    ((finalDecalage C).obj X).backSubintervalMap p q =
      X.map (SimplexCategory.subinterval (n := (p + q) + 1) p (q + 1) le_rfl).op :=
  congrArg (fun g : ⦋q + 1⦌ ⟶ ⦋(p + q) + 1⦌ ↦ X.map g.op) (joinVertex_map_subinterval_back p q)

/-- On `(finalDecalage C).obj X`, `finalVertexMap p` is the back edge `{p, p + 1}` in `⦋p + 1⦌`. -/
theorem finalDecalage_obj_finalVertexMap (X : SimplicialObject C) (p : ℕ) :
    ((finalDecalage C).obj X).finalVertexMap p =
      X.map (SimplexCategory.subinterval (n := p + 1) p 1 le_rfl).op :=
  congrArg (fun g : ⦋1⦌ ⟶ ⦋p + 1⦌ ↦ X.map g.op) (joinVertex_map_subinterval_back p 0)

/-- On `(finalDecalage C).obj X`, `initialVertexMap q` is the chord `{0, q + 1}` of `X _⦋q + 1⦌`. -/
theorem finalDecalage_obj_initialVertexMap (X : SimplicialObject C) (q : ℕ) :
    ((finalDecalage C).obj X).initialVertexMap q =
      X.map (SimplexCategory.mkOfLe 0 (Fin.last (q + 1)) (Fin.zero_le _)).op :=
  congrArg (fun g : ⦋1⦌ ⟶ ⦋q + 1⦌ ↦ X.map g.op) (joinVertex_map_subinterval_zero_zero q)

private theorem isPullback_segal_succ_one_iff_decalage (X : SimplicialObject C)
    (h11 : IsPullback (X.frontSubintervalMap 1 1) (X.backSubintervalMap 1 1)
      (X.finalVertexMap 1) (X.initialVertexMap 1)) (p : ℕ) :
    IsPullback (X.frontSubintervalMap (p + 1) 1) (X.backSubintervalMap (p + 1) 1)
        (X.finalVertexMap (p + 1)) (X.initialVertexMap 1) ↔
      IsPullback (((decalage C).obj X).frontSubintervalMap p 1)
        (((decalage C).obj X).backSubintervalMap p 1) (((decalage C).obj X).finalVertexMap p)
        (((decalage C).obj X).initialVertexMap 1) := by
  let h₁₁ : X _⦋(p + 1) + 1⦌ ⟶ X _⦋p + 1⦌ := ((decalage C).obj X).frontSubintervalMap p 1
  let v₁₁ : X _⦋(p + 1) + 1⦌ ⟶ X _⦋1 + 1⦌ := ((decalage C).obj X).backSubintervalMap p 1
  let v₁₂ : X _⦋p + 1⦌ ⟶ X _⦋1⦌ := ((decalage C).obj X).finalVertexMap p
  let h₂₁ : X _⦋1 + 1⦌ ⟶ X _⦋1⦌ := ((decalage C).obj X).initialVertexMap 1
  have hfront : h₁₁ = X.frontSubintervalMap (p + 1) 1 := decalage_obj_frontSubintervalMap X p 1
  have hinit : h₂₁ = X.frontSubintervalMap 1 1 := decalage_obj_initialVertexMap X 1
  have hback : v₁₁ ≫ X.backSubintervalMap 1 1 = X.backSubintervalMap (p + 1) 1 :=
    (congrArg (v₁₁ ≫ ·) (backSubintervalMap_one_one X)).trans ((X.map_comp _ _).symm.trans
      (congrArg (fun g : ⦋1⦌ ⟶ ⦋(p + 1) + 1⦌ ↦ (X.map g.op : X _⦋(p + 1) + 1⦌ ⟶ X _⦋1⦌))
        (δ_zero_comp_joinInitialVertex_map_subinterval le_rfl)))
  have hfin : v₁₂ ≫ X.finalVertexMap 1 = X.finalVertexMap (p + 1) :=
    (congrArg (v₁₂ ≫ ·) (finalVertexMap_one X)).trans ((X.map_comp _ _).symm.trans
      (congrArg (fun g : ⦋0⦌ ⟶ ⦋p + 1⦌ ↦ (X.map g.op : X _⦋p + 1⦌ ⟶ X _⦋0⦌))
        (δ_zero_comp_joinInitialVertex_map_subinterval le_rfl)))
  have hpv : IsPullback h₁₁ (v₁₁ ≫ X.backSubintervalMap 1 1) (v₁₂ ≫ X.finalVertexMap 1)
      (X.initialVertexMap 1) ↔ IsPullback h₁₁ v₁₁ v₁₂ (X.frontSubintervalMap 1 1) :=
    IsPullback.paste_vert_iff h11 (hinit ▸ (((decalage C).obj X).segalCommSq p 1).w)
  rw [hback, hfin, ← hinit] at hpv
  exact (show IsPullback (X.frontSubintervalMap (p + 1) 1) (X.backSubintervalMap (p + 1) 1)
    (X.finalVertexMap (p + 1)) (X.initialVertexMap 1) ↔ IsPullback h₁₁
    (X.backSubintervalMap (p + 1) 1) (X.finalVertexMap (p + 1)) (X.initialVertexMap 1) by
      rw [hfront]).trans hpv

/-- Initial décalage criterion in `(1, 1)` Segal-square form: `X` is `1`-Segal iff
`(decalage C).obj X` is `1`-Segal and the `(1, 1)` Segal square of `X` is a pullback. -/
theorem isSegal_iff_decalage_segalSquare (X : SimplicialObject C) :
    X.IsSegal ↔ ((decalage C).obj X).IsSegal ∧
      IsPullback (X.frontSubintervalMap 1 1) (X.backSubintervalMap 1 1)
        (X.finalVertexMap 1) (X.initialVertexMap 1) :=
  ⟨fun h ↦ ⟨(isSegal_iff_forall_isPullback_one_right _).mpr fun p ↦
      (isPullback_segal_succ_one_iff_decalage X (h.isPullback 1 1) p).mp (h.isPullback (p + 1) 1),
    h.isPullback 1 1⟩,
    fun ⟨hdec, h11⟩ ↦ (isSegal_iff_forall_isPullback_succ_one _).mpr fun p ↦
      (isPullback_segal_succ_one_iff_decalage X h11 p).mpr (hdec.isPullback p 1)⟩

/-- Illusie–Dyckerhoff–Kapranov initial décalage criterion: `X` is `1`-Segal iff
`(decalage C).obj X` is `1`-Segal and `IsPullback (X.δ (n := 1) 2) (X.δ 0) (X.δ 0) (X.δ 1)`. -/
theorem isSegal_iff_decalage (X : SimplicialObject C) :
    X.IsSegal ↔
      ((decalage C).obj X).IsSegal ∧ IsPullback (X.δ (n := 1) 2) (X.δ 0) (X.δ 0) (X.δ 1) := by
  rw [isSegal_iff_decalage_segalSquare, isPullback_segal_one_one_iff]

/-- Final décalage criterion in `(1, 1)` Segal-square form: `X` is `1`-Segal iff
`(finalDecalage C).obj X` is `1`-Segal and the `(1, 1)` Segal square of `X` is a pullback. -/
theorem isSegal_iff_finalDecalage_segalSquare (X : SimplicialObject C) :
    X.IsSegal ↔ ((finalDecalage C).obj X).IsSegal ∧
      IsPullback (X.frontSubintervalMap 1 1) (X.backSubintervalMap 1 1)
        (X.finalVertexMap 1) (X.initialVertexMap 1) := by
  rw [← isSegal_opFunctor_obj_iff, isSegal_iff_decalage_segalSquare,
    isPullback_segal_opFunctor_obj_iff, isSegal_decalage_opFunctor_iff]

/-- Final décalage criterion: `X` is `1`-Segal iff `(finalDecalage C).obj X` is `1`-Segal and
`IsPullback (X.δ (n := 1) 2) (X.δ 0) (X.δ 0) (X.δ 1)`. -/
theorem isSegal_iff_finalDecalage (X : SimplicialObject C) :
    X.IsSegal ↔
      ((finalDecalage C).obj X).IsSegal ∧ IsPullback (X.δ (n := 1) 2) (X.δ 0) (X.δ 0) (X.δ 1) := by
  rw [isSegal_iff_finalDecalage_segalSquare, isPullback_segal_one_one_iff]

/-- Threefold equivalence characterizing `1`-Segal simplicial objects in an arbitrary category `C`
via initial décalage and final décalage. -/
theorem isSegal_tfae (X : SimplicialObject C) :
    [X.IsSegal,
      ((decalage C).obj X).IsSegal ∧ IsPullback (X.δ (n := 1) 2) (X.δ 0) (X.δ 0) (X.δ 1),
      ((finalDecalage C).obj X).IsSegal ∧
        IsPullback (X.δ (n := 1) 2) (X.δ 0) (X.δ 0) (X.δ 1)].TFAE := by
  tfae_have 1 ↔ 2 := isSegal_iff_decalage X
  tfae_have 1 ↔ 3 := isSegal_iff_finalDecalage X
  tfae_finish

namespace IsSegal

/-- Every `1`-Segal simplicial object in an arbitrary category `C` is path-space `2`-Segal. -/
instance isTwoSegal (X : SimplicialObject C) [h : X.IsSegal] : X.IsTwoSegal :=
  ⟨((isSegal_iff_decalage X).mp h).1, ((isSegal_iff_finalDecalage X).mp h).1⟩

end IsSegal

end DecalageCriterion

end CategoryTheory.SimplicialObject

namespace SSet

open CategoryTheory CategoryTheory.Limits Opposite SimplexCategory
open CategoryTheory.SimplicialObject (IsSegal IsTwoSegal IsCoskeletal decalage finalDecalage)

/-- Every strict Segal simplicial set is `1`-Segal in the categorical pullback sense. -/
instance instIsSegalOfIsStrictSegal (X : SSet.{u}) [X.IsStrictSegal] : IsSegal X := by
  rw [SimplicialObject.isSegal_iff_forall_isPullback_succ_one]
  intro p; let sx := StrictSegal.ofIsStrictSegal X; rw [Types.isPullback_iff]
  refine ⟨(X.segalCommSq (p + 1) 1).w, ?_, ?_⟩
  · rintro x₁ y₁ ⟨hfront, hback⟩
    apply sx.spineInjective (n := p + 2); dsimp only [StrictSegal.spineEquiv, Equiv.coe_fn_mk]
    refine Path.ext' fun i ↦ ?_
    obtain ⟨k, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · have h_eq (z : X _⦋p + 2⦌) : (X.spine (p + 2) z).arrow k.castSucc =
          (X.spine (p + 1) (X.frontSubintervalMap (p + 1) 1 z)).arrow k := by
        rw [SimplicialObject.frontSubintervalMap_def, spine_map_subinterval]
        exact (Path.arrow_interval (X.spine (p + 2) z) 0 (p + 1) k k.castSucc
          (by omega) (by simp)).symm
      rw [h_eq x₁, h_eq y₁, hfront]
    · have h_eq (z : X _⦋p + 2⦌) : (X.spine (p + 2) z).arrow (Fin.last (p + 1)) =
          (X.spine 1 (X.backSubintervalMap (p + 1) 1 z)).arrow 0 := by
        rw [SimplicialObject.backSubintervalMap_def, spine_map_subinterval]
        exact (Path.arrow_interval (X.spine (p + 2) z) (p + 1) 1 0 (Fin.last (p + 1))
          le_rfl (by simp)).symm
      rw [h_eq x₁, h_eq y₁, hback]
  · intro x₂ x₃ hx
    have hvtx : X.δ 1 x₃ = (X.spine (p + 1) x₂).vertex (Fin.last (p + 1)) := by
      rw [spine_vertex, ← SimplicialObject.initialVertexMap_one, ← hx,
        SimplicialObject.finalVertexMap_def]
      exact congrArg (fun g : ⦋0⦌ ⟶ ⦋p + 1⦌ ↦ (X.map g.op : X _⦋p + 1⦌ ⟶ X _⦋0⦌) x₂)
        (Hom.ext_zero_left _ _ (by ext; simp))
    let v : Fin (p + 3) → X _⦋0⦌ := Fin.lastCases (X.δ 0 x₃) (X.spine (p + 1) x₂).vertex
    let a : Fin (p + 2) → X _⦋1⦌ := Fin.lastCases x₃ (X.spine (p + 1) x₂).arrow
    let π : Path X (p + 2) :=
      { vertex := v, arrow := a
        arrow_src i := by
          change X.δ 1 (a i) = v i.castSucc; cases i using Fin.lastCases with
          | last => dsimp only [a, v]; rw [Fin.lastCases_last, Fin.lastCases_castSucc]; exact hvtx
          | cast j =>
            dsimp only [a, v]; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
            exact (X.spine (p + 1) x₂).arrow_src j
        arrow_tgt i := by
          change X.δ 0 (a i) = v i.succ; cases i using Fin.lastCases with
          | last => dsimp only [a, v]; rw [Fin.lastCases_last, Fin.succ_last, Fin.lastCases_last]
          | cast j =>
            dsimp only [a, v]; rw [Fin.lastCases_castSucc, ← Fin.castSucc_succ,
              Fin.lastCases_castSucc]
            exact (X.spine (p + 1) x₂).arrow_tgt j }
    refine ⟨sx.spineToSimplex π, ?_, ?_⟩
    · rw [SimplicialObject.frontSubintervalMap_def, sx.spineToSimplex_interval]
      have hπ₀ : π.interval 0 (p + 1) (by omega) = X.spine (p + 1) x₂ :=
        Path.ext' fun k ↦ (Path.arrow_interval π 0 (p + 1) k k.castSucc (by omega) (by simp)).trans
          (Fin.lastCases_castSucc (motive := fun _ ↦ X _⦋1⦌) k)
      rw [hπ₀, sx.spineToSimplex_spine_apply]
    · rw [SimplicialObject.backSubintervalMap_def, sx.spineToSimplex_interval]
      have hmk0 : mkOfSucc (0 : Fin 1) = 𝟙 ⦋1⦌ := by ext b : 3; fin_cases b <;> rfl
      have hπ₁ : π.interval (p + 1) 1 le_rfl = X.spine 1 x₃ := by
        refine Path.ext' fun k ↦ ?_; fin_cases k
        change (π.interval (p + 1) 1 le_rfl).arrow 0 = (X.spine 1 x₃).arrow 0
        rw [Path.arrow_interval π (p + 1) 1 0 (Fin.last (p + 1)) le_rfl (by simp)]
        change a (Fin.last (p + 1)) = X.map (mkOfSucc 0).op x₃
        dsimp only [a]; rw [Fin.lastCases_last, hmk0, op_id, X.map_id]; rfl
      rw [hπ₁, sx.spineToSimplex_spine_apply]

/-- Every `1`-Segal simplicial set satisfies `SSet.IsStrictSegal`. -/
theorem isStrictSegal_of_isSegal (X : SSet.{u}) [IsSegal X] : X.IsStrictSegal := by
  classical
  refine (StrictSegal.ofCore fun n ↦ ?_).isStrictSegal
  let hn : n + 1 = 1 + n := Nat.add_comm n 1
  let u : ⦋n + 1⦌ ≅ ⦋1 + n⦌ := CategoryTheory.eqToIso (congrArg SimplexCategory.mk hn)
  have hmk : mkOfSucc (0 : Fin (n + 1)) ≫ u.hom =
      SimplexCategory.subinterval (n := 1 + n) 0 1 (by omega) :=
    (congrArg (· ≫ u.hom) (show mkOfSucc (0 : Fin (n + 1)) =
        SimplexCategory.subinterval (n := n + 1) 0 1 (by omega) by
      ext a : 3; fin_cases a <;> rfl)).trans (subinterval_comp_eqToHom 0 1 (by omega) hn)
  have hδ0 : SimplexCategory.δ (0 : Fin (n + 2)) ≫ u.hom =
      SimplexCategory.subinterval (n := 1 + n) 1 n le_rfl :=
    (congrArg (· ≫ u.hom) (show SimplexCategory.δ (0 : Fin (n + 2)) =
        SimplexCategory.subinterval (n := n + 1) 1 n (by omega) by
      ext j : 3; rw [Fin.ext_iff]; simp [SimplexCategory.δ])).trans
      (subinterval_comp_eqToHom 1 n (by omega) hn)
  have hpb : IsPullback (X.map (mkOfSucc (0 : Fin (n + 1))).op) (X.δ 0)
      (X.δ 0) (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) := by
    refine (IsSegal.isPullback (X := X) 1 n).of_iso
      (X.mapIso u.op) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) ?_
    · change X.frontSubintervalMap 1 n ≫ 𝟙 _ = X.map u.hom.op ≫ _
      rw [Category.comp_id, ← X.map_comp, SimplicialObject.frontSubintervalMap_def]
      exact congrArg (fun g : ⦋1⦌ ⟶ ⦋1 + n⦌ ↦ (X.map g.op : X _⦋1 + n⦌ ⟶ X _⦋1⦌)) hmk.symm
    · change X.backSubintervalMap 1 n ≫ 𝟙 _ = X.map u.hom.op ≫ X.map (SimplexCategory.δ 0).op
      rw [Category.comp_id, ← X.map_comp, SimplicialObject.backSubintervalMap_def]
      exact congrArg (fun g : ⦋n⦌ ⟶ ⦋1 + n⦌ ↦ (X.map g.op : X _⦋1 + n⦌ ⟶ X _⦋n⦌)) hδ0.symm
    · dsimp only [Iso.refl_hom]
      rw [Category.comp_id, Category.id_comp, SimplicialObject.initialVertexMap_def]
      exact congrArg (fun g : ⦋0⦌ ⟶ ⦋n⦌ ↦ (X.map g.op : X _⦋n⦌ ⟶ X _⦋0⦌))
        (Hom.ext_zero_left _ _ rfl)
  exact ⟨fun x s h ↦ (Types.exists_of_isPullback hpb x s h).choose,
    fun x s h ↦ (Types.exists_of_isPullback hpb x s h).choose_spec.1,
    fun x s h ↦ (Types.exists_of_isPullback hpb x s h).choose_spec.2,
    fun h h₀ ↦ Types.ext_of_isPullback hpb h h₀⟩

/-- In `SSet`, categorical `1`-Segality is equivalent to `SSet.IsStrictSegal`. -/
theorem isSegal_iff_isStrictSegal (X : SSet.{u}) : IsSegal X ↔ X.IsStrictSegal :=
  ⟨fun _ ↦ isStrictSegal_of_isSegal X, fun _ ↦ inferInstance⟩

/-- In `SSet`, `X` is `1`-Segal iff `X.spine n` is bijective for all `n : ℕ`. -/
theorem isSegal_iff_forall_bijective_spine (X : SSet.{u}) :
    IsSegal X ↔ ∀ n : ℕ, Function.Bijective (X.spine n) :=
  (isSegal_iff_isStrictSegal X).trans ⟨fun h ↦ h.segal, fun h ↦ ⟨h⟩⟩

/-- Every `1`-Segal simplicial set is a pointwise right Kan extension of its `2`-truncation. -/
noncomputable def isPointwiseRightKanExtensionTwoOfIsSegal (X : SSet.{u}) [IsSegal X] :
    (SSet.Truncated.rightExtensionInclusion X 2).IsPointwiseRightKanExtension :=
  have := isStrictSegal_of_isSegal X
  (StrictSegal.ofIsStrictSegal X).isPointwiseRightKanExtension

/-- Every `1`-Segal simplicial set is `2`-coskeletal. -/
theorem isCoskeletal_two_of_isSegal (X : SSet.{u}) [IsSegal X] : IsCoskeletal X 2 := by
  have := isStrictSegal_of_isSegal X; infer_instance

/-- For `n : ℕ`, the `0`-simplices of `Δ[n + 1]` form a nontrivial type. -/
instance instNontrivialStdSimplexObjZero {n : ℕ} : Nontrivial ((Δ[n + 1] : SSet.{u}) _⦋0⦌) :=
  stdSimplex.obj₀Equiv.nontrivial

/-- The `0`-simplices of the inner horn `Λ[2, 1]` form a nontrivial type. -/
instance instNontrivialHornTwoOneObjZero : Nontrivial ((Λ[2, 1] : SSet.{u}) _⦋0⦌) :=
  ⟨horn.const 0 1 0 (op ⦋0⦌), horn.const 0 1 1 (op ⦋0⦌), fun h ↦
    absurd (congrArg (fun x : (Λ[2, 1] : SSet.{u}) _⦋0⦌ ↦ x.1 0) h) (by simp)⟩

/-- The `0`-simplices of the boundary `∂Δ[3]` form a nontrivial type. -/
instance instNontrivialBoundaryThreeObjZero : Nontrivial ((∂Δ[3] : SSet.{u}) _⦋0⦌) :=
  ⟨⟨stdSimplex.const 3 0 (op ⦋0⦌), by rw [boundary_obj_eq_univ 0 3 (by omega)]; trivial⟩,
    ⟨stdSimplex.const 3 1 (op ⦋0⦌), by rw [boundary_obj_eq_univ 0 3 (by omega)]; trivial⟩,
    fun h ↦ absurd (congrArg (fun x : (∂Δ[3] : SSet.{u}) _⦋0⦌ ↦ x.1 0) h) (by decide)⟩

namespace stdSimplex

/-- Every standard simplex `Δ[n]` is `1`-Segal. -/
instance instIsSegal (n : ℕ) : IsSegal (Δ[n] : SSet.{u}) := inferInstance

/-- Every standard simplex `Δ[n]` is path-space `2`-Segal. -/
instance instIsTwoSegal (n : ℕ) : IsTwoSegal (Δ[n] : SSet.{u}) := inferInstance

end stdSimplex

/-- The standard `2`-simplex `Δ[2]` is both `1`-Segal and path-space `2`-Segal. -/
theorem isSegal_and_isTwoSegal_stdSimplex_two :
    IsSegal (Δ[2] : SSet.{u}) ∧ IsTwoSegal (Δ[2] : SSet.{u}) := ⟨inferInstance, inferInstance⟩

/-- The `(1, 1)` face square of `Λ[2, 1]` is not a pullback square in `Type u`. -/
theorem not_isPullback_δ_horn_two_one :
    ¬ IsPullback ((Λ[2, 1] : SSet.{u}).δ (n := 1) 2) ((Λ[2, 1] : SSet.{u}).δ 0)
        ((Λ[2, 1] : SSet.{u}).δ 0) ((Λ[2, 1] : SSet.{u}).δ 1) := by
  intro hpb
  let e₀₁ : (Λ[2, 1] : SSet.{u}) _⦋1⦌ := ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ 2),
    (objEquiv_symm_δ_mem_horn_iff 2 1).mpr (by decide)⟩
  let e₁₂ : (Λ[2, 1] : SSet.{u}) _⦋1⦌ := ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ 0),
    (objEquiv_symm_δ_mem_horn_iff 0 1).mpr (by decide)⟩
  obtain ⟨τ, hτ₂, hτ₀⟩ := Types.exists_of_isPullback hpb e₀₁ e₁₂
    (Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl))
  have hτ_eq : τ.1 = stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) := stdSimplex.ext _ _ fun i ↦ by
    fin_cases i
    exacts [congrArg (fun x : (Λ[2, 1] : SSet.{u}) _⦋1⦌ ↦ (x.1 : Δ[2] _⦋1⦌) 0) hτ₂,
      congrArg (fun x : (Λ[2, 1] : SSet.{u}) _⦋1⦌ ↦ (x.1 : Δ[2] _⦋1⦌) 1) hτ₂,
      congrArg (fun x : (Λ[2, 1] : SSet.{u}) _⦋1⦌ ↦ (x.1 : Δ[2] _⦋1⦌) 1) hτ₀]
  exact objEquiv_symm_notMem_horn_of_isIso (1 : Fin 3) (𝟙 ⦋2⦌) (hτ_eq ▸ τ.2)

/-- The inner horn `Λ[2, 1]` is not `1`-Segal. -/
theorem not_isSegal_horn_two_one : ¬ IsSegal (Λ[2, 1] : SSet.{u}) :=
  fun h ↦ not_isPullback_δ_horn_two_one h.isPullback_one_one

private noncomputable def hornTwoOneOpIso : (Λ[2, 1] : SSet.{u}).op ≅ (Λ[2, 1] : SSet.{u}) := by
  let ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2] := (horn.{u} 2 1).ι
  let f : (Λ[2, 1] : SSet.{u}).op ⟶ Δ[2] := SSet.opFunctor.map ι ≫ (stdSimplex.opIso.{u} ⦋2⦌).hom
  have : Mono (SSet.opFunctor.map ι) := inferInstanceAs (Mono (SSet.opEquivalence.functor.map ι))
  have : Mono f := mono_comp _ _
  have hrange_op : Subcomplex.range (SSet.opFunctor.map ι) = Λ[2, 1].op := by
    ext d y
    simp only [Subfunctor.range_obj, Set.mem_range, opFunctor_map, Subcomplex.mem_op_obj_iff]
    exact ⟨by rintro ⟨x, rfl⟩; simp [ι], fun hy ↦ ⟨opObjEquiv.symm ⟨opObjEquiv y, hy⟩, by simp [ι]⟩⟩
  have hrange : Subcomplex.range f = Λ[2, 1] := by
    dsimp only [f]
    rw [Subcomplex.range_comp, hrange_op, ← Subcomplex.preimage_inv,
      IsIso.inv_eq_of_hom_inv_id (stdSimplex.opIso.{u} ⦋2⦌).hom_inv_id, op_horn]; rfl
  exact asIso (Subcomplex.toRange f) ≪≫ Subcomplex.eqToIso hrange

/-- The initial décalage `(decalage (Type u)).obj Λ[2, 1]` is `1`-Segal. -/
instance isSegal_decalage_horn_two_one :
    IsSegal ((decalage (Type u)).obj (Λ[2, 1] : SSet.{u})) where
  isPullback p q := by
    let Y : SSet.{u} := (decalage (Type u)).obj (Λ[2, 1] : SSet.{u})
    let D : SSet.{u} := (decalage (Type u)).obj (Δ[2] : SSet.{u})
    have hDpb := IsSegal.isPullback (X := D) p q
    rw [Types.isPullback_iff]
    refine ⟨(Y.segalCommSq p q).w, fun _ _ ⟨hf, hb⟩ ↦ Subtype.ext
        (Types.ext_of_isPullback hDpb (congrArg Subtype.val hf) (congrArg Subtype.val hb)), ?_⟩
    intro α₁ α₂ hα
    let a₁ : Δ[2] _⦋p + 1⦌ := α₁.1; let a₂ : Δ[2] _⦋q + 1⦌ := α₂.1
    have hαD : D.finalVertexMap p α₁.1 = D.initialVertexMap q α₂.1 := congrArg Subtype.val hα
    obtain ⟨α', hαf, hαb⟩ := Types.exists_of_isPullback hDpb α₁.1 α₂.1 hαD
    let α : Δ[2] _⦋(p + q) + 1⦌ := α'
    have hα0_eq : a₁ 0 = a₂ 0 := congrArg (fun x : Δ[2] _⦋1⦌ ↦ x 0) hαD
    have hsub : Set.range α ⊆ Set.range a₁ ∪ Set.range a₂ := by
      rintro _ ⟨k, rfl⟩
      have hklt : (k : ℕ) < (p + q) + 1 + 1 := k.isLt
      by_cases hk : (k : ℕ) ≤ p + 1
      · left; let idx : Fin (p + 2) := ⟨k, by omega⟩
        have hk_val := congrArg (fun x : Δ[2] _⦋p + 1⦌ ↦ x idx) hαf.symm
        rw [SimplicialObject.decalage_obj_frontSubintervalMap (Δ[2] : SSet.{u}) p q] at hk_val
        refine ⟨idx, hk_val.trans (congrArg α (Fin.ext ?_))⟩
        change ((SimplexCategory.subinterval (n := (p + q) + 1) 0 (p + 1)
          (by omega)).toOrderHom idx : ℕ) = k
        rw [val_subinterval_toOrderHom_apply]; dsimp [idx]
      · right; have hjk : ((k : ℕ) - (p + 1) + p) + 1 = (k : ℕ) := by omega
        let j : Fin (q + 1) := ⟨(k : ℕ) - (p + 1), by omega⟩
        let g : ⦋q⦌ ⟶ ⦋p + q⦌ := SimplexCategory.subinterval (n := p + q) p q le_rfl
        have hk_val := congrArg (fun x : Δ[2] _⦋q + 1⦌ ↦ x j.succ) hαb.symm
        have hidx : (joinInitialVertex.map g).toOrderHom j.succ = k :=
          (joinInitialVertex_map_succ g j).trans (Fin.ext (by
            change ((SimplexCategory.subinterval p q le_rfl).toOrderHom j : ℕ) + 1 = k
            rw [val_subinterval_toOrderHom_apply]; exact hjk))
        exact ⟨j.succ, hk_val.trans (congrArg α hidx)⟩
    have hmem : α ∈ (horn.{u} 2 1).obj (op ⦋(p + q) + 1⦌) := by
      rw [mem_horn_iff_notMem_range]
      by_cases h0 : a₁ 0 = 0
      · refine ⟨2, by decide, fun h2 ↦ ?_⟩
        rcases hsub h2 with h2₁ | h2₂
        · obtain ⟨j, hjne, hj⟩ := (mem_horn_iff_notMem_range a₁ 1).mp α₁.2
          fin_cases j; exacts [hj ⟨0, h0⟩, absurd rfl hjne, hj h2₁]
        · obtain ⟨j, hjne, hj⟩ := (mem_horn_iff_notMem_range a₂ 1).mp α₂.2
          fin_cases j; exacts [hj ⟨0, hα0_eq.symm.trans h0⟩, absurd rfl hjne, hj h2₂]
      · refine ⟨0, by decide, fun h0mem ↦ ?_⟩
        rcases hsub h0mem with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact h0 (Fin.le_zero_iff.mp (hi ▸ stdSimplex.monotone_apply a₁ (Fin.zero_le i)))
        · exact h0 (Fin.le_zero_iff.mp
            (hα0_eq.trans_le (hi ▸ stdSimplex.monotone_apply a₂ (Fin.zero_le i))))
    exact ⟨⟨α', hmem⟩, Subtype.ext hαf, Subtype.ext hαb⟩

/-- The final décalage `(finalDecalage (Type u)).obj Λ[2, 1]` is `1`-Segal. -/
instance isSegal_finalDecalage_horn_two_one :
    IsSegal ((finalDecalage (Type u)).obj (Λ[2, 1] : SSet.{u})) := by
  rw [← SimplicialObject.isSegal_decalage_opFunctor_iff]
  exact IsSegal.of_iso ((decalage (Type u)).mapIso hornTwoOneOpIso).symm

/-- The inner horn `Λ[2, 1]` is path-space `2`-Segal. -/
instance instIsTwoSegalHornTwoOne : IsTwoSegal (Λ[2, 1] : SSet.{u}) :=
  ⟨inferInstance, inferInstance⟩

/-- Strict separation: `Λ[2, 1]` is path-space `2`-Segal yet not `1`-Segal. -/
theorem isTwoSegal_and_not_isSegal_horn_two_one :
    IsTwoSegal (Λ[2, 1] : SSet.{u}) ∧ ¬ IsSegal (Λ[2, 1] : SSet.{u}) :=
  ⟨inferInstance, not_isSegal_horn_two_one⟩

/-- The initial décalage `(decalage (Type u)).obj ∂Δ[3]` is not `1`-Segal. -/
theorem not_isSegal_decalage_boundary_three :
    ¬ IsSegal ((decalage (Type u)).obj (∂Δ[3] : SSet.{u})) := by
  intro hseg
  let Z : SSet.{u} := (decalage (Type u)).obj (∂Δ[3] : SSet.{u})
  let α₁ : (∂Δ[3] : SSet.{u}) _⦋2⦌ := ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ 3),
    by rw [boundary_obj_eq_univ 2 3 (by omega)]; trivial⟩
  let α₂ : (∂Δ[3] : SSet.{u}) _⦋2⦌ := ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ 1),
    by rw [boundary_obj_eq_univ 2 3 (by omega)]; trivial⟩
  obtain ⟨β, hβ₂, hβ₀⟩ := Types.exists_of_isPullback (X₁ := Z _⦋2⦌) hseg.isPullback_one_one α₁ α₂
    (Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl))
  let b : Δ[3] _⦋3⦌ := β.1
  have hβ_eq : b = stdSimplex.objMk (m := op ⦋3⦌) OrderHom.id := stdSimplex.ext _ _ fun i ↦ by
    fin_cases i
    exacts [congrArg (fun x : (∂Δ[3] : SSet.{u}) _⦋2⦌ ↦ (x.1 : Δ[3] _⦋2⦌) 0) hβ₂,
      congrArg (fun x : (∂Δ[3] : SSet.{u}) _⦋2⦌ ↦ (x.1 : Δ[3] _⦋2⦌) 1) hβ₂,
      congrArg (fun x : (∂Δ[3] : SSet.{u}) _⦋2⦌ ↦ (x.1 : Δ[3] _⦋2⦌) 2) hβ₂,
      congrArg (fun x : (∂Δ[3] : SSet.{u}) _⦋2⦌ ↦ (x.1 : Δ[3] _⦋2⦌) 2) hβ₀]
  exact stdSimplex.notMem_boundary 3 (hβ_eq ▸ (β.2 : b ∈ (boundary.{u} 3).obj (op ⦋3⦌)))

/-- The boundary `∂Δ[3]` of the standard `3`-simplex is not path-space `2`-Segal. -/
theorem not_isTwoSegal_boundary_three : ¬ IsTwoSegal (∂Δ[3] : SSet.{u}) :=
  fun h ↦ not_isSegal_decalage_boundary_three h.decalage

/-- The boundary `∂Δ[3]` of the standard `3`-simplex is not `1`-Segal. -/
theorem not_isSegal_boundary_three : ¬ IsSegal (∂Δ[3] : SSet.{u}) :=
  fun _ ↦ not_isTwoSegal_boundary_three inferInstance

/-- Non-vacuity witness: there exists a `1`-Segal simplicial set with nontrivial `0`-simplices. -/
theorem exists_nontrivial_isSegal : ∃ X : SSet.{u}, Nontrivial (X _⦋0⦌) ∧ IsSegal X :=
  ⟨Δ[2], inferInstance, inferInstance⟩

/-- Strict separation witness: a `2`-Segal, non-`1`-Segal `X : SSet` with `Nontrivial (X _⦋0⦌)`. -/
theorem exists_nontrivial_isTwoSegal_and_not_isSegal :
    ∃ X : SSet.{u}, Nontrivial (X _⦋0⦌) ∧ IsTwoSegal X ∧ ¬ IsSegal X :=
  ⟨Λ[2, 1], inferInstance, inferInstance, not_isSegal_horn_two_one⟩

/-- Non-tautology witness: a non-`2`-Segal `X : SSet` with `Nontrivial (X _⦋0⦌)`. -/
theorem exists_nontrivial_not_isTwoSegal : ∃ X : SSet.{u}, Nontrivial (X _⦋0⦌) ∧ ¬ IsTwoSegal X :=
  ⟨∂Δ[3], inferInstance, not_isTwoSegal_boundary_three⟩

end SSet

namespace CategoryTheory.Nerve

/-- The nerve `nerve D` of any category `D` is `1`-Segal. -/
instance instIsSegal (D : Type u) [Category.{v} D] : SimplicialObject.IsSegal (nerve D) :=
  inferInstance

/-- The nerve `nerve D` is a pointwise right Kan extension of its `2`-truncation. -/
noncomputable def isPointwiseRightKanExtensionTwo (D : Type u) [Category.{v} D] :
    (SSet.Truncated.rightExtensionInclusion (nerve D) 2).IsPointwiseRightKanExtension :=
  (strictSegal D).isPointwiseRightKanExtension

/-- The nerve `nerve D` of any category `D` is both `1`-Segal and `2`-coskeletal. -/
theorem isSegal_and_isCoskeletal_two (D : Type u) [Category.{v} D] :
    SimplicialObject.IsSegal (nerve D) ∧ SimplicialObject.IsCoskeletal (nerve D) 2 :=
  ⟨inferInstance, inferInstance⟩

end CategoryTheory.Nerve
