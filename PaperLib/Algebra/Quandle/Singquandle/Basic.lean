module

public import PaperLib.Algebra.Quandle.Constructions

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Oriented and Unoriented Involutive Singquandles

Algebraic foundations of oriented and unoriented involutive singquandles for singular knot and link
theory (Churchill--Elhamdadi--Hajij--Nelson 2017; Ceniceros--Churchill--Elhamdadi--Hajij 2021):
involutive right quandles and their bridge to `Mathlib.Algebra.Quandle`, singular Reidemeister
IVa/IVb/V laws, $180^\circ$/$90^\circ$ vertex-rotation symmetries, morphisms, sub-singquandles,
products, and canonical constructions (swap, core identity, affine module, `ZMod 5`, and `ZMod 6`).
All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Singquandle.IsInvolutiveRightQuandle`, `PaperLib.OrientedSingquandle.toQuandle`,
  `PaperLib.Singquandle.RightQuandleOf`: involutive right quandles and `Mathlib.Algebra.Quandle`
  bridge.
- `PaperLib.Singquandle.IsSingquandleR45`, `PaperLib.Singquandle.IsHalfTurnInvolutive`,
  `PaperLib.Singquandle.IsVertexRotational`, `PaperLib.Singquandle.IsOrientedSingquandle`,
  `PaperLib.Singquandle.IsSingquandle`, `PaperLib.OrientedSingquandle`, `PaperLib.Singquandle`,
  `PaperLib.Singquandle.ofIsSingquandle`, `PaperLib.Singquandle.pairEquiv`: singquandle predicates,
  typeclasses, and vertex-pair equivalences.
- `PaperLib.Singquandle.SingquandleHom`, `PaperLib.Singquandle.SingquandleEquiv`,
  `PaperLib.Singquandle.Subsingquandle`, `PaperLib.Singquandle.SingquandleHom.range`,
  `PaperLib.Singquandle.instOrientedSingquandleProd`, `PaperLib.Singquandle.instSingquandleProd`:
  morphisms, equivalences, sub-singquandles, and products.
- `PaperLib.Singquandle.SwapSingquandle`, `PaperLib.Singquandle.CoreIdentitySingquandle`,
  `PaperLib.Singquandle.affineStar`, `PaperLib.Singquandle.affineR₁`,
  `PaperLib.Singquandle.affineR₂`, `PaperLib.Singquandle.ZMod5Singquandle`,
  `PaperLib.Singquandle.ZMod6CCEH`: canonical constructions and finite carriers.

## Main results

- `PaperLib.Singquandle.isInvolutiveRightQuandle_of_isInvolutory`,
  `PaperLib.Singquandle.isInvolutiveRightQuandle_dihedral`,
  `PaperLib.Singquandle.isInvolutiveRightQuandle_core`,
  `PaperLib.OrientedSingquandle.isInvolutory_toQuandle`,
  `PaperLib.Singquandle.RightQuandleOf.isInvolutory`: bridge with involutory quandles.
- `PaperLib.Singquandle.IsVertexRotational.slot_rotate_cw_iff`,
  `PaperLib.Singquandle.IsVertexRotational.slot_rotate_ccw_iff`,
  `PaperLib.Singquandle.r₁_self_eq_r₂_self`,
  `PaperLib.Singquandle.SingquandleHom.map_pairEquiv_symm`: vertex-rotation symmetries, diagonal
  coincidence, and inverse intertwining.
- `PaperLib.Singquandle.isOrientedSingquandle_affine_neg_one`,
  `PaperLib.Singquandle.isSingquandle_affine`,
  `PaperLib.Singquandle.isSingquandle_affine_neg_one_iff`,
  `PaperLib.Singquandle.isSingquandle_affine_zmod5_iff`: affine module singquandle criteria.
- `PaperLib.Singquandle.SwapSingquandle.r₁_ne_r₂`,
  `PaperLib.Singquandle.CoreIdentitySingquandle.not_isVertexRotational`,
  `PaperLib.Singquandle.ZMod5Singquandle.star_ne_fst`,
  `PaperLib.Singquandle.ZMod5Singquandle.not_exists_star_eq_const`,
  `PaperLib.Singquandle.ZMod6CCEH.isHalfTurnInvolutive`,
  `PaperLib.Singquandle.ZMod6CCEH.not_isVertexRotational`: `[Nontrivial]` and finite separating
  benchmarks.

## References

- I. R. U. Churchill, M. Elhamdadi, M. Hajij, and S. Nelson, *Singular knots and involutive
  quandles*, J. Knot Theory Ramifications **26** (2017), no. 14, 1750099,
  DOI `10.1142/s0218216517500997`.
- J. Ceniceros, I. R. U. Churchill, M. Elhamdadi, and M. Hajij (2021), oriented involutive
  singquandles.
- D. Joyce, *A classifying invariant of knots, the knot quandle*, J. Pure Appl. Algebra **23**
  (1982), no. 1, 37--65, DOI `10.1016/0022-4049(82)90077-9`.
- L. H. Kauffman, *Knots and Physics*, World Scientific, Singapore, 1991.
-/

public section
open scoped Quandles

namespace PaperLib

namespace Singquandle
section RawPredicates
variable {X Y : Type*}
/-- Right-acting involutive quandle (kei): $x * x = x$, $(x * y) * y = x$, and
$(x * y) * z = (x * z) * (y * z)$. -/
@[expose] def IsInvolutiveRightQuandle (star : X → X → X) : Prop :=
  (∀ x : X, star x x = x) ∧ (∀ x y : X, star (star x y) y = x) ∧
    (∀ x y z : X, star (star x y) z = star (star x z) (star y z))

/-- Definitional unfolding of `PaperLib.Singquandle.IsInvolutiveRightQuandle`. -/
theorem isInvolutiveRightQuandle_def (star : X → X → X) :
    IsInvolutiveRightQuandle star = ((∀ x : X, star x x = x) ∧ (∀ x y : X, star (star x y) y = x) ∧
      (∀ x y z : X, star (star x y) z = star (star x z) (star y z))) := rfl

@[grind =] theorem isInvolutiveRightQuandle_iff (star : X → X → X) :
    IsInvolutiveRightQuandle star ↔ (∀ x : X, star x x = x) ∧ (∀ x y : X, star (star x y) y = x) ∧
      (∀ x y z : X, star (star x y) z = star (star x z) (star y z)) := Iff.rfl

/-- Computable decidability of `PaperLib.Singquandle.IsInvolutiveRightQuandle` on finite
carriers. -/
instance instDecidableIsInvolutiveRightQuandle [Fintype X] [DecidableEq X]
    (star : X → X → X) : Decidable (IsInvolutiveRightQuandle star) := by
  unfold IsInvolutiveRightQuandle; infer_instance

/-- Transfer of `IsInvolutiveRightQuandle` along `e : Y ≃ X`. -/
theorem IsInvolutiveRightQuandle.of_equiv {star : X → X → X} (h : IsInvolutiveRightQuandle star)
    (e : Y ≃ X) : IsInvolutiveRightQuandle (fun x y : Y ↦ e.symm (star (e x) (e y))) :=
  ⟨fun x ↦ by simp only [h.1 (e x), Equiv.symm_apply_apply],
   fun x y ↦ by simp only [Equiv.apply_symm_apply, h.2.1 (e x) (e y), Equiv.symm_apply_apply],
   fun x y z ↦ by simp only [Equiv.apply_symm_apply, h.2.2 (e x) (e y) (e z)]⟩

/-- Every left-acting involutory quandle `(Q, ◃)` defines `IsInvolutiveRightQuandle (y ◃ x)`. -/
theorem isInvolutiveRightQuandle_of_isInvolutory {Q : Type*} [Quandle Q]
    (h : Rack.IsInvolutory Q) : IsInvolutiveRightQuandle (fun x y : Q ↦ y ◃ x) :=
  ⟨fun _ ↦ Quandle.fix, fun x y ↦ h y x, fun _ _ _ ↦ Shelf.self_distrib⟩

/-- `Quandle.Dihedral n` defines a right-acting involutive quandle via `x * y = y ◃ x`. -/
theorem isInvolutiveRightQuandle_dihedral (n : ℕ) :
    IsInvolutiveRightQuandle (fun x y : Quandle.Dihedral n ↦ y ◃ x) :=
  isInvolutiveRightQuandle_of_isInvolutory (Quandle.isInvolutory_dihedral n)

/-- `Quandle.Core G` defines a right-acting involutive quandle via `x * y = y ◃ x`. -/
theorem isInvolutiveRightQuandle_core (G : Type*) [Group G] :
    IsInvolutiveRightQuandle (fun x y : Quandle.Core G ↦ y ◃ x) :=
  isInvolutiveRightQuandle_of_isInvolutory Rack.isInvolutory_core

/-- The five singular Reidemeister IVa, IVb, and V equations for `(star, r₁, r₂)` on `X`. -/
@[expose] def IsSingquandleR45 (star r₁ r₂ : X → X → X) : Prop :=
  (∀ x y z : X, star (star y z) (r₂ x z) = star (star y x) (r₁ x z)) ∧
    (∀ x y : X, r₁ x y = r₂ (star y x) x) ∧
    (∀ x y : X, r₂ x y = star (r₁ (star y x) x) (r₂ (star y x) x)) ∧
    (∀ x y z : X, star (r₁ (star x y) z) y = r₁ x (star z y)) ∧
    (∀ x y z : X, r₂ (star x y) z = star (r₂ x (star z y)) y)

/-- Definitional unfolding of `PaperLib.Singquandle.IsSingquandleR45`. -/
theorem isSingquandleR45_def (star r₁ r₂ : X → X → X) :
    IsSingquandleR45 star r₁ r₂ = ((∀ x y z, star (star y z) (r₂ x z) = star (star y x) (r₁ x z)) ∧
      (∀ x y, r₁ x y = r₂ (star y x) x) ∧
      (∀ x y, r₂ x y = star (r₁ (star y x) x) (r₂ (star y x) x)) ∧
      (∀ x y z, star (r₁ (star x y) z) y = r₁ x (star z y)) ∧
      (∀ x y z, r₂ (star x y) z = star (r₂ x (star z y)) y)) := rfl

@[grind =] theorem isSingquandleR45_iff (star r₁ r₂ : X → X → X) :
    IsSingquandleR45 star r₁ r₂ ↔ (∀ x y z, star (star y z) (r₂ x z) = star (star y x) (r₁ x z)) ∧
      (∀ x y, r₁ x y = r₂ (star y x) x) ∧
      (∀ x y, r₂ x y = star (r₁ (star y x) x) (r₂ (star y x) x)) ∧
      (∀ x y z, star (r₁ (star x y) z) y = r₁ x (star z y)) ∧
      (∀ x y z, r₂ (star x y) z = star (r₂ x (star z y)) y) := Iff.rfl

/-- Computable decidability of `PaperLib.Singquandle.IsSingquandleR45` on finite carriers. -/
instance instDecidableIsSingquandleR45 [Fintype X] [DecidableEq X]
    (star r₁ r₂ : X → X → X) : Decidable (IsSingquandleR45 star r₁ r₂) := by
  unfold IsSingquandleR45; infer_instance
namespace IsSingquandleR45
variable {star r₁ r₂ : X → X → X}
/-- Singular Reidemeister IVb equation $(y * z) * R_2(x, z) = (y * x) * R_1(x, z)$. -/
theorem rivb (h : IsSingquandleR45 star r₁ r₂) (x y z : X) :
    star (star y z) (r₂ x z) = star (star y x) (r₁ x z) := h.1 x y z

/-- First singular Reidemeister V equation $R_1(x, y) = R_2(y * x, x)$. -/
theorem rv_left (h : IsSingquandleR45 star r₁ r₂) (x y : X) : r₁ x y = r₂ (star y x) x := h.2.1 x y

/-- Second singular Reidemeister V equation $R_2(x, y) = R_1(y * x, x) * R_2(y * x, x)$. -/
theorem rv_right (h : IsSingquandleR45 star r₁ r₂) (x y : X) :
    r₂ x y = star (r₁ (star y x) x) (r₂ (star y x) x) := h.2.2.1 x y

/-- First singular Reidemeister IVa equation $R_1(x * y, z) * y = R_1(x, z * y)$. -/
theorem riva_left (h : IsSingquandleR45 star r₁ r₂) (x y z : X) :
    star (r₁ (star x y) z) y = r₁ x (star z y) := h.2.2.2.1 x y z

/-- Second singular Reidemeister IVa equation $R_2(x * y, z) = R_2(x, z * y) * y$. -/
theorem riva_right (h : IsSingquandleR45 star r₁ r₂) (x y z : X) :
    r₂ (star x y) z = star (r₂ x (star z y)) y := h.2.2.2.2 x y z

/-- Transfer of `IsSingquandleR45` along `e : Y ≃ X`. -/
theorem of_equiv (h : IsSingquandleR45 star r₁ r₂) (e : Y ≃ X) :
    IsSingquandleR45 (fun x y : Y ↦ e.symm (star (e x) (e y)))
      (fun x y : Y ↦ e.symm (r₁ (e x) (e y))) (fun x y : Y ↦ e.symm (r₂ (e x) (e y))) :=
  ⟨fun _ _ _ ↦ by simp only [Equiv.apply_symm_apply, h.rivb],
   fun _ _ ↦ by simp only [Equiv.apply_symm_apply, ← h.rv_left],
   fun _ _ ↦ by simp only [Equiv.apply_symm_apply, ← h.rv_right],
   fun _ _ _ ↦ by simp only [Equiv.apply_symm_apply, h.riva_left],
   fun _ _ _ ↦ by simp only [Equiv.apply_symm_apply, h.riva_right]⟩
end IsSingquandleR45
/-- Half-turn ($180^\circ$) vertex-rotation symmetry for `(r₁, r₂)`. -/
@[expose] def IsHalfTurnInvolutive (r₁ r₂ : X → X → X) : Prop :=
  (∀ x y : X, r₂ (r₂ x y) (r₁ x y) = x) ∧ (∀ x y : X, r₁ (r₂ x y) (r₁ x y) = y)

/-- Definitional unfolding of `PaperLib.Singquandle.IsHalfTurnInvolutive`. -/
theorem isHalfTurnInvolutive_def (r₁ r₂ : X → X → X) : IsHalfTurnInvolutive r₁ r₂ =
    ((∀ x y : X, r₂ (r₂ x y) (r₁ x y) = x) ∧ (∀ x y : X, r₁ (r₂ x y) (r₁ x y) = y)) := rfl

@[grind =] theorem isHalfTurnInvolutive_iff (r₁ r₂ : X → X → X) : IsHalfTurnInvolutive r₁ r₂ ↔
    (∀ x y : X, r₂ (r₂ x y) (r₁ x y) = x) ∧ (∀ x y : X, r₁ (r₂ x y) (r₁ x y) = y) := Iff.rfl

/-- Computable decidability of `PaperLib.Singquandle.IsHalfTurnInvolutive` on finite carriers. -/
instance instDecidableIsHalfTurnInvolutive [Fintype X] [DecidableEq X]
    (r₁ r₂ : X → X → X) : Decidable (IsHalfTurnInvolutive r₁ r₂) := by
  unfold IsHalfTurnInvolutive; infer_instance
namespace IsHalfTurnInvolutive
variable {r₁ r₂ : X → X → X}
/-- Explicit equivalence `(x, y) ↦ (r₁ x y, r₂ x y)` with inverse `(u, v) ↦ (r₂ v u, r₁ v u)`. -/
@[expose] def pairEquiv (h : IsHalfTurnInvolutive r₁ r₂) : X × X ≃ X × X where
  toFun p := (r₁ p.1 p.2, r₂ p.1 p.2); invFun q := (r₂ q.2 q.1, r₁ q.2 q.1)
  left_inv p := Prod.ext (h.1 p.1 p.2) (h.2 p.1 p.2)
  right_inv q := Prod.ext (h.2 q.2 q.1) (h.1 q.2 q.1)

@[simp, grind =] theorem pairEquiv_apply (h : IsHalfTurnInvolutive r₁ r₂) (p : X × X) :
    h.pairEquiv p = (r₁ p.1 p.2, r₂ p.1 p.2) := rfl

@[simp, grind =] theorem pairEquiv_symm_apply (h : IsHalfTurnInvolutive r₁ r₂) (q : X × X) :
    h.pairEquiv.symm q = (r₂ q.2 q.1, r₁ q.2 q.1) := rfl

/-- Half-turn involutivity implies bijectivity of `(x, y) ↦ (r₁ x y, r₂ x y)`. -/
theorem bijective_pair (h : IsHalfTurnInvolutive r₁ r₂) :
    Function.Bijective (fun p : X × X ↦ (r₁ p.1 p.2, r₂ p.1 p.2)) := h.pairEquiv.bijective

/-- Transfer of `IsHalfTurnInvolutive` along `e : Y ≃ X`. -/
theorem of_equiv (h : IsHalfTurnInvolutive r₁ r₂) (e : Y ≃ X) :
    IsHalfTurnInvolutive (fun x y : Y ↦ e.symm (r₁ (e x) (e y)))
      (fun x y : Y ↦ e.symm (r₂ (e x) (e y))) :=
  ⟨fun x y ↦ by simp only [Equiv.apply_symm_apply, h.1, Equiv.symm_apply_apply],
   fun x y ↦ by simp only [Equiv.apply_symm_apply, h.2, Equiv.symm_apply_apply]⟩
end IsHalfTurnInvolutive
/-- Full $90^\circ$ and $180^\circ$ planar vertex-rotation symmetry for `(r₁, r₂)` on `X`. -/
@[expose] def IsVertexRotational (r₁ r₂ : X → X → X) : Prop :=
  (∀ x y : X, r₁ y (r₂ x y) = x) ∧ (∀ x y : X, r₂ (r₂ x y) (r₁ x y) = x) ∧
    (∀ x y : X, r₂ (r₁ x y) x = y) ∧ (∀ x y : X, r₁ (r₂ x y) (r₁ x y) = y) ∧
    (∀ x y : X, r₂ y (r₂ x y) = r₁ x y) ∧ (∀ x y : X, r₁ (r₁ x y) x = r₂ x y)

/-- Definitional unfolding of `PaperLib.Singquandle.IsVertexRotational`. -/
theorem isVertexRotational_def (r₁ r₂ : X → X → X) :
    IsVertexRotational r₁ r₂ = ((∀ x y, r₁ y (r₂ x y) = x) ∧ (∀ x y, r₂ (r₂ x y) (r₁ x y) = x) ∧
      (∀ x y, r₂ (r₁ x y) x = y) ∧ (∀ x y, r₁ (r₂ x y) (r₁ x y) = y) ∧
      (∀ x y, r₂ y (r₂ x y) = r₁ x y) ∧ (∀ x y, r₁ (r₁ x y) x = r₂ x y)) := rfl

@[grind =] theorem isVertexRotational_iff (r₁ r₂ : X → X → X) :
    IsVertexRotational r₁ r₂ ↔ (∀ x y, r₁ y (r₂ x y) = x) ∧ (∀ x y, r₂ (r₂ x y) (r₁ x y) = x) ∧
      (∀ x y, r₂ (r₁ x y) x = y) ∧ (∀ x y, r₁ (r₂ x y) (r₁ x y) = y) ∧
      (∀ x y, r₂ y (r₂ x y) = r₁ x y) ∧ (∀ x y, r₁ (r₁ x y) x = r₂ x y) := Iff.rfl

/-- Computable decidability of `PaperLib.Singquandle.IsVertexRotational` on finite carriers. -/
instance instDecidableIsVertexRotational [Fintype X] [DecidableEq X]
    (r₁ r₂ : X → X → X) : Decidable (IsVertexRotational r₁ r₂) := by
  unfold IsVertexRotational; infer_instance

namespace IsVertexRotational
variable {r₁ r₂ : X → X → X}
/-- Every vertex-rotational pair `(r₁, r₂)` is half-turn involutive. -/
theorem isHalfTurnInvolutive (h : IsVertexRotational r₁ r₂) : IsHalfTurnInvolutive r₁ r₂ :=
  ⟨h.2.1, h.2.2.2.1⟩

/-- Full vertex-rotation symmetry implies bijectivity of `(x, y) ↦ (r₁ x y, r₂ x y)`. -/
theorem bijective_pair (h : IsVertexRotational r₁ r₂) :
    Function.Bijective (fun p : X × X ↦ (r₁ p.1 p.2, r₂ p.1 p.2)) :=
  h.isHalfTurnInvolutive.bijective_pair

/-- Transfer of `IsVertexRotational` along `e : Y ≃ X`. -/
theorem of_equiv (h : IsVertexRotational r₁ r₂) (e : Y ≃ X) :
    IsVertexRotational (fun x y : Y ↦ e.symm (r₁ (e x) (e y)))
      (fun x y : Y ↦ e.symm (r₂ (e x) (e y))) :=
  ⟨fun x y ↦ by simp only [Equiv.apply_symm_apply, h.1, Equiv.symm_apply_apply],
   fun x y ↦ by simp only [Equiv.apply_symm_apply, h.2.1, Equiv.symm_apply_apply],
   fun x y ↦ by simp only [Equiv.apply_symm_apply, h.2.2.1, Equiv.symm_apply_apply],
   fun x y ↦ by simp only [Equiv.apply_symm_apply, h.2.2.2.1, Equiv.symm_apply_apply],
   fun x y ↦ by simp only [Equiv.apply_symm_apply, h.2.2.2.2.1],
   fun x y ↦ by simp only [Equiv.apply_symm_apply, h.2.2.2.2.2]⟩

/-- Clockwise $90^\circ$ cyclic $4$-slot rotation equivalence around a singular vertex. -/
theorem slot_rotate_cw_iff (h : IsVertexRotational r₁ r₂) {x y u v : X} :
    (u = r₁ x y ∧ v = r₂ x y) ↔ (v = r₁ u x ∧ y = r₂ u x) :=
  ⟨by rintro ⟨rfl, rfl⟩; exact ⟨(h.2.2.2.2.2 x y).symm, (h.2.2.1 x y).symm⟩,
   by rintro ⟨rfl, rfl⟩; exact ⟨(h.1 u x).symm, (h.2.2.2.2.1 u x).symm⟩⟩

/-- Counterclockwise $90^\circ$ cyclic $4$-slot rotation equivalence around a singular vertex. -/
theorem slot_rotate_ccw_iff (h : IsVertexRotational r₁ r₂) {x y u v : X} :
    (u = r₁ x y ∧ v = r₂ x y) ↔ (x = r₁ y v ∧ u = r₂ y v) :=
  (h.slot_rotate_cw_iff (x := y) (y := v) (u := x) (v := u)).symm
end IsVertexRotational

/-- Oriented involutive singquandle predicate (Ceniceros--Churchill--Elhamdadi--Hajij). -/
@[expose] def IsOrientedSingquandle (star r₁ r₂ : X → X → X) : Prop :=
  IsInvolutiveRightQuandle star ∧
    Function.Bijective (fun p : X × X ↦ (r₁ p.1 p.2, r₂ p.1 p.2)) ∧ IsSingquandleR45 star r₁ r₂

/-- Definitional unfolding of `PaperLib.Singquandle.IsOrientedSingquandle`. -/
theorem isOrientedSingquandle_def (star r₁ r₂ : X → X → X) : IsOrientedSingquandle star r₁ r₂ =
    (IsInvolutiveRightQuandle star ∧ Function.Bijective (fun p : X × X ↦ (r₁ p.1 p.2, r₂ p.1 p.2)) ∧
      IsSingquandleR45 star r₁ r₂) := rfl

@[grind =] theorem isOrientedSingquandle_iff (star r₁ r₂ : X → X → X) :
    IsOrientedSingquandle star r₁ r₂ ↔ IsInvolutiveRightQuandle star ∧
      Function.Bijective (fun p : X × X ↦ (r₁ p.1 p.2, r₂ p.1 p.2)) ∧
      IsSingquandleR45 star r₁ r₂ := Iff.rfl

/-- Computable decidability of `PaperLib.Singquandle.IsOrientedSingquandle` on finite carriers. -/
instance instDecidableIsOrientedSingquandle [Fintype X] [DecidableEq X]
    (star r₁ r₂ : X → X → X) : Decidable (IsOrientedSingquandle star r₁ r₂) := by
  unfold IsOrientedSingquandle Function.Bijective Function.Injective Function.Surjective
  infer_instance

/-- Constructs `IsOrientedSingquandle` from `IsHalfTurnInvolutive`. -/
theorem IsOrientedSingquandle.of_isHalfTurnInvolutive {star r₁ r₂ : X → X → X}
    (hq : IsInvolutiveRightQuandle star) (hh : IsHalfTurnInvolutive r₁ r₂)
    (hr : IsSingquandleR45 star r₁ r₂) : IsOrientedSingquandle star r₁ r₂ :=
  ⟨hq, hh.bijective_pair, hr⟩

/-- Unoriented singquandle predicate (Churchill--Elhamdadi--Hajij--Nelson). -/
@[expose] def IsSingquandle (star r₁ r₂ : X → X → X) : Prop :=
  IsInvolutiveRightQuandle star ∧ IsVertexRotational r₁ r₂ ∧ IsSingquandleR45 star r₁ r₂

/-- Definitional unfolding of `PaperLib.Singquandle.IsSingquandle`. -/
theorem isSingquandle_def (star r₁ r₂ : X → X → X) : IsSingquandle star r₁ r₂ =
    (IsInvolutiveRightQuandle star ∧ IsVertexRotational r₁ r₂ ∧ IsSingquandleR45 star r₁ r₂) := rfl

@[grind =] theorem isSingquandle_iff (star r₁ r₂ : X → X → X) : IsSingquandle star r₁ r₂ ↔
    IsInvolutiveRightQuandle star ∧ IsVertexRotational r₁ r₂ ∧ IsSingquandleR45 star r₁ r₂ :=
  Iff.rfl

/-- Computable decidability of `PaperLib.Singquandle.IsSingquandle` on finite carriers. -/
instance instDecidableIsSingquandle [Fintype X] [DecidableEq X]
    (star r₁ r₂ : X → X → X) : Decidable (IsSingquandle star r₁ r₂) := by
  unfold IsSingquandle; infer_instance

/-- Every unoriented singquandle is an oriented involutive singquandle. -/
theorem IsSingquandle.isOrientedSingquandle {star r₁ r₂ : X → X → X}
    (h : IsSingquandle star r₁ r₂) : IsOrientedSingquandle star r₁ r₂ :=
  ⟨h.1, h.2.1.bijective_pair, h.2.2⟩

/-- Transfer of `IsSingquandle` along `e : Y ≃ X`. -/
theorem IsSingquandle.of_equiv {star r₁ r₂ : X → X → X} (h : IsSingquandle star r₁ r₂) (e : Y ≃ X) :
    IsSingquandle (fun x y : Y ↦ e.symm (star (e x) (e y)))
      (fun x y : Y ↦ e.symm (r₁ (e x) (e y))) (fun x y : Y ↦ e.symm (r₂ (e x) (e y))) :=
  ⟨h.1.of_equiv e, h.2.1.of_equiv e, h.2.2.of_equiv e⟩
end RawPredicates
end Singquandle

/-! ### Bundled Typeclasses and `Mathlib.Algebra.Quandle` Bridge -/

/-- Typeclass equipping a carrier `X` with an oriented involutive singquandle structure. -/
class OrientedSingquandle (X : Type*) where
  /-- Right-acting involutive quandle operation $(x, y) \mapsto x * y$. -/ star : X → X → X
  /-- Left outgoing singular-vertex operation $R_1(x, y)$. -/ r₁ : X → X → X
  /-- Right outgoing singular-vertex operation $R_2(x, y)$. -/ r₂ : X → X → X
  /-- Proof that `(star, r₁, r₂)` forms an oriented involutive singquandle. -/
  isOrientedSingquandle : Singquandle.IsOrientedSingquandle star r₁ r₂

/-- Typeclass equipping `X` with an unoriented singquandle structure extending
`PaperLib.OrientedSingquandle X` with full $90^\circ$ and $180^\circ$ vertex-rotation symmetry. -/
class Singquandle (X : Type*) extends OrientedSingquandle X where
  /-- Proof that `(r₁, r₂)` satisfies the six planar vertex-rotation identities. -/
  isVertexRotational : Singquandle.IsVertexRotational r₁ r₂

namespace OrientedSingquandle
/-- Equips the carrier of `OrientedSingquandle X` with `[Quandle]` via `y ◃ x = star x y`. -/
@[expose, instance_reducible] def toQuandle (X : Type*) [OrientedSingquandle X] : Quandle X where
  act y x := star x y; invAct y x := star x y
  self_distrib := (isOrientedSingquandle (X := X)).1.2.2 _ _ _
  left_inv y x := (isOrientedSingquandle (X := X)).1.2.1 x y
  right_inv y x := (isOrientedSingquandle (X := X)).1.2.1 x y
  fix := (isOrientedSingquandle (X := X)).1.1 _

@[simp] theorem toQuandle_act {X : Type*} [OrientedSingquandle X] (y x : X) :
    @Shelf.act X (toQuandle X).toShelf y x = star x y := rfl

@[simp] theorem toQuandle_invAct {X : Type*} [OrientedSingquandle X] (y x : X) :
    @Rack.invAct X (toQuandle X).toRack y x = star x y := rfl

/-- The left-acting quandle `PaperLib.OrientedSingquandle.toQuandle X` is involutory. -/
theorem isInvolutory_toQuandle (X : Type*) [OrientedSingquandle X] :
    @Rack.IsInvolutory X (toQuandle X).toRack :=
  fun y x ↦ (isOrientedSingquandle (X := X)).1.2.1 x y
end OrientedSingquandle

namespace Singquandle
export OrientedSingquandle (star r₁ r₂ isOrientedSingquandle)
/-- Constructs a `PaperLib.Singquandle X` instance from
`PaperLib.Singquandle.IsSingquandle star r₁ r₂`. -/
@[expose, instance_reducible] def ofIsSingquandle {X : Type*} (star r₁ r₂ : X → X → X)
    (h : IsSingquandle star r₁ r₂) : Singquandle X where
  star := star; r₁ := r₁; r₂ := r₂
  isOrientedSingquandle := h.isOrientedSingquandle; isVertexRotational := h.2.1

@[simp] theorem ofIsSingquandle_star {X : Type*} (s r₁' r₂' : X → X → X)
    (h : IsSingquandle s r₁' r₂') :
    @OrientedSingquandle.star X (ofIsSingquandle s r₁' r₂' h).toOrientedSingquandle = s := rfl

@[simp] theorem ofIsSingquandle_r₁ {X : Type*} (s r₁' r₂' : X → X → X)
    (h : IsSingquandle s r₁' r₂') :
    @OrientedSingquandle.r₁ X (ofIsSingquandle s r₁' r₂' h).toOrientedSingquandle = r₁' := rfl

@[simp] theorem ofIsSingquandle_r₂ {X : Type*} (s r₁' r₂' : X → X → X)
    (h : IsSingquandle s r₁' r₂') :
    @OrientedSingquandle.r₂ X (ofIsSingquandle s r₁' r₂' h).toOrientedSingquandle = r₂' := rfl

section OrientedAPI
variable {X : Type*} [OrientedSingquandle X]
/-- Idempotence $x * x = x$ in an oriented singquandle. -/
@[simp, grind =] theorem star_self (x : X) : star x x = x := (isOrientedSingquandle (X := X)).1.1 x

/-- Right involutivity $(x * y) * y = x$ in an oriented singquandle. -/
@[simp, grind =] theorem star_invol (x y : X) : star (star x y) y = x :=
  (isOrientedSingquandle (X := X)).1.2.1 x y

/-- Right self-distributivity $(x * y) * z = (x * z) * (y * z)$ in an oriented singquandle. -/
theorem star_right_distrib (x y z : X) : star (star x y) z = star (star x z) (star y z) :=
  (isOrientedSingquandle (X := X)).1.2.2 x y z

variable (X) in
/-- Bijectivity of `(x, y) ↦ (r₁ x y, r₂ x y)` in an oriented singquandle. -/
theorem bijective_pair : Function.Bijective (fun p : X × X ↦ (r₁ p.1 p.2, r₂ p.1 p.2)) :=
  (isOrientedSingquandle (X := X)).2.1

/-- Singular Reidemeister IVb identity $(y * z) * R_2(x, z) = (y * x) * R_1(x, z)$. -/
theorem rivb (x y z : X) : star (star y z) (r₂ x z) = star (star y x) (r₁ x z) :=
  (isOrientedSingquandle (X := X)).2.2.rivb x y z

/-- First singular Reidemeister V identity $R_1(x, y) = R_2(y * x, x)$. -/
theorem rv_left (x y : X) : r₁ x y = r₂ (star y x) x := (isOrientedSingquandle (X := X)).2.2.2.1 x y

/-- Second singular Reidemeister V identity $R_2(x, y) = R_1(y * x, x) * R_2(y * x, x)$. -/
theorem rv_right (x y : X) : r₂ x y = star (r₁ (star y x) x) (r₂ (star y x) x) :=
  (isOrientedSingquandle (X := X)).2.2.rv_right x y

/-- First singular Reidemeister IVa identity $R_1(x * y, z) * y = R_1(x, z * y)$. -/
theorem riva_left (x y z : X) : star (r₁ (star x y) z) y = r₁ x (star z y) :=
  (isOrientedSingquandle (X := X)).2.2.riva_left x y z

/-- Second singular Reidemeister IVa identity $R_2(x * y, z) = R_2(x, z * y) * y$. -/
theorem riva_right (x y z : X) : r₂ (star x y) z = star (r₂ x (star z y)) y :=
  (isOrientedSingquandle (X := X)).2.2.riva_right x y z

/-- Diagonal coincidence $R_1(x, x) = R_2(x, x)$ in every oriented singquandle. -/
theorem r₁_self_eq_r₂_self (x : X) : r₁ x x = r₂ x x := (rv_left x x).trans (by rw [star_self x])

variable (X) in
/-- Vertex pair equivalence `(x, y) ↦ (r₁ x y, r₂ x y)` on `X × X` for `OrientedSingquandle X`. -/
@[expose] noncomputable def pairEquiv : X × X ≃ X × X :=
  Equiv.ofBijective (fun p : X × X ↦ (r₁ p.1 p.2, r₂ p.1 p.2)) (bijective_pair X)

@[simp, grind =] theorem pairEquiv_apply (p : X × X) : pairEquiv X p = (r₁ p.1 p.2, r₂ p.1 p.2) :=
  rfl

@[simp, grind =] theorem r₁_pairEquiv_symm (p : X × X) :
    r₁ ((pairEquiv X).symm p).1 ((pairEquiv X).symm p).2 = p.1 :=
  congrArg Prod.fst ((pairEquiv X).apply_symm_apply p)

@[simp, grind =] theorem r₂_pairEquiv_symm (p : X × X) :
    r₂ ((pairEquiv X).symm p).1 ((pairEquiv X).symm p).2 = p.2 :=
  congrArg Prod.snd ((pairEquiv X).apply_symm_apply p)

@[simp, grind =] theorem pairEquiv_symm_pair (x y : X) :
    (pairEquiv X).symm (r₁ x y, r₂ x y) = (x, y) := (pairEquiv X).symm_apply_apply (x, y)
end OrientedAPI

section UnorientedAPI
variable {X : Type*} [Singquandle X]
/-- Every `Singquandle X` satisfies `PaperLib.Singquandle.IsSingquandle`. -/
theorem isSingquandle : IsSingquandle (star (X := X)) r₁ r₂ :=
  ⟨(isOrientedSingquandle (X := X)).1, isVertexRotational, (isOrientedSingquandle (X := X)).2.2⟩

/-- Vertex-rotation identity $R_1(y, R_2(x, y)) = x$ in a `Singquandle`. -/
@[simp, grind =] theorem r₁_r₂_eq_left (x y : X) : r₁ y (r₂ x y) = x := isVertexRotational.1 x y

/-- Vertex-rotation identity $R_2(R_2(x, y), R_1(x, y)) = x$ in a `Singquandle`. -/
@[simp, grind =] theorem r₂_r₂_r₁_eq_left (x y : X) : r₂ (r₂ x y) (r₁ x y) = x :=
  isVertexRotational.2.1 x y

/-- Vertex-rotation identity $R_2(R_1(x, y), x) = y$ in a `Singquandle`. -/
@[simp, grind =] theorem r₂_r₁_eq_right (x y : X) : r₂ (r₁ x y) x = y :=
  isVertexRotational.2.2.1 x y

/-- Vertex-rotation identity $R_1(R_2(x, y), R_1(x, y)) = y$ in a `Singquandle`. -/
@[simp, grind =] theorem r₁_r₂_r₁_eq_right (x y : X) : r₁ (r₂ x y) (r₁ x y) = y :=
  isVertexRotational.2.2.2.1 x y

/-- Vertex-rotation identity $R_2(y, R_2(x, y)) = R_1(x, y)$ in a `Singquandle`. -/
@[simp, grind =] theorem r₂_r₂_eq_r₁ (x y : X) : r₂ y (r₂ x y) = r₁ x y :=
  isVertexRotational.2.2.2.2.1 x y

/-- Vertex-rotation identity $R_1(R_1(x, y), x) = R_2(x, y)$ in a `Singquandle`. -/
@[simp, grind =] theorem r₁_r₁_eq_r₂ (x y : X) : r₁ (r₁ x y) x = r₂ x y :=
  isVertexRotational.2.2.2.2.2 x y

/-- Clockwise $90^\circ$ cyclic $4$-slot rotation equivalence in a `Singquandle`. -/
theorem slot_rotate_cw_iff {x y u v : X} : (u = r₁ x y ∧ v = r₂ x y) ↔ (v = r₁ u x ∧ y = r₂ u x) :=
  isVertexRotational.slot_rotate_cw_iff

/-- Counterclockwise $90^\circ$ cyclic $4$-slot rotation equivalence in a `Singquandle`. -/
theorem slot_rotate_ccw_iff {x y u v : X} : (u = r₁ x y ∧ v = r₂ x y) ↔ (x = r₁ y v ∧ u = r₂ y v) :=
  isVertexRotational.slot_rotate_ccw_iff
end UnorientedAPI

/-- Type wrapper equipping `OrientedSingquandle X` with `[Quandle]` (`y ◃ x = ofVal (star x y)`). -/
@[ext] structure RightQuandleOf (X : Type*) where
  /-- Wraps an element of `X`. -/ ofVal :: /-- Underlying value in `X`. -/ val : X

namespace RightQuandleOf
variable {X : Type*}
@[simp] theorem val_ofVal (x : X) : (ofVal x).val = x := rfl

@[simp] theorem ofVal_val (x : RightQuandleOf X) : ofVal x.val = x := rfl

variable (X) in
/-- Canonical bijection between `PaperLib.Singquandle.RightQuandleOf X` and `X`. -/
@[expose] def equiv : RightQuandleOf X ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `RightQuandleOf X` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (RightQuandleOf X) :=
  (equiv X).symm.injective.nontrivial

/-- `RightQuandleOf X` carries a `Fintype` structure whenever `X` does. -/
instance instFintype [Fintype X] : Fintype (RightQuandleOf X) := Fintype.ofEquiv X (equiv X).symm

/-- `RightQuandleOf X` inherits decidable equality from `X`. -/
instance instDecidableEq [DecidableEq X] : DecidableEq (RightQuandleOf X) := (equiv X).decidableEq

/-- Canonical left-acting `Quandle` structure on `RightQuandleOf X` (`y ◃ x = star x y`). -/
instance instQuandle [OrientedSingquandle X] : Quandle (RightQuandleOf X) where
  act y x := ofVal (star x.val y.val); invAct y x := ofVal (star x.val y.val)
  self_distrib := RightQuandleOf.ext (star_right_distrib _ _ _)
  left_inv y x := RightQuandleOf.ext (star_invol x.val y.val)
  right_inv y x := RightQuandleOf.ext (star_invol x.val y.val)
  fix := RightQuandleOf.ext (star_self _)

@[simp, grind =] theorem act_eq [OrientedSingquandle X] (y x : RightQuandleOf X) :
    y ◃ x = ofVal (star x.val y.val) := rfl

@[simp, grind =] theorem invAct_eq [OrientedSingquandle X] (y x : RightQuandleOf X) :
    y ◃⁻¹ x = ofVal (star x.val y.val) := rfl

/-- For every `OrientedSingquandle X`, `RightQuandleOf X` is an involutory quandle. -/
theorem isInvolutory (X : Type*) [OrientedSingquandle X] : Rack.IsInvolutory (RightQuandleOf X) :=
  fun y x ↦ RightQuandleOf.ext (star_invol x.val y.val)
end RightQuandleOf

/-! ### Morphisms, Equivalences, Sub-Singquandles, and Products -/

/-- Bundled homomorphism between oriented involutive singquandles preserving `star`, `r₁`, `r₂`. -/
@[ext] structure SingquandleHom (X Y : Type*) [OrientedSingquandle X] [OrientedSingquandle Y] where
  /-- Underlying function. -/ toFun : X → Y
  /-- Preservation of `star`. -/ map_star' : ∀ x y, toFun (star x y) = star (toFun x) (toFun y)
  /-- Preservation of `r₁`. -/ map_r₁' : ∀ x y, toFun (r₁ x y) = r₁ (toFun x) (toFun y)
  /-- Preservation of `r₂`. -/ map_r₂' : ∀ x y, toFun (r₂ x y) = r₂ (toFun x) (toFun y)

namespace SingquandleHom
variable {X Y Z W : Type*} [OrientedSingquandle X] [OrientedSingquandle Y]
  [OrientedSingquandle Z] [OrientedSingquandle W]
/-- `FunLike` instance for `SingquandleHom`. -/
instance instFunLike : FunLike (SingquandleHom X Y) X Y where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (f : SingquandleHom X Y) : f.toFun = f := rfl

@[simp, grind =] theorem map_star (f : SingquandleHom X Y) (x y : X) :
    f (star x y) = star (f x) (f y) := f.map_star' x y

@[simp, grind =] theorem map_r₁ (f : SingquandleHom X Y) (x y : X) : f (r₁ x y) = r₁ (f x) (f y) :=
  f.map_r₁' x y

@[simp, grind =] theorem map_r₂ (f : SingquandleHom X Y) (x y : X) : f (r₂ x y) = r₂ (f x) (f y) :=
  f.map_r₂' x y

variable (X) in
/-- Identity singquandle homomorphism on `X`. -/
@[expose] def id : SingquandleHom X X :=
  ⟨_root_.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Composition of singquandle homomorphisms. -/
@[expose] def comp (g : SingquandleHom Y Z) (f : SingquandleHom X Y) : SingquandleHom X Z :=
  ⟨g ∘ f, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

@[simp, grind =] theorem id_apply (x : X) : id X x = x := rfl

@[simp, grind =] theorem comp_apply (g : SingquandleHom Y Z) (f : SingquandleHom X Y) (x : X) :
    g.comp f x = g (f x) := rfl

@[simp] theorem comp_id (f : SingquandleHom X Y) : f.comp (id X) = f := by ext x; rfl

@[simp] theorem id_comp (f : SingquandleHom X Y) : (id Y).comp f = f := by ext x; rfl

/-- Associativity of singquandle homomorphism composition. -/
theorem comp_assoc (h : SingquandleHom Z W) (g : SingquandleHom Y Z) (f : SingquandleHom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext x; rfl

/-- Every singquandle homomorphism automatically intertwines `(pairEquiv _)⁻¹`. -/
@[simp, grind =] theorem map_pairEquiv_symm (f : SingquandleHom X Y) (p : X × X) :
    (f ((pairEquiv X).symm p).1, f ((pairEquiv X).symm p).2) = (pairEquiv Y).symm (f p.1, f p.2) :=
  (pairEquiv Y).injective <| by
    simp only [pairEquiv_apply, r₁_pairEquiv_symm, r₂_pairEquiv_symm, ← f.map_r₁, ← f.map_r₂,
      Equiv.apply_symm_apply]
end SingquandleHom

/-- Bundled isomorphism between oriented involutive singquandles. -/
structure SingquandleEquiv (X Y : Type*) [OrientedSingquandle X] [OrientedSingquandle Y] extends
    X ≃ Y, SingquandleHom X Y
/-- Underlying bijection of a `SingquandleEquiv`. -/
add_decl_doc SingquandleEquiv.toEquiv
/-- Underlying `SingquandleHom` of a `SingquandleEquiv`. -/
add_decl_doc SingquandleEquiv.toSingquandleHom

namespace SingquandleEquiv
variable {X Y Z W : Type*} [OrientedSingquandle X] [OrientedSingquandle Y]
  [OrientedSingquandle Z] [OrientedSingquandle W]
/-- `EquivLike` instance for `SingquandleEquiv`. -/
instance instEquivLike : EquivLike (SingquandleEquiv X Y) X Y where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

@[simp] theorem toEquiv_eq_coe (e : SingquandleEquiv X Y) : e.toEquiv = e := rfl

@[simp] theorem toFun_eq_coe (e : SingquandleEquiv X Y) : e.toFun = e := rfl

/-- Two singquandle isomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : SingquandleEquiv X Y} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem map_star (e : SingquandleEquiv X Y) (x y : X) :
    e (star x y) = star (e x) (e y) := e.map_star' x y

@[simp, grind =] theorem map_r₁ (e : SingquandleEquiv X Y) (x y : X) :
    e (r₁ x y) = r₁ (e x) (e y) := e.map_r₁' x y

@[simp, grind =] theorem map_r₂ (e : SingquandleEquiv X Y) (x y : X) :
    e (r₂ x y) = r₂ (e x) (e y) := e.map_r₂' x y

variable (X) in
/-- Identity singquandle isomorphism on `X`. -/
@[expose, refl] def refl : SingquandleEquiv X X :=
  ⟨Equiv.refl X, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem refl_apply (x : X) : refl X x = x := rfl

/-- Inverse singquandle isomorphism. -/
@[expose, symm] def symm (e : SingquandleEquiv X Y) : SingquandleEquiv Y X :=
  ⟨e.toEquiv.symm,
    fun u v ↦ e.toEquiv.injective <| (e.right_inv (star u v)).trans
      ((congrArg₂ star (e.right_inv u).symm (e.right_inv v).symm).trans (e.map_star _ _).symm),
    fun u v ↦ e.toEquiv.injective <| (e.right_inv (r₁ u v)).trans
      ((congrArg₂ r₁ (e.right_inv u).symm (e.right_inv v).symm).trans (e.map_r₁ _ _).symm),
    fun u v ↦ e.toEquiv.injective <| (e.right_inv (r₂ u v)).trans
      ((congrArg₂ r₂ (e.right_inv u).symm (e.right_inv v).symm).trans (e.map_r₂ _ _).symm)⟩

@[simp, grind =] theorem symm_symm (e : SingquandleEquiv X Y) : e.symm.symm = e := rfl

@[simp, grind =] theorem symm_apply_apply (e : SingquandleEquiv X Y) (x : X) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : SingquandleEquiv X Y) (y : Y) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

/-- Composition of singquandle isomorphisms in diagram order (`(e₁.trans e₂) x = e₂ (e₁ x)`). -/
@[expose, trans] def trans (e₁ : SingquandleEquiv X Y) (e₂ : SingquandleEquiv Y Z) :
    SingquandleEquiv X Z :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, fun x y ↦ by dsimp; rw [e₁.map_star, e₂.map_star],
    fun x y ↦ by dsimp; rw [e₁.map_r₁, e₂.map_r₁], fun x y ↦ by dsimp; rw [e₁.map_r₂, e₂.map_r₂]⟩

@[simp, grind =] theorem trans_apply (e₁ : SingquandleEquiv X Y) (e₂ : SingquandleEquiv Y Z)
    (x : X) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp, grind =] theorem symm_trans_self (e : SingquandleEquiv X Y) : e.symm.trans e = refl Y := by
  ext x; simp

@[simp, grind =] theorem self_trans_symm (e : SingquandleEquiv X Y) : e.trans e.symm = refl X := by
  ext x; simp

/-- Every bijective singquandle homomorphism upgrades to a `SingquandleEquiv`. -/
@[expose] noncomputable def ofBijective (f : SingquandleHom X Y) (hf : Function.Bijective f) :
    SingquandleEquiv X Y := ⟨Equiv.ofBijective f hf, f.map_star, f.map_r₁, f.map_r₂⟩

@[simp, grind =] theorem ofBijective_apply (f : SingquandleHom X Y) (hf : Function.Bijective f)
    (x : X) : ofBijective f hf x = f x := rfl
end SingquandleEquiv

/-- Sub-singquandle of an unoriented singquandle `X`: a subset closed under `star`, `r₁`, `r₂`. -/
@[ext] structure Subsingquandle (X : Type*) [Singquandle X] where
  /-- Underlying subset of `X`. -/ carrier : Set X
  /-- Closure under `star`. -/ star_mem' : ∀ {x y}, x ∈ carrier → y ∈ carrier → star x y ∈ carrier
  /-- Closure under `r₁`. -/ r₁_mem' : ∀ {x y}, x ∈ carrier → y ∈ carrier → r₁ x y ∈ carrier
  /-- Closure under `r₂`. -/ r₂_mem' : ∀ {x y}, x ∈ carrier → y ∈ carrier → r₂ x y ∈ carrier

namespace Subsingquandle
variable {X : Type*} [Singquandle X]
/-- `SetLike` instance for `Subsingquandle X`. -/
instance instSetLike : SetLike (Subsingquandle X) X where
  coe S := S.carrier; coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr

@[simp] theorem mem_carrier {S : Subsingquandle X} {x : X} : x ∈ S.carrier ↔ x ∈ (S : Set X) :=
  Iff.rfl

/-- Closure of `S : Subsingquandle X` under `star`. -/
theorem star_mem (S : Subsingquandle X) {x y} (hx : x ∈ S) (hy : y ∈ S) : star x y ∈ S :=
  S.star_mem' hx hy

/-- Closure of `S : Subsingquandle X` under `r₁`. -/
theorem r₁_mem (S : Subsingquandle X) {x y} (hx : x ∈ S) (hy : y ∈ S) : r₁ x y ∈ S :=
  S.r₁_mem' hx hy

/-- Closure of `S : Subsingquandle X` under `r₂`. -/
theorem r₂_mem (S : Subsingquandle X) {x y} (hx : x ∈ S) (hy : y ∈ S) : r₂ x y ∈ S :=
  S.r₂_mem' hx hy

/-- Canonical `Singquandle ↥S` instance on a `Subsingquandle X`. -/
instance instSingquandle (S : Subsingquandle X) : Singquandle ↥S :=
  ofIsSingquandle (fun a b ↦ ⟨star a.1 b.1, S.star_mem a.2 b.2⟩)
    (fun a b ↦ ⟨r₁ a.1 b.1, S.r₁_mem a.2 b.2⟩) (fun a b ↦ ⟨r₂ a.1 b.1, S.r₂_mem a.2 b.2⟩)
    ⟨⟨fun a ↦ Subtype.ext (star_self a.1), fun a b ↦ Subtype.ext (star_invol a.1 b.1),
      fun a b c ↦ Subtype.ext (star_right_distrib a.1 b.1 c.1)⟩,
     ⟨fun a b ↦ Subtype.ext (isVertexRotational.1 a.1 b.1),
      fun a b ↦ Subtype.ext (isVertexRotational.2.1 a.1 b.1),
      fun a b ↦ Subtype.ext (isVertexRotational.2.2.1 a.1 b.1),
      fun a b ↦ Subtype.ext (isVertexRotational.2.2.2.1 a.1 b.1),
      fun a b ↦ Subtype.ext (isVertexRotational.2.2.2.2.1 a.1 b.1),
      fun a b ↦ Subtype.ext (isVertexRotational.2.2.2.2.2 a.1 b.1)⟩,
     ⟨fun a b c ↦ Subtype.ext (rivb a.1 b.1 c.1), fun a b ↦ Subtype.ext (rv_left a.1 b.1),
      fun a b ↦ Subtype.ext (rv_right a.1 b.1), fun a b c ↦ Subtype.ext (riva_left a.1 b.1 c.1),
      fun a b c ↦ Subtype.ext (riva_right a.1 b.1 c.1)⟩⟩

@[simp, grind =] theorem coe_star (S : Subsingquandle X) (a b : ↥S) :
    ((star a b : ↥S) : X) = star (a : X) (b : X) := rfl

@[simp, grind =] theorem coe_r₁ (S : Subsingquandle X) (a b : ↥S) :
    ((r₁ a b : ↥S) : X) = r₁ (a : X) (b : X) := rfl

@[simp, grind =] theorem coe_r₂ (S : Subsingquandle X) (a b : ↥S) :
    ((r₂ a b : ↥S) : X) = r₂ (a : X) (b : X) := rfl

/-- Canonical inclusion homomorphism `↥S → X` of a `Subsingquandle X`. -/
@[expose] def subtype (S : Subsingquandle X) : SingquandleHom ↥S X :=
  ⟨Subtype.val, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
end Subsingquandle

namespace SingquandleHom
/-- Image sub-singquandle of `f : SingquandleHom X Y` between unoriented singquandles. -/
@[expose] def range {X Y : Type*} [Singquandle X] [Singquandle Y] (f : SingquandleHom X Y) :
    Subsingquandle Y where
  carrier := Set.range f
  star_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨star a b, f.map_star a b⟩
  r₁_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨r₁ a b, f.map_r₁ a b⟩
  r₂_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨r₂ a b, f.map_r₂ a b⟩

@[simp, grind =] theorem mem_range {X Y : Type*} [Singquandle X] [Singquandle Y]
    (f : SingquandleHom X Y) {y : Y} : y ∈ f.range ↔ ∃ x : X, f x = y := Iff.rfl
end SingquandleHom

section Prod
/-- Coordinatewise `OrientedSingquandle` structure on `X × Y`. -/
instance instOrientedSingquandleProd {X Y : Type*} [OrientedSingquandle X]
    [OrientedSingquandle Y] : OrientedSingquandle (X × Y) where
  star p q := (star p.1 q.1, star p.2 q.2)
  r₁ p q := (r₁ p.1 q.1, r₁ p.2 q.2); r₂ p q := (r₂ p.1 q.1, r₂ p.2 q.2)
  isOrientedSingquandle :=
    ⟨⟨fun p ↦ Prod.ext (star_self p.1) (star_self p.2),
      fun p q ↦ Prod.ext (star_invol p.1 q.1) (star_invol p.2 q.2),
      fun p q s ↦ Prod.ext (star_right_distrib p.1 q.1 s.1) (star_right_distrib p.2 q.2 s.2)⟩,
     ((Equiv.prodProdProdComm X Y X Y).trans (((pairEquiv X).prodCongr (pairEquiv Y)).trans
       (Equiv.prodProdProdComm X X Y Y))).bijective,
     ⟨fun p q s ↦ Prod.ext (rivb p.1 q.1 s.1) (rivb p.2 q.2 s.2),
      fun p q ↦ Prod.ext (rv_left p.1 q.1) (rv_left p.2 q.2),
      fun p q ↦ Prod.ext (rv_right p.1 q.1) (rv_right p.2 q.2),
      fun p q s ↦ Prod.ext (riva_left p.1 q.1 s.1) (riva_left p.2 q.2 s.2),
      fun p q s ↦ Prod.ext (riva_right p.1 q.1 s.1) (riva_right p.2 q.2 s.2)⟩⟩

@[simp, grind =] theorem mk_star_mk {X Y : Type*} [OrientedSingquandle X] [OrientedSingquandle Y]
    (x₁ x₂ : X) (y₁ y₂ : Y) : star (x₁, y₁) (x₂, y₂) = (star x₁ x₂, star y₁ y₂) := rfl

@[simp, grind =] theorem mk_r₁_mk {X Y : Type*} [OrientedSingquandle X] [OrientedSingquandle Y]
    (x₁ x₂ : X) (y₁ y₂ : Y) : r₁ (x₁, y₁) (x₂, y₂) = (r₁ x₁ x₂, r₁ y₁ y₂) := rfl

@[simp, grind =] theorem mk_r₂_mk {X Y : Type*} [OrientedSingquandle X] [OrientedSingquandle Y]
    (x₁ x₂ : X) (y₁ y₂ : Y) : r₂ (x₁, y₁) (x₂, y₂) = (r₂ x₁ x₂, r₂ y₁ y₂) := rfl

/-- Coordinatewise `Singquandle` structure on `X × Y`. -/
instance instSingquandleProd {X Y : Type*} [Singquandle X] [Singquandle Y] :
    Singquandle (X × Y) where
  isVertexRotational :=
    ⟨fun p q ↦ Prod.ext (r₁_r₂_eq_left p.1 q.1) (r₁_r₂_eq_left p.2 q.2),
     fun p q ↦ Prod.ext (r₂_r₂_r₁_eq_left p.1 q.1) (r₂_r₂_r₁_eq_left p.2 q.2),
     fun p q ↦ Prod.ext (r₂_r₁_eq_right p.1 q.1) (r₂_r₁_eq_right p.2 q.2),
     fun p q ↦ Prod.ext (r₁_r₂_r₁_eq_right p.1 q.1) (r₁_r₂_r₁_eq_right p.2 q.2),
     fun p q ↦ Prod.ext (r₂_r₂_eq_r₁ p.1 q.1) (r₂_r₂_eq_r₁ p.2 q.2),
     fun p q ↦ Prod.ext (r₁_r₁_eq_r₂ p.1 q.1) (r₁_r₁_eq_r₂ p.2 q.2)⟩
end Prod

/-! ### Canonical Constructions and Finite `[Nontrivial]` Benchmarks -/

/-- Swap unoriented singquandle wrapper (`star x y = x`, `r₁ x y = y`, `r₂ x y = x`). -/
@[ext] structure SwapSingquandle (X : Type*) where
  /-- Wraps an element of `X`. -/ ofVal :: /-- Underlying value in `X`. -/ val : X

namespace SwapSingquandle
variable {X : Type*}
@[simp] theorem val_ofVal (x : X) : (ofVal x).val = x := rfl

@[simp] theorem ofVal_val (x : SwapSingquandle X) : ofVal x.val = x := rfl

variable (X) in
/-- Canonical bijection between `PaperLib.Singquandle.SwapSingquandle X` and `X`. -/
@[expose] def equiv : SwapSingquandle X ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `SwapSingquandle X` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (SwapSingquandle X) :=
  (equiv X).symm.injective.nontrivial

/-- `SwapSingquandle X` carries a `Fintype` structure whenever `X` does. -/
instance instFintype [Fintype X] : Fintype (SwapSingquandle X) := Fintype.ofEquiv X (equiv X).symm

/-- `SwapSingquandle X` inherits decidable equality from `X`. -/
instance instDecidableEq [DecidableEq X] : DecidableEq (SwapSingquandle X) := (equiv X).decidableEq

/-- Swap unoriented singquandle instance on `SwapSingquandle X`. -/
instance instSingquandle : Singquandle (SwapSingquandle X) :=
  ofIsSingquandle (fun x _ ↦ x) (fun _ y ↦ y) (fun x _ ↦ x)
    ⟨⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩,
     ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
     ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩⟩

@[simp, grind =] theorem star_eq (x y : SwapSingquandle X) : star x y = x := rfl

@[simp, grind =] theorem r₁_eq (x y : SwapSingquandle X) : r₁ x y = y := rfl

@[simp, grind =] theorem r₂_eq (x y : SwapSingquandle X) : r₂ x y = x := rfl

/-- On any nontrivial carrier `X`, `SwapSingquandle X` satisfies `r₁ ≠ r₂`. -/
theorem r₁_ne_r₂ [Nontrivial X] :
    (r₁ : SwapSingquandle X → SwapSingquandle X → SwapSingquandle X) ≠ r₂ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact fun h ↦ hab (congrArg val (congrFun₂ h (ofVal a) (ofVal b))).symm
end SwapSingquandle

/-- Core identity oriented singquandle (`star x y = y * x⁻¹ * y`, `r₁ x y = x`, `r₂ x y = y`). -/
@[ext] structure CoreIdentitySingquandle (G : Type*) where
  /-- Wraps an element of `G`. -/ ofVal :: /-- Underlying value in `G`. -/ val : G

namespace CoreIdentitySingquandle
variable {G : Type*}
@[simp] theorem val_ofVal (g : G) : (ofVal g).val = g := rfl

@[simp] theorem ofVal_val (x : CoreIdentitySingquandle G) : ofVal x.val = x := rfl

variable (G) in
/-- Canonical bijection between `PaperLib.Singquandle.CoreIdentitySingquandle G` and `G`. -/
@[expose] def equiv : CoreIdentitySingquandle G ≃ G := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `CoreIdentitySingquandle G` is nontrivial whenever `G` is nontrivial. -/
instance instNontrivial [Nontrivial G] : Nontrivial (CoreIdentitySingquandle G) :=
  (equiv G).symm.injective.nontrivial

/-- `CoreIdentitySingquandle G` carries a `Fintype` structure whenever `G` does. -/
instance instFintype [Fintype G] : Fintype (CoreIdentitySingquandle G) :=
  Fintype.ofEquiv G (equiv G).symm

/-- `CoreIdentitySingquandle G` inherits decidable equality from `G`. -/
instance instDecidableEq [DecidableEq G] : DecidableEq (CoreIdentitySingquandle G) :=
  (equiv G).decidableEq

section Group
variable [Group G]
/-- Core identity oriented involutive singquandle structure on `CoreIdentitySingquandle G`. -/
instance instOrientedSingquandle : OrientedSingquandle (CoreIdentitySingquandle G) where
  star x y := ofVal (y.val * x.val⁻¹ * y.val); r₁ x _ := x; r₂ _ y := y
  isOrientedSingquandle := by
    have hq : IsInvolutiveRightQuandle
        (fun x y : CoreIdentitySingquandle G ↦ ofVal (y.val * x.val⁻¹ * y.val)) :=
      ⟨fun _ ↦ CoreIdentitySingquandle.ext (by dsimp; group),
       fun _ _ ↦ CoreIdentitySingquandle.ext (by dsimp; group),
       fun _ _ _ ↦ CoreIdentitySingquandle.ext (by dsimp; group)⟩
    exact IsOrientedSingquandle.of_isHalfTurnInvolutive hq ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      ⟨fun x y z ↦ (hq.2.1 y z).trans (hq.2.1 y x).symm, fun _ _ ↦ rfl,
       fun x y ↦ (hq.2.1 y x).symm, fun x y _ ↦ hq.2.1 x y, fun _ y z ↦ (hq.2.1 z y).symm⟩

@[simp, grind =] theorem star_eq (x y : CoreIdentitySingquandle G) :
    star x y = ofVal (y.val * x.val⁻¹ * y.val) := rfl

@[simp, grind =] theorem r₁_eq (x y : CoreIdentitySingquandle G) : r₁ x y = x := rfl

@[simp, grind =] theorem r₂_eq (x y : CoreIdentitySingquandle G) : r₂ x y = y := rfl

/-- The vertex operations of `CoreIdentitySingquandle G` are half-turn involutive. -/
theorem isHalfTurnInvolutive : IsHalfTurnInvolutive (r₁ (X := CoreIdentitySingquandle G)) r₂ :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Whenever `G` is nontrivial, `CoreIdentitySingquandle G` fails `IsVertexRotational`. -/
theorem not_isVertexRotational [Nontrivial G] :
    ¬ IsVertexRotational (r₁ (X := CoreIdentitySingquandle G)) r₂ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  exact fun h ↦ hab (congrArg val (h.1 (ofVal a) (ofVal b))).symm
end Group
end CoreIdentitySingquandle

section AffineModule
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Affine right quandle operation `affineStar t x y = t • x + (1 - t) • y` on an `R`-module
`M`. -/
@[expose] def affineStar (t : R) (x y : M) : M := t • x + (1 - t) • y

@[grind =] theorem affineStar_apply (t : R) (x y : M) :
    affineStar t x y = t • x + (1 - t) • y := rfl

/-- First affine vertex operation `affineR₁ t B x y = (1 - t - B) • x + (t + B) • y`. -/
@[expose] def affineR₁ (t B : R) (x y : M) : M := (1 - t - B) • x + (t + B) • y

@[grind =] theorem affineR₁_apply (t B : R) (x y : M) :
    affineR₁ t B x y = (1 - t - B) • x + (t + B) • y := rfl

/-- Second affine vertex operation `affineR₂ B x y = (1 - B) • x + B • y`. -/
@[expose] def affineR₂ (B : R) (x y : M) : M := (1 - B) • x + B • y

@[grind =] theorem affineR₂_apply (B : R) (x y : M) : affineR₂ B x y = (1 - B) • x + B • y :=
  rfl

private lemma affine_comb₂ (a b c d e f : R) (x y : M) :
    a • (c • x + d • y) + b • (e • x + f • y) = (a * c + b * e) • x + (a * d + b * f) • y := by
  simp only [smul_add, ← mul_smul, add_smul]; abel

private lemma affine_comb₂_y (a b c d : R) (x y : M) :
    a • (c • x + d • y) + b • y = (a * c) • x + (a * d + b) • y := by
  simp only [smul_add, ← mul_smul, add_smul]; abel

private lemma affine_comb₂_x (a b c d : R) (x y : M) :
    a • (c • x + d • y) + b • x = (a * c + b) • x + (a * d) • y := by
  simp only [smul_add, ← mul_smul, add_smul]; abel

private lemma affine_comb₂_right (a b c d : R) (x y : M) :
    a • y + b • (c • x + d • y) = (b * c) • x + (a + b * d) • y := by
  simp only [smul_add, ← mul_smul, add_smul]; abel

private lemma affine_comb₂_swap (a b c d : R) (x y : M) :
    a • (c • y + d • x) + b • x = (a * d + b) • x + (a * c) • y := by
  simp only [smul_add, ← mul_smul, add_smul]; abel

private lemma affine_eq_left {a b : R} (ha : a = 1) (hb : b = 0) (x y : M) : a • x + b • y = x := by
  rw [ha, hb, one_smul, zero_smul, add_zero]

private lemma affine_eq_right {a b : R} (ha : a = 0) (hb : b = 1) (x y : M) :
    a • x + b • y = y := by rw [ha, hb, zero_smul, one_smul, zero_add]

private lemma affine_comb₂_eq {a₁ b₁ a₂ b₂ : R} (ha : a₁ = a₂) (hb : b₁ = b₂) (x y : M) :
    a₁ • x + b₁ • y = a₂ • x + b₂ • y := by rw [ha, hb]

private lemma affine_comb₃_eq {a₁ b₁ c₁ a₂ b₂ c₂ : R} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    (x y z : M) : a₁ • x + b₁ • y + c₁ • z = a₂ • x + b₂ • y + c₂ • z := by rw [ha, hb, hc]

/-- Whenever `t ^ 2 = 1` in `R`, `affineStar t` defines a right-acting involutive quandle on `M`. -/
theorem isInvolutiveRightQuandle_affineStar {t : R} (ht : t ^ 2 = 1) :
    IsInvolutiveRightQuandle (affineStar t : M → M → M) := by
  refine ⟨fun x ↦ by simp only [affineStar_apply, ← add_smul, add_sub_cancel, one_smul],
    fun x y ↦ by
      simp only [affineStar_apply, affine_comb₂_y]
      exact affine_eq_left (by linear_combination ht) (by linear_combination -ht) x y,
    fun x y z ↦ ?_⟩
  simp only [affineStar_apply, smul_add, ← mul_smul]
  have h2 : (1 - t) • z = (t * (1 - t)) • z + ((1 - t) * (1 - t)) • z := by
    rw [← add_smul]; congr 1; ring
  rw [h2, show t * (1 - t) = (1 - t) * t by ring]; abel

/-- Whenever `t ^ 2 = 1` and `B * (1 + t) = 0`, `(affineR₁ t B, affineR₂ B)` is half-turn
involutive on `M`. -/
theorem isHalfTurnInvolutive_affine {t B : R} (ht : t ^ 2 = 1) (hBt : B * (1 + t) = 0) :
    IsHalfTurnInvolutive (affineR₁ t B : M → M → M) (affineR₂ B) :=
  ⟨fun x y ↦ by
     simp only [affineR₁_apply, affineR₂_apply, affine_comb₂]
     exact affine_eq_left (by linear_combination -hBt) (by linear_combination hBt) x y,
   fun x y ↦ by
     simp only [affineR₁_apply, affineR₂_apply, affine_comb₂]
     exact affine_eq_right (by linear_combination -ht - hBt) (by linear_combination ht + hBt) x y⟩

/-- Whenever `t ^ 2 = 1` and `B * (1 + t) = 0`, `(affineStar t, affineR₁ t B, affineR₂ B)`
satisfies `IsSingquandleR45` on `M`. -/
theorem isSingquandleR45_affine {t B : R} (ht : t ^ 2 = 1) (hBt : B * (1 + t) = 0) :
    IsSingquandleR45 (affineStar t : M → M → M) (affineR₁ t B) (affineR₂ B) := by
  refine ⟨fun x y z ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [affineStar_apply, affineR₁_apply, affineR₂_apply, smul_add, ← mul_smul]
    have hx : ((1 - t) * (1 - B)) • x = (t * (1 - t)) • x + ((1 - t) * (1 - t - B)) • x := by
      rw [← add_smul]; congr 1; ring
    have hz : (t * (1 - t)) • z + ((1 - t) * B) • z = ((1 - t) * (t + B)) • z := by
      rw [← add_smul]; congr 1; ring
    rw [hx, ← hz]; abel
  · simp only [affineStar_apply, affineR₁_apply, affineR₂_apply, affine_comb₂_swap]
    exact affine_comb₂_eq (by linear_combination -hBt) (by linear_combination hBt) x y
  · simp only [affineStar_apply, affineR₁_apply, affineR₂_apply, affine_comb₂_swap, affine_comb₂]
    exact affine_comb₂_eq (by linear_combination -t * ht - hBt)
      (by linear_combination t * ht + hBt) x y
  · simp only [affineStar_apply, affineR₁_apply]
    have hl : t • ((1 - t - B) • (t • x + (1 - t) • y) + (t + B) • z) + (1 - t) • y =
        (t * ((1 - t - B) * t)) • x + (t * ((1 - t - B) * (1 - t)) + (1 - t)) • y +
        (t * (t + B)) • z := by simp only [smul_add, ← mul_smul, mul_add, add_smul]; abel
    have hr : (1 - t - B) • x + (t + B) • (t • z + (1 - t) • y) = (1 - t - B) • x +
        ((t + B) * (1 - t)) • y + ((t + B) * t) • z := by simp only [smul_add, ← mul_smul]; abel
    rw [hl, hr]
    exact affine_comb₃_eq (by linear_combination (1 - t - B) * ht)
      (by linear_combination -(1 - t - B) * ht) (by ring) x y z
  · simp only [affineStar_apply, affineR₂_apply]
    have hl : (1 - B) • (t • x + (1 - t) • y) + B • z =
        ((1 - B) * t) • x + ((1 - B) * (1 - t)) • y + B • z := by simp only [smul_add, ← mul_smul]
    have hr : t • ((1 - B) • x + B • (t • z + (1 - t) • y)) + (1 - t) • y = (t * (1 - B)) • x +
        (t * (B * (1 - t)) + (1 - t)) • y + (t * (B * t)) • z := by
      simp only [smul_add, ← mul_smul, add_smul]; abel
    rw [hl, hr]
    exact affine_comb₃_eq (by ring) (by linear_combination B * ht)
      (by linear_combination -B * ht) x y z

/-- At `t = -1`, `affineStar (-1)` is a right-acting involutive quandle on every `R`-module `M`. -/
theorem isInvolutiveRightQuandle_affineStar_neg_one :
    IsInvolutiveRightQuandle (affineStar (-1 : R) : M → M → M) :=
  isInvolutiveRightQuandle_affineStar (by ring)

/-- At `t = -1` and arbitrary `B : R`, `(affineR₁ (-1) B, affineR₂ B)` is half-turn involutive. -/
theorem isHalfTurnInvolutive_affine_neg_one (B : R) :
    IsHalfTurnInvolutive (affineR₁ (-1 : R) B : M → M → M) (affineR₂ B) :=
  isHalfTurnInvolutive_affine (by ring) (by ring)

/-- At `t = -1` and arbitrary `B : R`, `(affineStar (-1), affineR₁ (-1) B, affineR₂ B)` satisfies
`IsSingquandleR45` on every `R`-module `M`. -/
theorem isSingquandleR45_affine_neg_one (B : R) :
    IsSingquandleR45 (affineStar (-1 : R) : M → M → M) (affineR₁ (-1) B) (affineR₂ B) :=
  isSingquandleR45_affine (by ring) (by ring)

/-- At `t = -1` and arbitrary `B : R`, `(affineStar (-1), affineR₁ (-1) B, affineR₂ B)` forms an
oriented involutive singquandle on every `R`-module `M`. -/
theorem isOrientedSingquandle_affine_neg_one (B : R) :
    IsOrientedSingquandle (affineStar (-1 : R) : M → M → M) (affineR₁ (-1) B) (affineR₂ B) :=
  IsOrientedSingquandle.of_isHalfTurnInvolutive isInvolutiveRightQuandle_affineStar_neg_one
    (isHalfTurnInvolutive_affine_neg_one B) (isSingquandleR45_affine_neg_one B)

/-- Whenever `t ^ 2 = 1`, `B * (1 + t) = 0`, and `(1 - B) ^ 2 = t`, `(affineR₁ t B, affineR₂ B)`
satisfies all six planar vertex-rotation identities on `M`. -/
theorem isVertexRotational_affine {t B : R} (ht : t ^ 2 = 1) (hBt : B * (1 + t) = 0)
    (hB : (1 - B) ^ 2 = t) : IsVertexRotational (affineR₁ t B : M → M → M) (affineR₂ B) := by
  have hh := isHalfTurnInvolutive_affine (M := M) ht hBt
  refine ⟨fun x y ↦ ?_, hh.1, fun x y ↦ ?_, hh.2, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [affineR₁_apply, affineR₂_apply, affine_comb₂_right]
    exact affine_eq_left (by linear_combination -hB - hBt) (by linear_combination hB + hBt) x y
  · simp only [affineR₁_apply, affineR₂_apply, affine_comb₂_x]
    exact affine_eq_right (by linear_combination hB + hBt) (by linear_combination -hB - hBt) x y
  · simp only [affineR₁_apply, affineR₂_apply, affine_comb₂_right]
    exact affine_comb₂_eq (by linear_combination -hB) (by linear_combination hB) x y
  · simp only [affineR₁_apply, affineR₂_apply, affine_comb₂_x]
    exact affine_comb₂_eq (by linear_combination ht + 2 * hBt + hB)
      (by linear_combination -ht - 2 * hBt - hB) x y

/-- Churchill--Elhamdadi--Hajij--Nelson affine singquandle theorem on any `R`-module `M`. -/
theorem isSingquandle_affine {t B : R} (ht : t ^ 2 = 1) (hBt : B * (1 + t) = 0)
    (hB : (1 - B) ^ 2 = t) :
    IsSingquandle (affineStar t : M → M → M) (affineR₁ t B) (affineR₂ B) :=
  ⟨isInvolutiveRightQuandle_affineStar ht, isVertexRotational_affine ht hBt hB,
    isSingquandleR45_affine ht hBt⟩

/-- Exact characterization on `M = R` at `t = -1`: `IsSingquandle ... ↔ (1 - B) ^ 2 = -1`. -/
theorem isSingquandle_affine_neg_one_iff (B : R) :
    IsSingquandle (affineStar (-1 : R) : R → R → R) (affineR₁ (-1) B) (affineR₂ B) ↔
      (1 - B) ^ 2 = (-1 : R) := by
  refine ⟨fun h ↦ ?_, fun hB ↦ isSingquandle_affine (by ring) (by ring) hB⟩
  have h5 := h.2.1.2.2.2.2.1 (1 : R) (0 : R)
  simp only [affineR₁_apply, affineR₂_apply, smul_eq_mul, mul_one, mul_zero, add_zero,
    zero_add] at h5
  linear_combination -h5

/-- On `ZMod 5` at `t = -1`, the affine operations form a singquandle iff `B = 3` or `B = 4`. -/
theorem isSingquandle_affine_zmod5_iff (B : ZMod 5) :
    IsSingquandle (affineStar (-1 : ZMod 5) : ZMod 5 → ZMod 5 → ZMod 5)
      (affineR₁ (-1) B) (affineR₂ B) ↔ B = 3 ∨ B = 4 := by
  rw [isSingquandle_affine_neg_one_iff]; revert B; decide
end AffineModule

/-- Concrete $5$-element unoriented singquandle on `ZMod 5` (`t = -1`, `B = 3`). -/
@[ext] structure ZMod5Singquandle where
  /-- Wraps `ZMod 5`. -/ ofVal :: /-- Underlying `ZMod 5` value. -/ val : ZMod 5

namespace ZMod5Singquandle
@[simp] theorem val_ofVal (x : ZMod 5) : (ofVal x).val = x := rfl

@[simp] theorem ofVal_val (x : ZMod5Singquandle) : ofVal x.val = x := rfl

/-- Canonical equivalence between `ZMod5Singquandle` and `ZMod 5`. -/
@[expose] def equiv : ZMod5Singquandle ≃ ZMod 5 := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `ZMod5Singquandle` is inhabited by `ofVal 0`. -/
instance instInhabited : Inhabited ZMod5Singquandle := ⟨ofVal 0⟩

/-- Decidable equality on `ZMod5Singquandle`. -/
instance instDecidableEq : DecidableEq ZMod5Singquandle := equiv.decidableEq

/-- `ZMod5Singquandle` is nontrivial (`ofVal 0 ≠ ofVal 1`). -/
instance instNontrivial : Nontrivial ZMod5Singquandle :=
  ⟨⟨ofVal 0, ofVal 1, fun h ↦ absurd (congrArg val h) (by decide)⟩⟩

/-- `ZMod5Singquandle` carries a `Fintype` structure of cardinality `5`. -/
instance instFintype : Fintype ZMod5Singquandle := Fintype.ofEquiv (ZMod 5) equiv.symm

/-- Unoriented `Singquandle` instance on `ZMod5Singquandle` (`t = -1`, `B = 3`). -/
instance instSingquandle : Singquandle ZMod5Singquandle :=
  ofIsSingquandle (fun x y ↦ ofVal (affineStar (-1 : ZMod 5) x.val y.val))
    (fun x y ↦ ofVal (affineR₁ (-1 : ZMod 5) (3 : ZMod 5) x.val y.val))
    (fun x y ↦ ofVal (affineR₂ (3 : ZMod 5) x.val y.val))
    (by exact (isSingquandle_affine (t := (-1 : ZMod 5)) (B := (3 : ZMod 5))
      (by decide) (by decide) (by decide)).of_equiv equiv)

@[simp, grind =] theorem star_eq (x y : ZMod5Singquandle) :
    star x y = ofVal (affineStar (-1 : ZMod 5) x.val y.val) := rfl

@[simp, grind =] theorem r₁_eq (x y : ZMod5Singquandle) :
    r₁ x y = ofVal (affineR₁ (-1 : ZMod 5) (3 : ZMod 5) x.val y.val) := rfl

@[simp, grind =] theorem r₂_eq (x y : ZMod5Singquandle) :
    r₂ x y = ofVal (affineR₂ (3 : ZMod 5) x.val y.val) := rfl

/-- The quandle operation `star` on `ZMod5Singquandle` is not trivial (`star ≠ fun x _ ↦ x`). -/
theorem star_ne_fst :
    (star : ZMod5Singquandle → ZMod5Singquandle → ZMod5Singquandle) ≠ fun x _ ↦ x := fun h ↦ by
  have h01 := congrArg val (congrFun₂ h (ofVal 0) (ofVal 1))
  simp only [star_eq, val_ofVal, affineStar_apply] at h01; exact absurd h01 (by decide)

/-- The quandle operation `star` on `ZMod5Singquandle` is not a constant map. -/
theorem not_exists_star_eq_const :
    ¬ ∃ c : ZMod5Singquandle, ∀ x y : ZMod5Singquandle, star x y = c := fun ⟨c, hc⟩ ↦
  absurd (congrArg val ((star_self (ofVal 0)).symm.trans
    ((hc _ _).trans ((hc _ _).symm.trans (star_self (ofVal 1)))))) (by decide)

/-- On `ZMod5Singquandle`, the two singular-vertex operations satisfy `r₁ ≠ r₂`. -/
theorem r₁_ne_r₂ : (r₁ : ZMod5Singquandle → ZMod5Singquandle → ZMod5Singquandle) ≠ r₂ := fun h ↦ by
  have h01 := congrArg val (congrFun₂ h (ofVal 0) (ofVal 1))
  simp only [r₁_eq, r₂_eq, val_ofVal, affineR₁_apply, affineR₂_apply] at h01
  exact absurd h01 (by decide)
end ZMod5Singquandle

/-- Concrete $6$-element polynomial oriented involutive singquandle on `ZMod 6`
(Ceniceros--Churchill--Elhamdadi--Hajij): `star x y = -x + 2 * y`, `r₁ x y = x + 3`,
`r₂ x y = 3 * x ^ 2 + 3 * x + y + 3`. -/
@[ext] structure ZMod6CCEH where
  /-- Wraps `ZMod 6`. -/ ofVal :: /-- Underlying `ZMod 6` value. -/ val : ZMod 6

namespace ZMod6CCEH
@[simp] theorem val_ofVal (x : ZMod 6) : (ofVal x).val = x := rfl

@[simp] theorem ofVal_val (x : ZMod6CCEH) : ofVal x.val = x := rfl

/-- Canonical equivalence between `ZMod6CCEH` and `ZMod 6`. -/
@[expose] def equiv : ZMod6CCEH ≃ ZMod 6 := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `ZMod6CCEH` is inhabited by `ofVal 0`. -/
instance instInhabited : Inhabited ZMod6CCEH := ⟨ofVal 0⟩

/-- Decidable equality on `ZMod6CCEH`. -/
instance instDecidableEq : DecidableEq ZMod6CCEH := equiv.decidableEq

/-- `ZMod6CCEH` is nontrivial (`ofVal 0 ≠ ofVal 1`). -/
instance instNontrivial : Nontrivial ZMod6CCEH :=
  ⟨⟨ofVal 0, ofVal 1, fun h ↦ absurd (congrArg val h) (by decide)⟩⟩

/-- `ZMod6CCEH` carries a `Fintype` structure of cardinality `6`. -/
instance instFintype : Fintype ZMod6CCEH := Fintype.ofEquiv (ZMod 6) equiv.symm

/-- Oriented involutive singquandle instance on `ZMod6CCEH`. -/
instance instOrientedSingquandle : OrientedSingquandle ZMod6CCEH where
  star x y := ofVal (-x.val + 2 * y.val); r₁ x _ := ofVal (x.val + 3)
  r₂ x y := ofVal (3 * x.val ^ 2 + 3 * x.val + y.val + 3)
  isOrientedSingquandle := by
    exact IsOrientedSingquandle.of_isHalfTurnInvolutive
      ((by decide : IsInvolutiveRightQuandle (fun x y : ZMod 6 ↦ -x + 2 * y)).of_equiv equiv)
      ((by decide : IsHalfTurnInvolutive (fun x _ : ZMod 6 ↦ x + 3)
        (fun x y : ZMod 6 ↦ 3 * x ^ 2 + 3 * x + y + 3)).of_equiv equiv)
      ((by decide : IsSingquandleR45 (fun x y : ZMod 6 ↦ -x + 2 * y)
        (fun x _ : ZMod 6 ↦ x + 3) (fun x y : ZMod 6 ↦ 3 * x ^ 2 + 3 * x + y + 3)).of_equiv equiv)

@[simp, grind =] theorem star_eq (x y : ZMod6CCEH) : star x y = ofVal (-x.val + 2 * y.val) := rfl

@[simp, grind =] theorem r₁_eq (x y : ZMod6CCEH) : r₁ x y = ofVal (x.val + 3) := rfl

@[simp, grind =] theorem r₂_eq (x y : ZMod6CCEH) :
    r₂ x y = ofVal (3 * x.val ^ 2 + 3 * x.val + y.val + 3) := rfl

/-- The vertex operations of `ZMod6CCEH` satisfy $180^\circ$ half-turn involutivity. -/
theorem isHalfTurnInvolutive : IsHalfTurnInvolutive (r₁ (X := ZMod6CCEH)) r₂ :=
  (by decide : IsHalfTurnInvolutive (fun x _ : ZMod 6 ↦ x + 3)
    (fun x y : ZMod 6 ↦ 3 * x ^ 2 + 3 * x + y + 3)).of_equiv equiv

/-- `ZMod6CCEH` does not satisfy the $90^\circ$ planar vertex-rotation identities. -/
theorem not_isVertexRotational : ¬ IsVertexRotational (r₁ (X := ZMod6CCEH)) r₂ := fun h ↦ by
  have h01 := congrArg val (h.1 (ofVal 0) (ofVal 1))
  simp only [r₁_eq, r₂_eq, val_ofVal] at h01; exact absurd h01 (by decide)

/-- On `ZMod6CCEH`, the two vertex operations satisfy `r₁ ≠ r₂`. -/
theorem r₁_ne_r₂ : (r₁ : ZMod6CCEH → ZMod6CCEH → ZMod6CCEH) ≠ r₂ := fun h ↦ by
  have h01 := congrArg val (congrFun₂ h (ofVal 0) (ofVal 1))
  simp only [r₁_eq, r₂_eq, val_ofVal] at h01; exact absurd h01 (by decide)
end ZMod6CCEH
end Singquandle

end PaperLib
end
