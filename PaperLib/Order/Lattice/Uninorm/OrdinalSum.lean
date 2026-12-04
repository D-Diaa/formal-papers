module

public import PaperLib.Order.Lattice.Uninorm.Defs

import PaperLib.Order.Lattice.Uninorm.Operators
import Mathlib.Order.Fin.Basic

/-!
# Ordinal-Sum Extensions and Saminger's Characterization Theorem on Bounded Lattices

This module develops Saminger's (2006) ordinal-sum extensions of triangular norms (t-norms) and
triangular conorms (t-conorms) from principal filters `[b, ⊤]` and principal ideals `[⊥, a]` to an
arbitrary bounded lattice `L`, together with the order-duality bridge between the two
constructions, sufficiency for single t-norms and t-conorms, Saminger's necessary-and-sufficient
incomparability characterization, and concrete failure witnesses on the Boolean cube
`(Bool × Bool) × Bool`.

## Main definitions

- `PaperLib.Lattice.ordinalSumTNorm`, `PaperLib.Lattice.ordinalSumTConorm`: ordinal-sum extensions
  $T_1^*(V)$ (extending $V$ on `Set.Ici b` by binary meet outside) and $S_1^*(W)$ (extending $W$
  on `Set.Iic a` by binary join outside).
- `PaperLib.Lattice.dualIicOp`, `PaperLib.Lattice.dualIciOp`: order-duality transport of binary
  operations between `Set.Iic a` and `Set.Ici (OrderDual.toDual a)`, and between `Set.Ici b` and
  `Set.Iic (OrderDual.toDual b)`.

## Main results

- `PaperLib.Lattice.ordinalSumTNorm_comm`, `PaperLib.Lattice.ordinalSumTNorm_top_left`,
  `PaperLib.Lattice.ordinalSumTNorm_top_right`, `PaperLib.Lattice.ordinalSumTConorm_comm`,
  `PaperLib.Lattice.ordinalSumTConorm_bot_left`, `PaperLib.Lattice.ordinalSumTConorm_bot_right`:
  commutativity and boundary neutrality lemmas for ordinal-sum extensions.
- `PaperLib.Lattice.dualOp_ordinalSumTConorm`, `PaperLib.Lattice.dualOp_ordinalSumTNorm`,
  `PaperLib.Lattice.isTNorm_dualIicOp_iff`, `PaperLib.Lattice.isTConorm_dualIciOp_iff`: exact
  order-duality identities identifying `dualOp (ordinalSumTConorm a W)` with `ordinalSumTNorm` on
  `Lᵒᵈ` and `dualOp (ordinalSumTNorm b V)` with `ordinalSumTConorm` on `Lᵒᵈ`.
- `PaperLib.Lattice.isTConorm_ordinalSumTConorm_of_incomp`,
  `PaperLib.Lattice.isTNorm_ordinalSumTNorm_of_incomp`: sufficiency of Saminger's incomparability
  condition for a single t-conorm on `Set.Iic a` or t-norm on `Set.Ici b`.
- `PaperLib.Lattice.forall_isTConorm_ordinalSumTConorm_iff`,
  `PaperLib.Lattice.forall_isTNorm_ordinalSumTNorm_iff`: Saminger's characterization theorem
  equating universal extendability over all t-conorms on `Set.Iic a` (respectively all t-norms on
  `Set.Ici b`) with the incomparability condition between $I_a$ and $(\bot, a]$ (respectively
  between $I_b$ and $[b, \top)$).
- `PaperLib.Lattice.exists_not_isTConorm_ordinalSumTConorm_bool_cube`,
  `PaperLib.Lattice.exists_not_isTNorm_ordinalSumTNorm_bool_cube`: concrete failure witnesses on the
  Boolean cube `(Bool × Bool) × Bool`.

## References

- S. Saminger-Platz, *On ordinal sums of triangular norms on bounded lattices*, Fuzzy Sets and
  Systems **157** (2006), 1403–1416, `doi:10.1016/j.fss.2005.12.021`.
- J. Medina, *Characterizing when an ordinal sum of t-norms is a t-norm on bounded lattices*,
  Fuzzy Sets and Systems (2012), `doi:10.1016/j.fss.2012.03.002`.
- E. P. Klement, R. Mesiar, and E. Pap, *Triangular Norms*, Trends in Logic **8**, Kluwer Academic
  Publishers, Dordrecht, 2000, `doi:10.1007/978-94-015-9540-7`.
- C. Alsina, M. J. Frank, and B. Schweizer, *Associative Functions: Triangular Norms and Copulas*,
  World Scientific, Hackensack, NJ, 2006, `doi:10.1142/6036`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`.

## Tags

ordinal sum, t-norm, t-conorm, uninorm, bounded lattice, incomparability, Saminger theorem
-/

public section

namespace PaperLib.Lattice

/-! ### 1. Ordinal-Sum Extensions of t-Norms and t-Conorms -/

section OrdinalSumDefs

/-- The **ordinal-sum extension** $T_1^*(V) : L \to L \to L$ of a binary operation
`V : Set.Ici b → Set.Ici b → Set.Ici b` on the principal filter $[b, \infty)$ of a lattice
`L`: equals `V x y` when `b ≤ x` and `b ≤ y`, and `x ⊓ y` otherwise. -/
@[expose] noncomputable def ordinalSumTNorm {L : Type*} [Lattice L] (b : L)
    (V : Set.Ici b → Set.Ici b → Set.Ici b) (x y : L) : L := by
  classical
  exact if hx : b ≤ x then if hy : b ≤ y then (V ⟨x, hx⟩ ⟨y, hy⟩ : L) else x ⊓ y else x ⊓ y

section BasicTNormAPI

variable {L : Type*} [Lattice L]

@[simp, grind =]
lemma ordinalSumTNorm_of_le {b : L} {V : Set.Ici b → Set.Ici b → Set.Ici b} {x y : L}
    (hx : b ≤ x) (hy : b ≤ y) :
    ordinalSumTNorm b V x y = (V ⟨x, hx⟩ ⟨y, hy⟩ : L) := by
  classical simp [ordinalSumTNorm, hx, hy]

@[simp, grind =]
lemma ordinalSumTNorm_of_not_le_left {b : L} {V : Set.Ici b → Set.Ici b → Set.Ici b} {x y : L}
    (hx : ¬ b ≤ x) :
    ordinalSumTNorm b V x y = x ⊓ y := by
  classical simp [ordinalSumTNorm, hx]

@[simp, grind =]
lemma ordinalSumTNorm_of_not_le_right {b : L} {V : Set.Ici b → Set.Ici b → Set.Ici b} {x y : L}
    (hy : ¬ b ≤ y) :
    ordinalSumTNorm b V x y = x ⊓ y := by
  classical
  by_cases hx : b ≤ x <;> simp [ordinalSumTNorm, hx, hy]

/-- Commutativity of `ordinalSumTNorm b V` whenever `V` is commutative on `Set.Ici b`. -/
lemma ordinalSumTNorm_comm {b : L} {V : Set.Ici b → Set.Ici b → Set.Ici b}
    (hcomm : ∀ u v, V u v = V v u) (x y : L) :
    ordinalSumTNorm b V x y = ordinalSumTNorm b V y x := by
  by_cases hx : b ≤ x
  · by_cases hy : b ≤ y
    · rw [ordinalSumTNorm_of_le hx hy, ordinalSumTNorm_of_le hy hx, hcomm]
    · rw [ordinalSumTNorm_of_not_le_right hy, ordinalSumTNorm_of_not_le_left hy, inf_comm]
  · rw [ordinalSumTNorm_of_not_le_left hx, ordinalSumTNorm_of_not_le_right hx, inf_comm]

/-- Left neutrality of `⊤` for `ordinalSumTNorm b V` when `⊤` is a left neutral element of `V` on
`Set.Ici b`. -/
lemma ordinalSumTNorm_top_left [OrderTop L] {b : L} {V : Set.Ici b → Set.Ici b → Set.Ici b}
    (htop : ∀ u : Set.Ici b, V ⊤ u = u) (x : L) :
    ordinalSumTNorm b V ⊤ x = x := by
  by_cases hx : b ≤ x
  · rw [ordinalSumTNorm_of_le le_top hx]
    exact congrArg Subtype.val (htop ⟨x, hx⟩)
  · rw [ordinalSumTNorm_of_not_le_right hx, top_inf_eq]

/-- Right neutrality of `⊤` for `ordinalSumTNorm b V` when `⊤` is a right neutral element of `V` on
`Set.Ici b`. -/
lemma ordinalSumTNorm_top_right [OrderTop L] {b : L} {V : Set.Ici b → Set.Ici b → Set.Ici b}
    (htop : ∀ u : Set.Ici b, V u ⊤ = u) (x : L) :
    ordinalSumTNorm b V x ⊤ = x := by
  by_cases hx : b ≤ x
  · rw [ordinalSumTNorm_of_le hx le_top]
    exact congrArg Subtype.val (htop ⟨x, hx⟩)
  · rw [ordinalSumTNorm_of_not_le_left hx, inf_top_eq]

end BasicTNormAPI

/-- The **ordinal-sum extension** $S_1^*(W) : L \to L \to L$ of a binary operation
`W : Set.Iic a → Set.Iic a → Set.Iic a` on the principal ideal $(-\infty, a]$ of a lattice
`L`: equals `W x y` when `x ≤ a` and `y ≤ a`, and `x ⊔ y` otherwise. -/
@[expose] noncomputable def ordinalSumTConorm {L : Type*} [Lattice L] (a : L)
    (W : Set.Iic a → Set.Iic a → Set.Iic a) (x y : L) : L := by
  classical
  exact if hx : x ≤ a then if hy : y ≤ a then (W ⟨x, hx⟩ ⟨y, hy⟩ : L) else x ⊔ y else x ⊔ y

section BasicTConormAPI

variable {L : Type*} [Lattice L]

@[simp, grind =]
lemma ordinalSumTConorm_of_le {a : L} {W : Set.Iic a → Set.Iic a → Set.Iic a} {x y : L}
    (hx : x ≤ a) (hy : y ≤ a) :
    ordinalSumTConorm a W x y = (W ⟨x, hx⟩ ⟨y, hy⟩ : L) := by
  classical simp [ordinalSumTConorm, hx, hy]

@[simp, grind =]
lemma ordinalSumTConorm_of_not_le_left {a : L} {W : Set.Iic a → Set.Iic a → Set.Iic a} {x y : L}
    (hx : ¬ x ≤ a) :
    ordinalSumTConorm a W x y = x ⊔ y := by
  classical simp [ordinalSumTConorm, hx]

@[simp, grind =]
lemma ordinalSumTConorm_of_not_le_right {a : L} {W : Set.Iic a → Set.Iic a → Set.Iic a} {x y : L}
    (hy : ¬ y ≤ a) :
    ordinalSumTConorm a W x y = x ⊔ y := by
  classical
  by_cases hx : x ≤ a <;> simp [ordinalSumTConorm, hx, hy]

/-- Commutativity of `ordinalSumTConorm a W` whenever `W` is commutative on `Set.Iic a`. -/
lemma ordinalSumTConorm_comm {a : L} {W : Set.Iic a → Set.Iic a → Set.Iic a}
    (hcomm : ∀ u v, W u v = W v u) (x y : L) :
    ordinalSumTConorm a W x y = ordinalSumTConorm a W y x := by
  by_cases hx : x ≤ a
  · by_cases hy : y ≤ a
    · rw [ordinalSumTConorm_of_le hx hy, ordinalSumTConorm_of_le hy hx, hcomm]
    · rw [ordinalSumTConorm_of_not_le_right hy, ordinalSumTConorm_of_not_le_left hy, sup_comm]
  · rw [ordinalSumTConorm_of_not_le_left hx, ordinalSumTConorm_of_not_le_right hx, sup_comm]

/-- Left neutrality of `⊥` for `ordinalSumTConorm a W` when `⊥` is a left neutral element of `W` on
`Set.Iic a`. -/
lemma ordinalSumTConorm_bot_left [OrderBot L] {a : L} {W : Set.Iic a → Set.Iic a → Set.Iic a}
    (hbot : ∀ u : Set.Iic a, W ⊥ u = u) (x : L) :
    ordinalSumTConorm a W ⊥ x = x := by
  by_cases hx : x ≤ a
  · rw [ordinalSumTConorm_of_le bot_le hx]
    exact congrArg Subtype.val (hbot ⟨x, hx⟩)
  · rw [ordinalSumTConorm_of_not_le_right hx, bot_sup_eq]

/-- Right neutrality of `⊥` for `ordinalSumTConorm a W` when `⊥` is a right neutral element of `W`
on `Set.Iic a`. -/
lemma ordinalSumTConorm_bot_right [OrderBot L] {a : L} {W : Set.Iic a → Set.Iic a → Set.Iic a}
    (hbot : ∀ u : Set.Iic a, W u ⊥ = u) (x : L) :
    ordinalSumTConorm a W x ⊥ = x := by
  by_cases hx : x ≤ a
  · rw [ordinalSumTConorm_of_le hx bot_le]
    exact congrArg Subtype.val (hbot ⟨x, hx⟩)
  · rw [ordinalSumTConorm_of_not_le_left hx, sup_bot_eq]

end BasicTConormAPI

end OrdinalSumDefs

/-! ### 2. Order Duality Bridge -/

section OrdinalSumDuality

section PreorderDuality

variable {L : Type*} [Preorder L]

/-- Transport of a binary operation `W` on `Set.Iic a` along `(Set.Iic a)ᵒᵈ ≃o Set.Ici (toDual a)`
to a binary operation on `Set.Ici (OrderDual.toDual a)` in `Lᵒᵈ`. -/
@[expose] def dualIicOp (a : L) (W : Set.Iic a → Set.Iic a → Set.Iic a) :
    Set.Ici (OrderDual.toDual a) → Set.Ici (OrderDual.toDual a) → Set.Ici (OrderDual.toDual a) :=
  fun x y ↦
    orderDualIicIsoIci a (dualOp W ((orderDualIicIsoIci a).symm x) ((orderDualIicIsoIci a).symm y))

@[simp, grind =]
lemma coe_dualIicOp_apply (a : L) (W : Set.Iic a → Set.Iic a → Set.Iic a)
    (x y : Set.Ici (OrderDual.toDual a)) :
    (dualIicOp a W x y : Lᵒᵈ) =
      OrderDual.toDual
        (W ⟨OrderDual.ofDual x.1, x.2⟩ ⟨OrderDual.ofDual y.1, y.2⟩ : L) := rfl

/-- Transport of a binary operation `V` on `Set.Ici b` along `(Set.Ici b)ᵒᵈ ≃o Set.Iic (toDual b)`
to a binary operation on `Set.Iic (OrderDual.toDual b)` in `Lᵒᵈ`. -/
@[expose] def dualIciOp (b : L) (V : Set.Ici b → Set.Ici b → Set.Ici b) :
    Set.Iic (OrderDual.toDual b) → Set.Iic (OrderDual.toDual b) → Set.Iic (OrderDual.toDual b) :=
  fun x y ↦
    orderDualIciIsoIic b (dualOp V ((orderDualIciIsoIic b).symm x) ((orderDualIciIsoIic b).symm y))

@[simp, grind =]
lemma coe_dualIciOp_apply (b : L) (V : Set.Ici b → Set.Ici b → Set.Ici b)
    (x y : Set.Iic (OrderDual.toDual b)) :
    (dualIciOp b V x y : Lᵒᵈ) =
      OrderDual.toDual
        (V ⟨OrderDual.ofDual x.1, x.2⟩ ⟨OrderDual.ofDual y.1, y.2⟩ : L) := rfl

/-- Inverse transport from `Set.Iic (OrderDual.toDual b)` in `Lᵒᵈ` back to `Set.Ici b` in `L`. -/
private def unDualIciOp (b : L)
    (W : Set.Iic (OrderDual.toDual b) → Set.Iic (OrderDual.toDual b) →
      Set.Iic (OrderDual.toDual b)) :
    Set.Ici b → Set.Ici b → Set.Ici b :=
  fun x y ↦ OrderDual.ofDual
    ((orderDualIciIsoIic b).symm (W (orderDualIciIsoIic b (OrderDual.toDual x))
      (orderDualIciIsoIic b (OrderDual.toDual y))))

private lemma dualIciOp_unDualIciOp (b : L)
    (W : Set.Iic (OrderDual.toDual b) → Set.Iic (OrderDual.toDual b) →
      Set.Iic (OrderDual.toDual b)) :
    dualIciOp b (unDualIciOp b W) = W := by
  funext x y
  exact Subtype.ext rfl

end PreorderDuality

section BoundedLatticeDuality

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- `dualIicOp a W` is a t-norm on `Set.Ici (OrderDual.toDual a)` iff `W` is a t-conorm on
`Set.Iic a`. -/
lemma isTNorm_dualIicOp_iff {a : L} {W : Set.Iic a → Set.Iic a → Set.Iic a} :
    IsTNorm (dualIicOp a W) ↔ IsTConorm W := by
  have htop : orderDualIicIsoIci a (⊤ : (Set.Iic a)ᵒᵈ) = (⊤ : Set.Ici (OrderDual.toDual a)) :=
    Subtype.ext rfl
  change IsUninorm (⊤ : Set.Ici (OrderDual.toDual a)) (dualIicOp a W) ↔ IsTConorm W
  rw [← htop]
  exact (IsUninorm.orderIso_iff (orderDualIicIsoIci a) (e := (⊤ : (Set.Iic a)ᵒᵈ))
    (U := dualOp W)).trans isTNorm_dualOp_iff

/-- `dualIciOp b V` is a t-conorm on `Set.Iic (OrderDual.toDual b)` iff `V` is a t-norm on
`Set.Ici b`. -/
lemma isTConorm_dualIciOp_iff {b : L} {V : Set.Ici b → Set.Ici b → Set.Ici b} :
    IsTConorm (dualIciOp b V) ↔ IsTNorm V := by
  have hbot : orderDualIciIsoIic b (⊥ : (Set.Ici b)ᵒᵈ) = (⊥ : Set.Iic (OrderDual.toDual b)) :=
    Subtype.ext rfl
  change IsUninorm (⊥ : Set.Iic (OrderDual.toDual b)) (dualIciOp b V) ↔ IsTNorm V
  rw [← hbot]
  exact (IsUninorm.orderIso_iff (orderDualIciIsoIic b) (e := (⊥ : (Set.Ici b)ᵒᵈ))
    (U := dualOp V)).trans isTConorm_dualOp_iff

end BoundedLatticeDuality

section LatticeDuality

variable {L : Type*} [Lattice L]

/-- Order duality identifies the dual of `ordinalSumTConorm a W` with
`ordinalSumTNorm (OrderDual.toDual a) (dualIicOp a W)` on `Lᵒᵈ`. -/
lemma dualOp_ordinalSumTConorm (a : L) (W : Set.Iic a → Set.Iic a → Set.Iic a) :
    dualOp (ordinalSumTConorm a W) = ordinalSumTNorm (OrderDual.toDual a) (dualIicOp a W) := by
  ext x y
  rw [dualOp_apply]
  by_cases hx : OrderDual.ofDual x ≤ a
  · have hx' : OrderDual.toDual a ≤ x := hx
    by_cases hy : OrderDual.ofDual y ≤ a
    · have hy' : OrderDual.toDual a ≤ y := hy
      rw [ordinalSumTConorm_of_le hx hy, ordinalSumTNorm_of_le hx' hy', coe_dualIicOp_apply]
    · have hy' : ¬ OrderDual.toDual a ≤ y := hy
      rw [ordinalSumTConorm_of_not_le_right hy, ordinalSumTNorm_of_not_le_right hy', toDual_sup,
        OrderDual.toDual_ofDual, OrderDual.toDual_ofDual]
  · have hx' : ¬ OrderDual.toDual a ≤ x := hx
    rw [ordinalSumTConorm_of_not_le_left hx, ordinalSumTNorm_of_not_le_left hx', toDual_sup,
      OrderDual.toDual_ofDual, OrderDual.toDual_ofDual]

/-- Order duality identifies the dual of `ordinalSumTNorm b V` with
`ordinalSumTConorm (OrderDual.toDual b) (dualIciOp b V)` on `Lᵒᵈ`. -/
lemma dualOp_ordinalSumTNorm (b : L) (V : Set.Ici b → Set.Ici b → Set.Ici b) :
    dualOp (ordinalSumTNorm b V) = ordinalSumTConorm (OrderDual.toDual b) (dualIciOp b V) := by
  ext x y
  rw [dualOp_apply]
  by_cases hx : b ≤ OrderDual.ofDual x
  · have hx' : x ≤ OrderDual.toDual b := hx
    by_cases hy : b ≤ OrderDual.ofDual y
    · have hy' : y ≤ OrderDual.toDual b := hy
      rw [ordinalSumTNorm_of_le hx hy, ordinalSumTConorm_of_le hx' hy', coe_dualIciOp_apply]
    · have hy' : ¬ y ≤ OrderDual.toDual b := hy
      rw [ordinalSumTNorm_of_not_le_right hy, ordinalSumTConorm_of_not_le_right hy', toDual_inf,
        OrderDual.toDual_ofDual, OrderDual.toDual_ofDual]
  · have hx' : ¬ x ≤ OrderDual.toDual b := hx
    rw [ordinalSumTNorm_of_not_le_left hx, ordinalSumTConorm_of_not_le_left hx', toDual_inf,
      OrderDual.toDual_ofDual, OrderDual.toDual_ofDual]

end LatticeDuality

end OrdinalSumDuality

/-! ### 3. Sufficiency and Saminger's Characterization Theorem -/

section SamingerTheorem

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Key join identity under Saminger's dual incomparability condition: if `z ∉ [⊥, a]` and
`y ∈ (⊥, a]`, then `a < z ⊔ y` and `z ⊔ y = z ⊔ a`. -/
private lemma sup_eq_sup_of_not_le_of_mem_Ioc {a z y : L}
    (hincomp : ∀ u ∈ incompSet a, ∀ v ∈ Set.Ioc (⊥ : L) a, Incomp u v)
    (hz : ¬ z ≤ a) (hy : y ∈ Set.Ioc (⊥ : L) a) :
    a < z ⊔ y ∧ z ⊔ y = z ⊔ a := by
  by_cases haz : a ≤ z
  · have hlt : a < z := lt_of_le_of_ne haz (fun h ↦ hz h.ge)
    have hyz : y ≤ z := hy.2.trans haz
    rw [sup_eq_left.mpr hyz, sup_eq_left.mpr haz]
    exact ⟨hlt, rfl⟩
  · have hnot_le : ¬ z ⊔ y ≤ a := fun h ↦ hz (le_sup_left.trans h)
    have hnot_incomp : ¬ Incomp (z ⊔ y) a := fun h ↦
      (hincomp (z ⊔ y) h y hy).not_ge le_sup_right
    have ha_le : a ≤ z ⊔ y := by
      rcases not_incomp_iff.mp hnot_incomp with hle | hge
      · exact absurd hle hnot_le
      · exact hge
    have ha_lt : a < z ⊔ y := lt_of_le_of_ne ha_le (fun h ↦ hnot_le h.ge)
    have hEq : z ⊔ y = z ⊔ a := le_antisymm (sup_le_sup_left hy.2 z) (sup_le le_sup_left ha_le)
    exact ⟨ha_lt, hEq⟩

/-- **Sufficiency of Saminger's criterion for ordinal-sum t-conorms**: for `a ≠ ⊥` and `a ≠ ⊤`, if
every element incomparable with `a` is also incomparable with every element of `(⊥, a]`, then for
every t-conorm `W` on `Set.Iic a`, the ordinal-sum extension `ordinalSumTConorm a W` is a t-conorm
on `L`. -/
theorem isTConorm_ordinalSumTConorm_of_incomp {a : L} {W : Set.Iic a → Set.Iic a → Set.Iic a}
    (ha0 : a ≠ ⊥) (ha1 : a ≠ ⊤) (hW : IsTConorm W)
    (hincomp : ∀ x ∈ incompSet a, ∀ y ∈ Set.Ioc (⊥ : L) a, Incomp x y) :
    IsTConorm (ordinalSumTConorm a W) := by
  let S : L → L → L := ordinalSumTConorm a W
  have ha_pos : (⊥ : L) < a := bot_lt_iff_ne_bot.mpr ha0
  have ha_lt_top : a < (⊤ : L) := lt_top_iff_ne_top.mpr ha1
  have ha_mem_Ioc : a ∈ Set.Ioc (⊥ : L) a := ⟨ha_pos, le_rfl⟩
  have hnot_top_le : ¬ (⊤ : L) ≤ a := ha_lt_top.not_ge
  have hcomm : ∀ x y, S x y = S y x := ordinalSumTConorm_comm hW.comm
  have hbot : ∀ x, S ⊥ x = x := ordinalSumTConorm_bot_left hW.neutral_left
  have hmono_left : ∀ ⦃x₁ x₂⦄ (z : L), x₁ ≤ x₂ → S x₁ z ≤ S x₂ z := by
    intro x₁ x₂ z hx
    by_cases hz : z ≤ a
    · by_cases hx₂ : x₂ ≤ a
      · have hx₁ : x₁ ≤ a := hx.trans hx₂
        change ordinalSumTConorm a W x₁ z ≤ ordinalSumTConorm a W x₂ z
        rw [ordinalSumTConorm_of_le hx₁ hz, ordinalSumTConorm_of_le hx₂ hz]
        exact hW.mono hx le_rfl
      · by_cases hx₁ : x₁ ≤ a
        · change ordinalSumTConorm a W x₁ z ≤ ordinalSumTConorm a W x₂ z
          rw [ordinalSumTConorm_of_le hx₁ hz, ordinalSumTConorm_of_not_le_left hx₂]
          by_cases hz0 : z = ⊥
          · subst hz0
            have hW0 : (W ⟨x₁, hx₁⟩ ⟨⊥, bot_le⟩ : L) = x₁ :=
              congrArg Subtype.val (hW.neutral_right ⟨x₁, hx₁⟩)
            rw [hW0, sup_bot_eq]
            exact hx
          · have hzIoc : z ∈ Set.Ioc (⊥ : L) a := ⟨bot_lt_iff_ne_bot.mpr hz0, hz⟩
            have hsup : a < x₂ ⊔ z := (sup_eq_sup_of_not_le_of_mem_Ioc hincomp hx₂ hzIoc).1
            exact (W ⟨x₁, hx₁⟩ ⟨z, hz⟩).2.trans hsup.le
        · change ordinalSumTConorm a W x₁ z ≤ ordinalSumTConorm a W x₂ z
          rw [ordinalSumTConorm_of_not_le_left hx₁, ordinalSumTConorm_of_not_le_left hx₂]
          exact sup_le_sup_right hx z
    · change ordinalSumTConorm a W x₁ z ≤ ordinalSumTConorm a W x₂ z
      rw [ordinalSumTConorm_of_not_le_right hz, ordinalSumTConorm_of_not_le_right hz]
      exact sup_le_sup_right hx z
  have hassoc : ∀ x y z, S (S x y) z = S x (S y z) := by
    let A : Fin 2 → Set L := fun i ↦ if i = 0 then Set.Iic a else (Set.Iic a)ᶜ
    have hcov : (⋃ i : Fin 2, A i) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x ≤ a
      · exact ⟨0, by simpa [A] using hx⟩
      · exact ⟨1, by simpa [A] using hx⟩
    have hnot_le_sup_left : ∀ {u v : L}, ¬ u ≤ a → ¬ u ⊔ v ≤ a :=
      fun hu h ↦ hu (le_sup_left.trans h)
    have hnot_le_sup_right : ∀ {u v : L}, ¬ v ≤ a → ¬ u ⊔ v ≤ a :=
      fun hv h ↦ hv (le_sup_right.trans h)
    have hassoc_right : ∀ x y z, S x (S y z) = S (S x y) z := by
      rw [associative_iff_of_comm_of_iUnion_eq_univ A hcov hcomm]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j k hij hjk
        omega
      · intro i j hij x hx y hy z hz
        have hi : i = 0 := by omega
        have hj : j = 1 := by omega
        subst hi hj
        have hxa : x ≤ a := by simpa [A] using hx
        have hya : y ≤ a := by simpa [A] using hy
        have hza : ¬ z ≤ a := by simpa [A] using hz
        change ordinalSumTConorm a W x (ordinalSumTConorm a W y z) =
          ordinalSumTConorm a W (ordinalSumTConorm a W x y) z
        rw [ordinalSumTConorm_of_not_le_right hza, ordinalSumTConorm_of_le hxa hya,
          ordinalSumTConorm_of_not_le_right (hnot_le_sup_right hza),
          ordinalSumTConorm_of_not_le_right hza, ← sup_assoc]
        by_cases hx0 : x = ⊥
        · subst hx0
          have hW0 : (W ⟨⊥, bot_le⟩ ⟨y, hya⟩ : L) = y :=
            congrArg Subtype.val (hW.neutral_left ⟨y, hya⟩)
          rw [hW0, bot_sup_eq]
        · by_cases hy0 : y = ⊥
          · subst hy0
            have hW0 : (W ⟨x, hxa⟩ ⟨⊥, bot_le⟩ : L) = x :=
              congrArg Subtype.val (hW.neutral_right ⟨x, hxa⟩)
            rw [hW0, sup_bot_eq]
          · by_cases hxy_eq_a : x ⊔ y = a
            · have hW_eq_a : (W ⟨x, hxa⟩ ⟨y, hya⟩ : L) = a :=
                le_antisymm (W ⟨x, hxa⟩ ⟨y, hya⟩).2
                  (hxy_eq_a ▸ hW.sup_le ⟨x, hxa⟩ ⟨y, hya⟩)
              rw [hxy_eq_a, hW_eq_a]
            · have hxy_pos : (⊥ : L) < x ⊔ y :=
                lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hx0) le_sup_left
              have hxy_Ioc : x ⊔ y ∈ Set.Ioc (⊥ : L) a := ⟨hxy_pos, sup_le hxa hya⟩
              have hW_pos : (⊥ : L) < (W ⟨x, hxa⟩ ⟨y, hya⟩ : L) :=
                lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hx0) (hW.left_le ⟨x, hxa⟩ ⟨y, hya⟩)
              have hW_Ioc : (W ⟨x, hxa⟩ ⟨y, hya⟩ : L) ∈ Set.Ioc (⊥ : L) a :=
                ⟨hW_pos, (W ⟨x, hxa⟩ ⟨y, hya⟩).2⟩
              have hza_eq := (sup_eq_sup_of_not_le_of_mem_Ioc hincomp hza ha_mem_Ioc).2
              have h1 := (sup_eq_sup_of_not_le_of_mem_Ioc hincomp hza hxy_Ioc).2
              have h2 := (sup_eq_sup_of_not_le_of_mem_Ioc hincomp hza hW_Ioc).2
              rw [sup_comm (x ⊔ y) z, h1, ← hza_eq, ← h2, sup_comm]
      · intro i j hij x hx y hy z hz
        have hi : i = 0 := by omega
        have hj : j = 1 := by omega
        subst hi hj
        have hya : ¬ y ≤ a := by simpa [A] using hy
        have hza : ¬ z ≤ a := by simpa [A] using hz
        change ordinalSumTConorm a W x (ordinalSumTConorm a W y z) =
          ordinalSumTConorm a W (ordinalSumTConorm a W x y) z
        by_cases hz_top : z = ⊤
        · subst hz_top
          rw [ordinalSumTConorm_of_not_le_right hnot_top_le, sup_top_eq,
            ordinalSumTConorm_of_not_le_right hnot_top_le, sup_top_eq,
            ordinalSumTConorm_of_not_le_right hnot_top_le, sup_top_eq]
        · rw [ordinalSumTConorm_of_not_le_left hya,
            ordinalSumTConorm_of_not_le_right (hnot_le_sup_left hya),
            ordinalSumTConorm_of_not_le_right hya,
            ordinalSumTConorm_of_not_le_right hza, sup_assoc]
      · intro i x hx y hy z hz
        rcases i with ⟨i, hi_lt⟩
        match i with
        | 0 =>
          have hxa : x ≤ a := by simpa [A] using hx
          have hya : y ≤ a := by simpa [A] using hy
          have hza : z ≤ a := by simpa [A] using hz
          change ordinalSumTConorm a W x (ordinalSumTConorm a W y z) =
            ordinalSumTConorm a W (ordinalSumTConorm a W x y) z
          rw [ordinalSumTConorm_of_le hya hza, ordinalSumTConorm_of_le hxa (W ⟨y, hya⟩ ⟨z, hza⟩).2,
            ordinalSumTConorm_of_le hxa hya, ordinalSumTConorm_of_le (W ⟨x, hxa⟩ ⟨y, hya⟩).2 hza]
          exact congrArg Subtype.val (hW.assoc ⟨x, hxa⟩ ⟨y, hya⟩ ⟨z, hza⟩).symm
        | 1 =>
          have hxa : ¬ x ≤ a := by simpa [A] using hx
          have hya : ¬ y ≤ a := by simpa [A] using hy
          have hza : ¬ z ≤ a := by simpa [A] using hz
          change ordinalSumTConorm a W x (ordinalSumTConorm a W y z) =
            ordinalSumTConorm a W (ordinalSumTConorm a W x y) z
          rw [ordinalSumTConorm_of_not_le_left hya, ordinalSumTConorm_of_not_le_left hxa,
            ordinalSumTConorm_of_not_le_left hxa, ordinalSumTConorm_of_not_le_right hza, sup_assoc]
        | n + 2 => omega
    exact fun x y z ↦ (hassoc_right x y z).symm
  exact isUninorm_of_comm_mono_left hassoc hcomm hmono_left hbot

/-- **Sufficiency of Saminger's criterion for ordinal-sum t-norms**: for `b ≠ ⊥` and `b ≠ ⊤`, if
every element incomparable with `b` is also incomparable with every element of `[b, ⊤)`, then for
every t-norm `V` on `Set.Ici b`, the ordinal-sum extension `ordinalSumTNorm b V` is a t-norm on
`L`. Proved via order duality from `isTConorm_ordinalSumTConorm_of_incomp`. -/
theorem isTNorm_ordinalSumTNorm_of_incomp {b : L} {V : Set.Ici b → Set.Ici b → Set.Ici b}
    (hb0 : b ≠ ⊥) (hb1 : b ≠ ⊤) (hV : IsTNorm V)
    (hincomp : ∀ x ∈ incompSet b, ∀ y ∈ Set.Ico b (⊤ : L), Incomp x y) :
    IsTNorm (ordinalSumTNorm b V) := by
  have hb0' : OrderDual.toDual b ≠ (⊥ : Lᵒᵈ) := fun h ↦ hb1 (OrderDual.toDual_inj.mp h)
  have hb1' : OrderDual.toDual b ≠ (⊤ : Lᵒᵈ) := fun h ↦ hb0 (OrderDual.toDual_inj.mp h)
  rw [← isTConorm_dualOp_iff, dualOp_ordinalSumTNorm]
  refine isTConorm_ordinalSumTConorm_of_incomp hb0' hb1' (isTConorm_dualIciOp_iff.mpr hV) ?_
  intro x hx y hy
  have hx' : OrderDual.ofDual x ∈ incompSet b := toDual_mem_incompSet_iff.mp hx
  have hy' : OrderDual.ofDual y ∈ Set.Ico b (⊤ : L) := ⟨hy.2, hy.1⟩
  exact incomp_ofDual_iff.mp (hincomp _ hx' _ hy')

/-- **Saminger's Characterization Theorem (t-conorm form)**: on a bounded lattice `L`, for any
`a : L` with `a ≠ ⊥` and `a ≠ ⊤`, the ordinal-sum extension `ordinalSumTConorm a W` is a t-conorm
on `L` for every t-conorm `W` on `Set.Iic a` if and only if every element incomparable with `a` is
incomparable with every element of `(⊥, a]`. -/
theorem forall_isTConorm_ordinalSumTConorm_iff {a : L} (ha0 : a ≠ ⊥) (ha1 : a ≠ ⊤) :
    (∀ W : Set.Iic a → Set.Iic a → Set.Iic a, IsTConorm W → IsTConorm (ordinalSumTConorm a W)) ↔
      ∀ x ∈ incompSet a, ∀ y ∈ Set.Ioc (⊥ : L) a, Incomp x y := by
  constructor
  · intro hall x hx y hy
    by_contra hcomp
    have hxy : y ≤ x := by
      rcases not_incomp_iff.mp hcomp with hle | hge
      · exact absurd (hle.trans hy.2) hx.not_le
      · exact hge
    have hS : IsTConorm (ordinalSumTConorm a (drasticTConorm (L := Set.Iic a))) :=
      hall (drasticTConorm (L := Set.Iic a)) isTConorm_drasticTConorm
    have hy_ne : (⟨y, hy.2⟩ : Set.Iic a) ≠ ⊥ := fun h ↦
      hy.1.ne' (congrArg Subtype.val h)
    have hSyy : ordinalSumTConorm a (drasticTConorm (L := Set.Iic a)) y y = a := by
      rw [ordinalSumTConorm_of_le hy.2 hy.2, drasticTConorm_of_ne_bot hy_ne hy_ne]
      rfl
    have hSyx : ordinalSumTConorm a (drasticTConorm (L := Set.Iic a)) y x = x := by
      rw [ordinalSumTConorm_of_not_le_right hx.not_le, sup_eq_right.mpr hxy]
    have hle : a ≤ x := by
      rw [← hSyy, ← hSyx]
      exact hS.mono le_rfl hxy
    exact hx.not_ge hle
  · intro hincomp W hW
    exact isTConorm_ordinalSumTConorm_of_incomp ha0 ha1 hW hincomp

/-- **Saminger's Characterization Theorem (t-norm form)**: on a bounded lattice `L`, for any `b : L`
with `b ≠ ⊥` and `b ≠ ⊤`, the ordinal-sum extension `ordinalSumTNorm b V` is a t-norm on `L` for
every t-norm `V` on `Set.Ici b` if and only if every element incomparable with `b` is incomparable
with every element of `[b, ⊤)`. Proved via order duality from
`forall_isTConorm_ordinalSumTConorm_iff`. -/
theorem forall_isTNorm_ordinalSumTNorm_iff {b : L} (hb0 : b ≠ ⊥) (hb1 : b ≠ ⊤) :
    (∀ V : Set.Ici b → Set.Ici b → Set.Ici b, IsTNorm V → IsTNorm (ordinalSumTNorm b V)) ↔
      ∀ x ∈ incompSet b, ∀ y ∈ Set.Ico b (⊤ : L), Incomp x y := by
  have hb0' : OrderDual.toDual b ≠ (⊥ : Lᵒᵈ) := fun h ↦ hb1 (OrderDual.toDual_inj.mp h)
  have hb1' : OrderDual.toDual b ≠ (⊤ : Lᵒᵈ) := fun h ↦ hb0 (OrderDual.toDual_inj.mp h)
  have hdual := forall_isTConorm_ordinalSumTConorm_iff (L := Lᵒᵈ) hb0' hb1'
  constructor
  · intro hall x hx y hy
    have hdual_all :
        ∀ W : Set.Iic (OrderDual.toDual b) → Set.Iic (OrderDual.toDual b) →
          Set.Iic (OrderDual.toDual b),
          IsTConorm W → IsTConorm (ordinalSumTConorm (OrderDual.toDual b) W) := by
      intro W hW
      have hV : IsTNorm (unDualIciOp b W) := by
        rw [← isTConorm_dualIciOp_iff, dualIciOp_unDualIciOp]
        exact hW
      have hT : IsTNorm (ordinalSumTNorm b (unDualIciOp b W)) := hall _ hV
      rw [← isTConorm_dualOp_iff, dualOp_ordinalSumTNorm, dualIciOp_unDualIciOp] at hT
      exact hT
    have hx' : OrderDual.toDual x ∈ incompSet (OrderDual.toDual b) :=
      toDual_mem_incompSet_iff.mpr hx
    have hy' : OrderDual.toDual y ∈ Set.Ioc (⊥ : Lᵒᵈ) (OrderDual.toDual b) := ⟨hy.2, hy.1⟩
    exact incomp_toDual_iff.mp (hdual.mp hdual_all _ hx' _ hy')
  · intro hincomp V hV
    exact isTNorm_ordinalSumTNorm_of_incomp hb0 hb1 hV hincomp

end SamingerTheorem

/-! ### 4. Concrete Failure Witnesses on the Boolean Cube -/

section ConcreteWitnesses

/-- Failure witness for Saminger's t-conorm criterion on the Boolean cube `(Bool × Bool) × Bool`:
at `a = ((true, true), false)` (strictly between `⊥` and `⊤`), `x = ((true, false), true)` lies in
`incompSet a` while `y = ((true, false), false)` lies in `Set.Ioc ⊥ a` with `y < x`, so the
ordinal-sum extension of `drasticTConorm` on `Set.Iic a` fails to be a t-conorm on
`(Bool × Bool) × Bool`. -/
theorem exists_not_isTConorm_ordinalSumTConorm_bool_cube :
    let a : (Bool × Bool) × Bool := ((true, true), false)
    a ≠ ⊥ ∧ a ≠ ⊤ ∧ (((true, false), true) : (Bool × Bool) × Bool) ∈ incompSet a ∧
      ∃ W : Set.Iic a → Set.Iic a → Set.Iic a,
        IsTConorm W ∧ ¬ IsTConorm (ordinalSumTConorm a W) := by
  let a : (Bool × Bool) × Bool := ((true, true), false)
  let x : (Bool × Bool) × Bool := ((true, false), true)
  let y : (Bool × Bool) × Bool := ((true, false), false)
  have ha0 : a ≠ ⊥ := by decide
  have ha1 : a ≠ ⊤ := by decide
  have hxincomp : x ∈ incompSet a := by
    rw [mem_incompSet_iff, incomp_iff]
    decide
  refine ⟨ha0, ha1, hxincomp, drasticTConorm (L := Set.Iic a),
    isTConorm_drasticTConorm, fun hS ↦ ?_⟩
  have hxa : ¬ x ≤ a := by decide
  have hax : ¬ a ≤ x := by decide
  have hy_le : y ≤ a := by decide
  have hxy : y ≤ x := by decide
  have hy_ne : (⟨y, hy_le⟩ : Set.Iic a) ≠ ⊥ := by
    intro h
    have hval : y = ((false, false), false) := congrArg Subtype.val h
    revert hval
    decide
  have hSyy : ordinalSumTConorm a (drasticTConorm (L := Set.Iic a)) y y = a := by
    rw [ordinalSumTConorm_of_le hy_le hy_le, drasticTConorm_of_ne_bot hy_ne hy_ne]
    rfl
  have hSyx : ordinalSumTConorm a (drasticTConorm (L := Set.Iic a)) y x = x := by
    rw [ordinalSumTConorm_of_not_le_right hxa, sup_eq_right.mpr hxy]
  have hmono :
      ordinalSumTConorm a (drasticTConorm (L := Set.Iic a)) y y ≤
        ordinalSumTConorm a (drasticTConorm (L := Set.Iic a)) y x :=
    hS.mono le_rfl hxy
  rw [hSyy, hSyx] at hmono
  exact hax hmono

/-- Failure witness for Saminger's t-norm criterion on the Boolean cube `(Bool × Bool) × Bool`:
at `b = ((false, false), true)` (strictly between `⊥` and `⊤`), `x = ((true, false), false)` lies
in `incompSet b` while `y = ((true, false), true)` lies in `Set.Ico b ⊤` with `x < y`, so the
ordinal-sum extension of `drasticTNorm` on `Set.Ici b` fails to be a t-norm on
`(Bool × Bool) × Bool`. -/
theorem exists_not_isTNorm_ordinalSumTNorm_bool_cube :
    let b : (Bool × Bool) × Bool := ((false, false), true)
    b ≠ ⊥ ∧ b ≠ ⊤ ∧ (((true, false), false) : (Bool × Bool) × Bool) ∈ incompSet b ∧
      ∃ V : Set.Ici b → Set.Ici b → Set.Ici b,
        IsTNorm V ∧ ¬ IsTNorm (ordinalSumTNorm b V) := by
  let b : (Bool × Bool) × Bool := ((false, false), true)
  let x : (Bool × Bool) × Bool := ((true, false), false)
  let y : (Bool × Bool) × Bool := ((true, false), true)
  have hb0 : b ≠ ⊥ := by decide
  have hb1 : b ≠ ⊤ := by decide
  have hxincomp : x ∈ incompSet b := by
    rw [mem_incompSet_iff, incomp_iff]
    decide
  refine ⟨hb0, hb1, hxincomp, drasticTNorm (L := Set.Ici b),
    isTNorm_drasticTNorm, fun hT ↦ ?_⟩
  have hbx : ¬ b ≤ x := by decide
  have hxb : ¬ x ≤ b := by decide
  have hby : b ≤ y := by decide
  have hxy : x ≤ y := by decide
  have hy_ne : (⟨y, hby⟩ : Set.Ici b) ≠ ⊤ := by
    intro h
    have hval : y = ((true, true), true) := congrArg Subtype.val h
    revert hval
    decide
  have hTyy : ordinalSumTNorm b (drasticTNorm (L := Set.Ici b)) y y = b := by
    rw [ordinalSumTNorm_of_le hby hby, drasticTNorm_of_ne_top hy_ne hy_ne]
    rfl
  have hTxy : ordinalSumTNorm b (drasticTNorm (L := Set.Ici b)) x y = x := by
    rw [ordinalSumTNorm_of_not_le_left hbx, inf_eq_left.mpr hxy]
  have hmono :
      ordinalSumTNorm b (drasticTNorm (L := Set.Ici b)) x y ≤
        ordinalSumTNorm b (drasticTNorm (L := Set.Ici b)) y y :=
    hT.mono hxy le_rfl
  rw [hTxy, hTyy] at hmono
  exact hxb hmono

end ConcreteWitnesses

end PaperLib.Lattice
