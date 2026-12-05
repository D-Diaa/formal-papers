module

public import PaperLib.Order.LinearOrder.Condensation.Basic
public import Mathlib.Order.SuccPred.Basic
public import Mathlib.ModelTheory.Order

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.ModelTheory.Semantics
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Sigma
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.SuccPred.Fin
import Mathlib.Order.SuccPred.Int
import Mathlib.Order.SuccPred.LinearLocallyFinite
import Mathlib.Order.SuccPred.Nat
import Mathlib.Order.Sum.Order
import Mathlib.SetTheory.Cardinal.ENat
import Mathlib.Tactic.Push
import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisse
import PaperLib.Order.Hom.SigmaLex
import TauCeti.ModelTheory.BackAndForth.DiscreteOrder
import TauCeti.ModelTheory.BackAndForth.Equivalence
import TauCeti.Order.SuccPred.Sum

/-!
# Discrete Linear Orders, SuccPred Galaxies, Lexicographic Z-Decomposition, and Equivalence

Structural condensation theory and complete first-order classification of discrete linear orders:

1. **`SuccPred` galaxy equivalence and condensation**: `succPredGalaxyEquiv L x y` identifies
   elements separated by finitely many successor steps, giving order-convex quotient
   `SuccPredGalaxy L` (`succPredGalaxyCondensation L`) and archimedean fibers `g.Fiber`.
2. **Four-way classification (`SuccPredGalaxyClass`)**: Every `g.Fiber` is uniquely
   order-isomorphic to `ℤ`, `ℕ`, `ℕᵒᵈ`, or `Fin (k + 1)` by endpoint existence.
3. **Lexicographic `ℤ`-decompositions**: Any linear `SuccOrder` satisfies
   `L ≃o Σₗ g : SuccPredGalaxy L, g.Fiber`; when `[PredOrder L]`, unbounded orders decompose as
   `SuccPredGalaxy L ×ₗ ℤ`, and `[OrderBot] [NoMaxOrder]` orders as
   `ℕ ⊕ₗ ({g : SuccPredGalaxy L // ⊥ < g} ×ₗ ℤ)`.
4. **Ehrenfeucht–Fraïssé characterization (`discreteLinearOrder_elementaryEquiv_iff`,
   `discreteLinearOrder_elementaryEquiv_of_galaxies`)**: `M ≅[Language.order] N` iff `M, N` agree
   on emptiness, minimum/maximum existence, and `ENat.card`, with `ℤ`, `ℕ`, `ℕ ⊕ₗ ℕᵒᵈ`
   corollaries and witnesses.
-/

public section

universe u v

namespace PaperLib.Order.HiraguchiHausdorffGalaxy

open _root_.Order FirstOrder FirstOrder.Language

/-! ### 1. SuccPred Galaxy Equivalence and Condensation -/

section GalaxyEquiv

private lemma exists_succ_iterate_of_le_of_le_succ_iterate {L : Type u} [LinearOrder L]
    [SuccOrder L] {x y : L} {n : ℕ} (hxy : x ≤ y) (hyn : y ≤ Order.succ^[n] x) :
    ∃ k ≤ n, y = Order.succ^[k] x := by
  induction n generalizing y with
  | zero => rw [Function.iterate_zero_apply] at hyn; exact ⟨0, le_rfl, le_antisymm hyn hxy⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hyn
    rcases Order.le_succ_iff_eq_or_le.mp hyn with rfl | hle
    · exact ⟨n + 1, le_rfl, (Function.iterate_succ_apply' Order.succ n x).symm⟩
    · obtain ⟨k, hk, hyeq⟩ := ih hxy hle; exact ⟨k, hk.trans (Nat.le_succ n), hyeq⟩

/-- Two elements `x` and `y` lie in the same `SuccPred` galaxy when one is reached from the other
by finitely many `Order.succ` steps. -/
def succPredGalaxyEquiv (L : Type u) [LinearOrder L] [SuccOrder L] (x y : L) : Prop :=
  ∃ n : ℕ, y = Order.succ^[n] x ∨ x = Order.succ^[n] y

/-- Definitional expansion of `succPredGalaxyEquiv`. -/
theorem succPredGalaxyEquiv_def (L : Type u) [LinearOrder L] [SuccOrder L] (x y : L) :
    succPredGalaxyEquiv L x y ↔ ∃ n : ℕ, y = Order.succ^[n] x ∨ x = Order.succ^[n] y := Iff.rfl

/-- Characterization of `succPredGalaxyEquiv` via iterated successors. -/
theorem succPredGalaxyEquiv_iff {L : Type u} [LinearOrder L] [SuccOrder L]
    {x y : L} : succPredGalaxyEquiv L x y ↔ ∃ n : ℕ, y = Order.succ^[n] x ∨ x = Order.succ^[n] y :=
  Iff.rfl

/-- Reflexivity of `succPredGalaxyEquiv`. -/
theorem succPredGalaxyEquiv_refl {L : Type u} [LinearOrder L] [SuccOrder L] (x : L) :
    succPredGalaxyEquiv L x x := ⟨0, Or.inl rfl⟩

/-- Symmetry of `succPredGalaxyEquiv`. -/
theorem succPredGalaxyEquiv_symm {L : Type u} [LinearOrder L] [SuccOrder L] {x y : L}
    (h : succPredGalaxyEquiv L x y) : succPredGalaxyEquiv L y x := let ⟨n, hn⟩ := h; ⟨n, hn.symm⟩

/-- Symmetry biconditional for `succPredGalaxyEquiv`. -/
theorem succPredGalaxyEquiv_comm {L : Type u} [LinearOrder L] [SuccOrder L] {x y : L} :
    succPredGalaxyEquiv L x y ↔ succPredGalaxyEquiv L y x :=
  ⟨succPredGalaxyEquiv_symm, succPredGalaxyEquiv_symm⟩

/-- When `x ≤ y`, `succPredGalaxyEquiv L x y` holds iff `y` is an iterated successor of `x`. -/
theorem succPredGalaxyEquiv_le_iff {L : Type u} [LinearOrder L] [SuccOrder L] {x y : L}
    (h : x ≤ y) : succPredGalaxyEquiv L x y ↔ ∃ n : ℕ, y = Order.succ^[n] x :=
  ⟨fun ⟨n, hn⟩ ↦ hn.elim (fun e ↦ ⟨n, e⟩) fun e ↦
    ⟨0, le_antisymm (e ▸ Order.le_succ_iterate n y) h⟩, fun ⟨n, hn⟩ ↦ ⟨n, Or.inl hn⟩⟩

/-- Every `succPredGalaxyEquiv` class is order-convex (`Set.OrdConnected`). -/
theorem ordConnected_succPredGalaxyEquiv (L : Type u) [LinearOrder L] [SuccOrder L] (x : L) :
    Set.OrdConnected {y : L | succPredGalaxyEquiv L x y} := by
  refine ⟨fun a ha b hb z hz ↦ ?_⟩
  rcases le_total x z with hxz | hzx
  · obtain ⟨_, rfl⟩ := (succPredGalaxyEquiv_le_iff (hxz.trans hz.2)).mp hb
    obtain ⟨k, _, rfl⟩ := exists_succ_iterate_of_le_of_le_succ_iterate hxz hz.2
    exact ⟨k, Or.inl rfl⟩
  · obtain ⟨n, hxeq⟩ :=
      (succPredGalaxyEquiv_le_iff (hz.1.trans hzx)).mp (succPredGalaxyEquiv_symm ha)
    obtain ⟨k, hkn, rfl⟩ := exists_succ_iterate_of_le_of_le_succ_iterate hz.1 (hxeq ▸ hzx)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkn
    exact ⟨m, Or.inr (by rw [hxeq, hm, Nat.add_comm, Function.iterate_add_apply])⟩

private lemma succPredGalaxyEquiv_trans_le {L : Type u} [LinearOrder L] [SuccOrder L]
    {x y z : L} (hxz : x ≤ z) (hxy : succPredGalaxyEquiv L x y)
    (hyz : succPredGalaxyEquiv L y z) : succPredGalaxyEquiv L x z := by
  rcases le_total x y with hxy_le | hyx_le
  · rcases le_total y z with hyz_le | hzy_le
    · obtain ⟨m, rfl⟩ := (succPredGalaxyEquiv_le_iff hxy_le).mp hxy
      obtain ⟨n, rfl⟩ := (succPredGalaxyEquiv_le_iff hyz_le).mp hyz
      exact ⟨n + m, Or.inl (Function.iterate_add_apply _ n m x).symm⟩
    · exact (ordConnected_succPredGalaxyEquiv L x).out (succPredGalaxyEquiv_refl x) hxy
        ⟨hxz, hzy_le⟩
  · obtain ⟨m, hx⟩ := (succPredGalaxyEquiv_le_iff hyx_le).mp (succPredGalaxyEquiv_symm hxy)
    obtain ⟨n, hz⟩ := (succPredGalaxyEquiv_le_iff (hyx_le.trans hxz)).mp hyz
    rcases le_total m n with hmn | hnm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact ⟨k, Or.inl (by rw [hz, hx, Nat.add_comm, Function.iterate_add_apply])⟩
    · exact ⟨0, Or.inl (le_antisymm
        (hz ▸ hx ▸ Monotone.monotone_iterate_of_le_map Order.succ_mono (Order.le_succ y) hnm) hxz)⟩

/-- Transitivity of `succPredGalaxyEquiv`. -/
theorem succPredGalaxyEquiv_trans {L : Type u} [LinearOrder L] [SuccOrder L] {x y z : L}
    (hxy : succPredGalaxyEquiv L x y) (hyz : succPredGalaxyEquiv L y z) :
    succPredGalaxyEquiv L x z :=
  (le_total x z).elim (fun h ↦ succPredGalaxyEquiv_trans_le h hxy hyz) fun h ↦
    succPredGalaxyEquiv_symm
      (succPredGalaxyEquiv_trans_le h (succPredGalaxyEquiv_symm hyz) (succPredGalaxyEquiv_symm hxy))

/-- Equivalence proof for `succPredGalaxyEquiv L`. -/
theorem succPredGalaxyEquiv_equivalence (L : Type u) [LinearOrder L] [SuccOrder L] :
    Equivalence (succPredGalaxyEquiv L) :=
  ⟨succPredGalaxyEquiv_refl, fun h ↦ succPredGalaxyEquiv_symm h,
    fun h₁ h₂ ↦ succPredGalaxyEquiv_trans h₁ h₂⟩

/-- Every element and its immediate successor lie in the same galaxy. -/
theorem succPredGalaxyEquiv_succ {L : Type u} [LinearOrder L] [SuccOrder L] (x : L) :
    succPredGalaxyEquiv L x (Order.succ x) := ⟨1, Or.inl rfl⟩

/-- Every element and its immediate predecessor lie in the same galaxy when `[PredOrder L]`. -/
theorem succPredGalaxyEquiv_pred {L : Type u} [LinearOrder L] [SuccOrder L] [PredOrder L]
    (x : L) : succPredGalaxyEquiv L x (Order.pred x) :=
  let _ := Classical.propDecidable
  if hx : IsMin x then hx.pred_eq.symm ▸ succPredGalaxyEquiv_refl x
  else ⟨1, Or.inr (Order.succ_pred_of_not_isMin hx).symm⟩

/-- `Setoid` induced by `succPredGalaxyEquiv L`. -/
@[expose] def succPredGalaxySetoid (L : Type u) [LinearOrder L] [SuccOrder L] : Setoid L :=
  ⟨succPredGalaxyEquiv L, succPredGalaxyEquiv_equivalence L⟩

/-- Definitional expansion of `succPredGalaxySetoid`. -/
theorem succPredGalaxySetoid_def (L : Type u) [LinearOrder L] [SuccOrder L] :
    (succPredGalaxySetoid L).r = succPredGalaxyEquiv L := rfl

/-- Characterization of the relation of `succPredGalaxySetoid`. -/
@[simp, grind =] theorem succPredGalaxySetoid_rel_iff {L : Type u} [LinearOrder L] [SuccOrder L]
    {x y : L} : (succPredGalaxySetoid L).r x y ↔ succPredGalaxyEquiv L x y := Iff.rfl

/-- Bundled `PaperLib.Order.Condensation L` whose classes are the `SuccPred` galaxies of `L`. -/
@[expose] def succPredGalaxyCondensation (L : Type u) [LinearOrder L] [SuccOrder L] :
    PaperLib.Order.Condensation L :=
  ⟨succPredGalaxySetoid L, ordConnected_succPredGalaxyEquiv L⟩

/-- Definitional expansion of `succPredGalaxyCondensation`. -/
theorem succPredGalaxyCondensation_def (L : Type u) [LinearOrder L] [SuccOrder L] :
    (succPredGalaxyCondensation L).toSetoid = succPredGalaxySetoid L := rfl

/-- Characterization of the relation of `succPredGalaxyCondensation`. -/
@[simp, grind =] theorem succPredGalaxyCondensation_rel_iff {L : Type u} [LinearOrder L]
    [SuccOrder L] {x y : L} :
    (succPredGalaxyCondensation L).r x y ↔ succPredGalaxyEquiv L x y := Iff.rfl

end GalaxyEquiv

/-! ### 2. SuccPredGalaxy Quotient and Convex Archimedean Fibers -/

section GalaxyQuotient

/-- Quotient linear order of `SuccPred` galaxies of `L`. -/
@[expose] def SuccPredGalaxy (L : Type u) [LinearOrder L] [SuccOrder L] : Type u :=
  (succPredGalaxyCondensation L).Quotient

namespace SuccPredGalaxy

section Basic

variable {L : Type u} [LinearOrder L] [SuccOrder L]

/-- Induced linear order on `SuccPredGalaxy L`. -/
noncomputable instance instLinearOrder : LinearOrder (SuccPredGalaxy L) :=
  (succPredGalaxyCondensation L).instLinearOrderQuotient

/-- `SuccPredGalaxy L` is empty when `L` is empty. -/
instance instIsEmpty [IsEmpty L] : IsEmpty (SuccPredGalaxy L) :=
  (succPredGalaxyCondensation L).instIsEmptyQuotient

/-- `SuccPredGalaxy L` is nonempty when `L` is nonempty. -/
instance instNonempty [Nonempty L] : Nonempty (SuccPredGalaxy L) :=
  (succPredGalaxyCondensation L).instNonemptyQuotient

/-- Canonical projection `L → SuccPredGalaxy L` sending an element to its galaxy. -/
@[expose] def mk (x : L) : SuccPredGalaxy L := (succPredGalaxyCondensation L).mk x

/-- Definitional expansion of `SuccPredGalaxy.mk`. -/
theorem mk_def (x : L) : (mk x : SuccPredGalaxy L) = (succPredGalaxyCondensation L).mk x := rfl

/-- Surjectivity of `SuccPredGalaxy.mk`. -/
theorem surjective_mk : Function.Surjective (mk (L := L)) :=
  (succPredGalaxyCondensation L).surjective_mk

/-- Quotient induction principle for `SuccPredGalaxy L`. -/
theorem ind {motive : SuccPredGalaxy L → Prop} (h : ∀ x : L, motive (mk x))
    (g : SuccPredGalaxy L) : motive g := (succPredGalaxyCondensation L).ind h g

/-- Binary quotient induction principle for `SuccPredGalaxy L`. -/
theorem ind₂ {motive : SuccPredGalaxy L → SuccPredGalaxy L → Prop}
    (h : ∀ x y : L, motive (mk x) (mk y)) (g₁ g₂ : SuccPredGalaxy L) : motive g₁ g₂ :=
  (succPredGalaxyCondensation L).ind₂ h g₁ g₂

/-- Equality of galaxies reduces to `succPredGalaxyEquiv`. -/
@[simp, grind =] theorem mk_eq_mk_iff {x y : L} :
    (mk x : SuccPredGalaxy L) = mk y ↔ succPredGalaxyEquiv L x y :=
  (succPredGalaxyCondensation L).mk_eq_mk_iff

/-- Non-strict comparison of galaxies. -/
@[simp, grind =] theorem mk_le_mk_iff {x y : L} :
    (mk x : SuccPredGalaxy L) ≤ mk y ↔ x ≤ y ∨ succPredGalaxyEquiv L x y :=
  (succPredGalaxyCondensation L).mk_le_mk_iff

/-- Strict comparison of galaxies. -/
@[simp, grind =] theorem mk_lt_mk_iff {x y : L} :
    (mk x : SuccPredGalaxy L) < mk y ↔ x < y ∧ ¬ succPredGalaxyEquiv L x y :=
  (succPredGalaxyCondensation L).mk_lt_mk_iff

/-- Bottom galaxy when `L` has a least element. -/
instance instOrderBot [OrderBot L] : OrderBot (SuccPredGalaxy L) where
  bot := mk ⊥
  bot_le g := ind (motive := fun g ↦ mk ⊥ ≤ g) (fun _ ↦ mk_le_mk_iff.mpr (Or.inl bot_le)) g

/-- The bottom galaxy is `mk ⊥`. -/
@[simp] theorem bot_eq_mk_bot [OrderBot L] : (⊥ : SuccPredGalaxy L) = mk (⊥ : L) := rfl

/-- Top galaxy when `L` has a greatest element. -/
instance instOrderTop [OrderTop L] : OrderTop (SuccPredGalaxy L) where
  top := mk ⊤
  le_top g := ind (motive := fun g ↦ g ≤ mk ⊤) (fun _ ↦ mk_le_mk_iff.mpr (Or.inl le_top)) g

/-- The top galaxy is `mk ⊤`. -/
@[simp] theorem top_eq_mk_top [OrderTop L] : (⊤ : SuccPredGalaxy L) = mk (⊤ : L) := rfl

/-- Convex fiber of `L` over a galaxy `g : SuccPredGalaxy L`. -/
@[expose] def Fiber (g : SuccPredGalaxy L) : Type u :=
  (succPredGalaxyCondensation L).quotientOrderHom.fiber g

/-- Definitional expansion of `SuccPredGalaxy.Fiber`. -/
theorem fiber_def (g : SuccPredGalaxy L) :
    g.Fiber = (succPredGalaxyCondensation L).quotientOrderHom.fiber g := rfl

/-- Membership in `g.Fiber` means `mk x = g`. -/
theorem mem_fiber_iff {g : SuccPredGalaxy L} {x : L} :
    (succPredGalaxyCondensation L).quotientOrderHom x = g ↔ mk x = g := Iff.rfl

/-- Every galaxy fiber set in `L` is order-convex (`Set.OrdConnected`). -/
theorem ordConnected_fiberSet (g : SuccPredGalaxy L) :
    Set.OrdConnected {x : L | (succPredGalaxyCondensation L).quotientOrderHom x = g} :=
  OrderHom.ordConnected_setOf_apply_eq (succPredGalaxyCondensation L).quotientOrderHom g

/-- Subtype `LinearOrder` on `g.Fiber`. -/
instance instLinearOrderFiber (g : SuccPredGalaxy L) : LinearOrder g.Fiber :=
  inferInstanceAs (LinearOrder {x : L // (succPredGalaxyCondensation L).quotientOrderHom x = g})

/-- Every galaxy fiber `g.Fiber` is nonempty. -/
instance instNonemptyFiber (g : SuccPredGalaxy L) : Nonempty g.Fiber :=
  let ⟨x, hx⟩ := surjective_mk g; ⟨⟨x, hx⟩⟩

/-- Every galaxy fiber `g.Fiber` inherits `SuccOrder` from `L`. -/
noncomputable instance instSuccOrderFiber (g : SuccPredGalaxy L) : SuccOrder g.Fiber :=
  let _ := ordConnected_fiberSet g
  inferInstanceAs (SuccOrder ↥{x : L | (succPredGalaxyCondensation L).quotientOrderHom x = g})

/-- Successor in `g.Fiber` commutes with coercion to `L`. -/
@[simp, grind =] theorem coe_succ_fiber {g : SuccPredGalaxy L} (x : g.Fiber) :
    (Order.succ x).1 = Order.succ x.1 :=
  let _ := ordConnected_fiberSet g
  _root_.coe_succ_of_mem
    ((mk_eq_mk_iff.mpr (succPredGalaxyEquiv_symm (succPredGalaxyEquiv_succ x.1))).trans x.2)

private lemma coe_succ_iterate_fiber {g : SuccPredGalaxy L} (x : g.Fiber) (n : ℕ) :
    (Order.succ^[n] x).1 = Order.succ^[n] x.1 := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_succ_fiber, ih]

/-- Every galaxy fiber `g.Fiber` is `IsSuccArchimedean`. -/
instance instIsSuccArchimedeanFiber (g : SuccPredGalaxy L) : IsSuccArchimedean g.Fiber where
  exists_succ_iterate_of_le {a b} hab := by
    have heqv := mk_eq_mk_iff.mp ((a.2 : mk a.1 = g).trans (b.2 : mk b.1 = g).symm)
    obtain ⟨n, hn⟩ := (succPredGalaxyEquiv_le_iff (Subtype.mk_le_mk.mp hab)).mp heqv
    exact ⟨n, Subtype.ext (by rw [coe_succ_iterate_fiber, ← hn])⟩

/-- Maximality in `g.Fiber` is equivalent to maximality in `L`. -/
@[simp] theorem isMax_fiber_iff {g : SuccPredGalaxy L} {x : g.Fiber} : IsMax x ↔ IsMax x.1 := by
  rw [← Order.succ_eq_iff_isMax, ← Order.succ_eq_iff_isMax]
  exact ⟨fun h ↦ by simpa only [coe_succ_fiber] using congrArg Subtype.val h,
    fun h ↦ Subtype.ext (by rw [coe_succ_fiber, h])⟩

/-- When `L` has no maximal element, no galaxy fiber `g.Fiber` has a maximal element. -/
instance noMaxOrder_fiber [NoMaxOrder L] (g : SuccPredGalaxy L) : NoMaxOrder g.Fiber :=
  ⟨fun x ↦ ⟨Order.succ x, lt_of_le_of_ne (Order.le_succ x) fun h ↦
    not_isMax x.1 (isMax_fiber_iff.mp (Order.succ_eq_iff_isMax.mp h.symm))⟩⟩

/-- Away from the top galaxy (when `[OrderTop L]`), `g.Fiber` has no maximal element. -/
theorem noMaxOrder_fiber_of_ne_top [OrderTop L] {g : SuccPredGalaxy L} (hg : g ≠ ⊤) :
    NoMaxOrder g.Fiber :=
  ⟨fun x ↦ ⟨Order.succ x, lt_of_le_of_ne (Order.le_succ x) fun h ↦ hg <|
    (x.2 : mk x.1 = g).symm.trans (congrArg mk (isMax_iff_eq_top.mp
      (isMax_fiber_iff.mp (Order.succ_eq_iff_isMax.mp h.symm))))⟩⟩
end Basic

section Pred
variable {L : Type u} [LinearOrder L] [SuccOrder L] [PredOrder L]
/-- When `[PredOrder L]`, every galaxy fiber `g.Fiber` inherits `PredOrder` from `L`. -/
noncomputable instance instPredOrderFiber (g : SuccPredGalaxy L) : PredOrder g.Fiber :=
  let _ := ordConnected_fiberSet g
  inferInstanceAs (PredOrder ↥{x : L | (succPredGalaxyCondensation L).quotientOrderHom x = g})

/-- When `[PredOrder L]`, every galaxy fiber `g.Fiber` is `IsPredArchimedean`. -/
instance instIsPredArchimedeanFiber (g : SuccPredGalaxy L) : IsPredArchimedean g.Fiber :=
  LinearOrder.isPredArchimedean_of_isSuccArchimedean

/-- Predecessor in `g.Fiber` commutes with coercion to `L`. -/
@[simp, grind =] theorem coe_pred_fiber {g : SuccPredGalaxy L} (x : g.Fiber) :
    (Order.pred x).1 = Order.pred x.1 :=
  let _ := ordConnected_fiberSet g
  _root_.coe_pred_of_mem
    ((mk_eq_mk_iff.mpr (succPredGalaxyEquiv_symm (succPredGalaxyEquiv_pred x.1))).trans x.2)

/-- Minimality in `g.Fiber` is equivalent to minimality in `L`. -/
@[simp] theorem isMin_fiber_iff {g : SuccPredGalaxy L} {x : g.Fiber} : IsMin x ↔ IsMin x.1 := by
  rw [← Order.pred_eq_iff_isMin, ← Order.pred_eq_iff_isMin]
  exact ⟨fun h ↦ by simpa only [coe_pred_fiber] using congrArg Subtype.val h,
    fun h ↦ Subtype.ext (by rw [coe_pred_fiber, h])⟩

/-- When `L` has no minimal element, no galaxy fiber `g.Fiber` has a minimal element. -/
instance noMinOrder_fiber [NoMinOrder L] (g : SuccPredGalaxy L) : NoMinOrder g.Fiber :=
  ⟨fun x ↦ ⟨Order.pred x, lt_of_le_of_ne (Order.pred_le x) fun h ↦
    not_isMin x.1 (isMin_fiber_iff.mp (Order.pred_eq_iff_isMin.mp h))⟩⟩

/-- Away from the bottom galaxy (when `[OrderBot L]`), `g.Fiber` has no minimal element. -/
theorem noMinOrder_fiber_of_ne_bot [OrderBot L] {g : SuccPredGalaxy L} (hg : g ≠ ⊥) :
    NoMinOrder g.Fiber :=
  ⟨fun x ↦ ⟨Order.pred x, lt_of_le_of_ne (Order.pred_le x) fun h ↦ hg <|
    (x.2 : mk x.1 = g).symm.trans (congrArg mk (isMin_iff_eq_bot.mp
      (isMin_fiber_iff.mp (Order.pred_eq_iff_isMin.mp h))))⟩⟩
end Pred

end SuccPredGalaxy

end GalaxyQuotient

/-! ### 3. Four-Way Classification of Archimedean SuccPred Galaxies -/

section Classification

/-- Isomorphism types of nonempty archimedean discrete linear orders (galaxies). -/
inductive SuccPredGalaxyClass : Type
  | int | nat | natDual | fin (k : ℕ)
  deriving DecidableEq

namespace SuccPredGalaxyClass

/-- Canonical representative linear order of each `SuccPredGalaxyClass`:
`ℤ`, `ℕ`, `ℕᵒᵈ`, or `Fin (k + 1)`. -/
@[expose] def Model : SuccPredGalaxyClass → Type
  | int => ℤ | nat => ℕ | natDual => ℕᵒᵈ | fin k => Fin (k + 1)

@[simp] theorem model_int : Model .int = ℤ := rfl

@[simp] theorem model_nat : Model .nat = ℕ := rfl

@[simp] theorem model_natDual : Model .natDual = ℕᵒᵈ := rfl

@[simp] theorem model_fin (k : ℕ) : Model (.fin k) = Fin (k + 1) := rfl

instance instLinearOrderModel : ∀ c : SuccPredGalaxyClass, LinearOrder c.Model
  | int => inferInstanceAs (LinearOrder ℤ) | nat => inferInstanceAs (LinearOrder ℕ)
  | natDual => inferInstanceAs (LinearOrder ℕᵒᵈ) | fin _ => inferInstanceAs (LinearOrder (Fin _))

instance instNonemptyModel : ∀ c : SuccPredGalaxyClass, Nonempty c.Model
  | int => inferInstanceAs (Nonempty ℤ) | nat => inferInstanceAs (Nonempty ℕ)
  | natDual => inferInstanceAs (Nonempty ℕᵒᵈ) | fin _ => inferInstanceAs (Nonempty (Fin _))

/-- Canonical classification of a galaxy `g : SuccPredGalaxy L` into `SuccPredGalaxyClass`. -/
noncomputable def classify {L : Type u} [LinearOrder L] [SuccOrder L]
    (g : SuccPredGalaxy L) : SuccPredGalaxyClass :=
  let _ := Classical.propDecidable
  if ∃ m : g.Fiber, IsMin m then
    if ∃ t : g.Fiber, IsMax t then .fin (Nat.card g.Fiber - 1) else .nat
  else if ∃ t : g.Fiber, IsMax t then .natDual else .int

end SuccPredGalaxyClass

private def finOrderIsoFinsetRange (n : ℕ) : Fin n ≃o Finset.range n where
  toFun i := ⟨i.1, Finset.mem_range.mpr i.2⟩; invFun x := ⟨x.1, Finset.mem_range.mp x.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

@[instance_reducible] private def orderBotOfIsMin {F : Type u} [LinearOrder F] (m : F)
    (hm : IsMin m) : OrderBot F :=
  { bot := m, bot_le := fun _ ↦ not_lt.mp fun (hy : _ < m) ↦ hy.not_ge (hm hy.le) }

@[instance_reducible] private def orderTopOfIsMax {F : Type u} [LinearOrder F] (t : F)
    (ht : IsMax t) : OrderTop F :=
  { top := t, le_top := fun _ ↦ not_lt.mp fun (hy : t < _) ↦ hy.not_ge (ht hy.le) }

private lemma nonempty_orderIso_int_of_arch {F : Type u} [LinearOrder F] [SuccOrder F]
    [PredOrder F] [IsSuccArchimedean F] [Nonempty F]
    (hmin : ¬ ∃ m : F, IsMin m) (hmax : ¬ ∃ t : F, IsMax t) : Nonempty (F ≃o ℤ) :=
  let _ : NoMinOrder F := ⟨fun x ↦ by by_contra! h; exact hmin ⟨x, fun y _ ↦ h y⟩⟩
  let _ : NoMaxOrder F := ⟨fun x ↦ by by_contra! h; exact hmax ⟨x, fun y _ ↦ h y⟩⟩
  ⟨orderIsoIntOfLinearSuccPredArch⟩

private lemma nonempty_orderIso_nat_of_arch {F : Type u} [LinearOrder F] [SuccOrder F]
    [PredOrder F] [IsSuccArchimedean F] (hmin : ∃ m : F, IsMin m)
    (hmax : ¬ ∃ t : F, IsMax t) : Nonempty (F ≃o ℕ) :=
  let ⟨m, hm⟩ := hmin
  let _ : OrderBot F := orderBotOfIsMin m hm
  let _ : NoMaxOrder F := ⟨fun x ↦ by by_contra! h; exact hmax ⟨x, fun y _ ↦ h y⟩⟩
  ⟨orderIsoNatOfLinearSuccPredArch⟩

private lemma nonempty_orderIso_natDual_of_arch {F : Type u} [LinearOrder F] [SuccOrder F]
    [PredOrder F] [IsSuccArchimedean F] (hmin : ¬ ∃ m : F, IsMin m)
    (hmax : ∃ t : F, IsMax t) : Nonempty (F ≃o ℕᵒᵈ) :=
  let ⟨t, ht⟩ := hmax
  let _ : OrderBot Fᵒᵈ := orderBotOfIsMin (OrderDual.toDual t) ht.toDual
  let _ : NoMaxOrder Fᵒᵈ := ⟨fun x ↦ by
    by_contra! h; exact hmin ⟨OrderDual.ofDual x, fun y _ ↦ h (OrderDual.toDual y)⟩⟩
  ⟨OrderIso.dual (orderIsoNatOfLinearSuccPredArch (ι := Fᵒᵈ))⟩

private lemma exists_fin_orderIso_of_arch {F : Type u} [LinearOrder F] [SuccOrder F]
    [PredOrder F] [IsSuccArchimedean F] (hmin : ∃ m : F, IsMin m)
    (hmax : ∃ t : F, IsMax t) : ∃ k : ℕ, Nonempty (F ≃o Fin (k + 1)) :=
  let ⟨m, hm⟩ := hmin; let ⟨t, ht⟩ := hmax
  let _ : OrderBot F := orderBotOfIsMin m hm; let _ : OrderTop F := orderTopOfIsMax t ht
  ⟨(_root_.toZ (⊥ : F) (⊤ : F)).toNat,
    ⟨orderIsoRangeOfLinearSuccPredArch.trans (finOrderIsoFinsetRange _).symm⟩⟩

private lemma card_fin_succ_of_orderIso {F : Type u} [LinearOrder F] {k : ℕ}
    (e : F ≃o Fin (k + 1)) : Nat.card F - 1 = k := by
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_sub_cancel]

/-- Every galaxy fiber `g.Fiber` is order-isomorphic to `(SuccPredGalaxyClass.classify g).Model`. -/
theorem succPredGalaxy_classify_spec {L : Type u} [LinearOrder L] [SuccOrder L] [PredOrder L]
    (g : SuccPredGalaxy L) : Nonempty (g.Fiber ≃o (SuccPredGalaxyClass.classify g).Model) := by
  classical
  by_cases hmin : ∃ m : g.Fiber, IsMin m <;> by_cases hmax : ∃ t : g.Fiber, IsMax t
  · obtain ⟨k, ⟨e⟩⟩ := exists_fin_orderIso_of_arch hmin hmax
    have hcls : SuccPredGalaxyClass.classify g = .fin k := by
      simp only [SuccPredGalaxyClass.classify, ite_eq_left_iff.mpr fun h ↦ absurd hmin h,
        ite_eq_left_iff.mpr fun h ↦ absurd hmax h, card_fin_succ_of_orderIso e]
    rw [hcls]; exact ⟨e⟩
  · have hcls : SuccPredGalaxyClass.classify g = .nat := by
      simp only [SuccPredGalaxyClass.classify, ite_eq_left_iff.mpr fun h ↦ absurd hmin h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hmax]
    rw [hcls]; exact nonempty_orderIso_nat_of_arch hmin hmax
  · have hcls : SuccPredGalaxyClass.classify g = .natDual := by
      simp only [SuccPredGalaxyClass.classify, ite_eq_right_iff.mpr fun h ↦ absurd h hmin,
        ite_eq_left_iff.mpr fun h ↦ absurd hmax h]
    rw [hcls]; exact nonempty_orderIso_natDual_of_arch hmin hmax
  · have hcls : SuccPredGalaxyClass.classify g = .int := by
      simp only [SuccPredGalaxyClass.classify, ite_eq_right_iff.mpr fun h ↦ absurd h hmin,
        ite_eq_right_iff.mpr fun h ↦ absurd h hmax]
    rw [hcls]; exact nonempty_orderIso_int_of_arch hmin hmax

private lemma exists_isMin_model_iff : ∀ c : SuccPredGalaxyClass,
    (∃ m : c.Model, IsMin m) ↔ c = .nat ∨ ∃ k, c = .fin k
  | .int => ⟨fun ⟨(m : ℤ), hm⟩ ↦ (not_isMin m hm).elim, by rintro (h | ⟨_, h⟩) <;> cases h⟩
  | .nat => ⟨fun _ ↦ Or.inl rfl, fun _ ↦ show ∃ m : ℕ, IsMin m from ⟨⊥, isMin_bot⟩⟩
  | .natDual =>
    ⟨fun ⟨(m : ℕᵒᵈ), hm⟩ ↦ (not_isMin m hm).elim, by rintro (h | ⟨_, h⟩) <;> cases h⟩
  | .fin k =>
    ⟨fun _ ↦ Or.inr ⟨k, rfl⟩, fun _ ↦ show ∃ m : Fin (k + 1), IsMin m from ⟨⊥, isMin_bot⟩⟩

private lemma exists_isMax_model_iff : ∀ c : SuccPredGalaxyClass,
    (∃ t : c.Model, IsMax t) ↔ c = .natDual ∨ ∃ k, c = .fin k
  | .int => ⟨fun ⟨(t : ℤ), ht⟩ ↦ (not_isMax t ht).elim, by rintro (h | ⟨_, h⟩) <;> cases h⟩
  | .nat => ⟨fun ⟨(t : ℕ), ht⟩ ↦ (not_isMax t ht).elim, by rintro (h | ⟨_, h⟩) <;> cases h⟩
  | .natDual => ⟨fun _ ↦ Or.inl rfl, fun _ ↦ show ∃ t : ℕᵒᵈ, IsMax t from ⟨⊤, isMax_top⟩⟩
  | .fin k =>
    ⟨fun _ ↦ Or.inr ⟨k, rfl⟩, fun _ ↦ show ∃ t : Fin (k + 1), IsMax t from ⟨⊤, isMax_top⟩⟩

/-- Two canonical galaxy models are order-isomorphic iff their `SuccPredGalaxyClass`es agree. -/
theorem succPredGalaxyClass_model_orderIso_iff {c₁ c₂ : SuccPredGalaxyClass} :
    Nonempty (c₁.Model ≃o c₂.Model) ↔ c₁ = c₂ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨OrderIso.refl _⟩⟩
  have hmin : (∃ m : c₁.Model, IsMin m) ↔ (∃ m : c₂.Model, IsMin m) :=
    ⟨fun ⟨m, hm⟩ ↦ ⟨e m, e.isMin_apply.mpr hm⟩, fun ⟨m, hm⟩ ↦ ⟨e.symm m, e.symm.isMin_apply.mpr hm⟩⟩
  have hmax : (∃ t : c₁.Model, IsMax t) ↔ (∃ t : c₂.Model, IsMax t) :=
    ⟨fun ⟨t, ht⟩ ↦ ⟨e t, e.isMax_apply.mpr ht⟩, fun ⟨t, ht⟩ ↦ ⟨e.symm t, e.symm.isMax_apply.mpr ht⟩⟩
  rw [exists_isMin_model_iff, exists_isMin_model_iff] at hmin
  rw [exists_isMax_model_iff, exists_isMax_model_iff] at hmax
  rcases c₁ with _ | _ | _ | k₁ <;> rcases c₂ with _ | _ | _ | k₂
  all_goals try (first | rfl | (exfalso; simp_all; done))
  have hc : Nat.card (SuccPredGalaxyClass.fin k₁).Model =
      Nat.card (SuccPredGalaxyClass.fin k₂).Model := Nat.card_congr e.toEquiv
  simp only [SuccPredGalaxyClass.model_fin, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  exact congrArg SuccPredGalaxyClass.fin (by omega)

/-- **Four-way classification of `SuccPred` galaxies**: every galaxy fiber `g.Fiber` is
order-isomorphic to a unique canonical model `c.Model` (`ℤ`, `ℕ`, `ℕᵒᵈ`, or `Fin (k + 1)`). -/
theorem succPredGalaxy_classification {L : Type u} [LinearOrder L] [SuccOrder L] [PredOrder L]
    (g : SuccPredGalaxy L) : ∃! c : SuccPredGalaxyClass, Nonempty (g.Fiber ≃o c.Model) := by
  refine ⟨SuccPredGalaxyClass.classify g, succPredGalaxy_classify_spec g, fun c ⟨hc⟩ ↦ ?_⟩
  obtain ⟨hcls⟩ := succPredGalaxy_classify_spec g
  exact succPredGalaxyClass_model_orderIso_iff.mp ⟨hc.symm.trans hcls⟩

/-- A galaxy fiber is order-isomorphic to `ℤ` iff it has neither minimum nor maximum. -/
theorem nonempty_fiber_orderIso_int_iff {L : Type u} [LinearOrder L] [SuccOrder L] [PredOrder L]
    (g : SuccPredGalaxy L) :
    Nonempty (g.Fiber ≃o ℤ) ↔ (¬ ∃ m : g.Fiber, IsMin m) ∧ (¬ ∃ t : g.Fiber, IsMax t) :=
  ⟨fun ⟨e⟩ ↦ ⟨fun ⟨m, hm⟩ ↦ not_isMin (e m) (e.isMin_apply.mpr hm),
    fun ⟨t, ht⟩ ↦ not_isMax (e t) (e.isMax_apply.mpr ht)⟩,
    fun ⟨hmin, hmax⟩ ↦ nonempty_orderIso_int_of_arch hmin hmax⟩

/-- A galaxy fiber is order-isomorphic to `ℕ` iff it has a minimum and no maximum. -/
theorem nonempty_fiber_orderIso_nat_iff {L : Type u} [LinearOrder L] [SuccOrder L] [PredOrder L]
    (g : SuccPredGalaxy L) :
    Nonempty (g.Fiber ≃o ℕ) ↔ (∃ m : g.Fiber, IsMin m) ∧ (¬ ∃ t : g.Fiber, IsMax t) :=
  ⟨fun ⟨e⟩ ↦ ⟨⟨e.symm (⊥ : ℕ), e.symm.isMin_apply.mpr isMin_bot⟩,
    fun ⟨t, ht⟩ ↦ not_isMax (e t) (e.isMax_apply.mpr ht)⟩,
    fun ⟨hmin, hmax⟩ ↦ nonempty_orderIso_nat_of_arch hmin hmax⟩

/-- A galaxy fiber is order-isomorphic to `ℕᵒᵈ` iff it has no minimum and a maximum. -/
theorem nonempty_fiber_orderIso_natDual_iff {L : Type u} [LinearOrder L] [SuccOrder L]
    [PredOrder L] (g : SuccPredGalaxy L) :
    Nonempty (g.Fiber ≃o ℕᵒᵈ) ↔ (¬ ∃ m : g.Fiber, IsMin m) ∧ (∃ t : g.Fiber, IsMax t) :=
  ⟨fun ⟨e⟩ ↦ ⟨fun ⟨m, hm⟩ ↦ not_isMin (e m) (e.isMin_apply.mpr hm),
    ⟨e.symm (⊤ : ℕᵒᵈ), e.symm.isMax_apply.mpr isMax_top⟩⟩,
    fun ⟨hmin, hmax⟩ ↦ nonempty_orderIso_natDual_of_arch hmin hmax⟩

/-- A galaxy fiber is order-isomorphic to some `Fin (k + 1)` iff it has both min and max. -/
theorem exists_nonempty_fiber_orderIso_fin_iff {L : Type u} [LinearOrder L] [SuccOrder L]
    [PredOrder L] (g : SuccPredGalaxy L) :
    (∃ k : ℕ, Nonempty (g.Fiber ≃o Fin (k + 1))) ↔
      (∃ m : g.Fiber, IsMin m) ∧ (∃ t : g.Fiber, IsMax t) :=
  ⟨fun ⟨k, ⟨e⟩⟩ ↦ ⟨⟨e.symm (⊥ : Fin (k + 1)), e.symm.isMin_apply.mpr isMin_bot⟩,
    ⟨e.symm (⊤ : Fin (k + 1)), e.symm.isMax_apply.mpr isMax_top⟩⟩,
    fun ⟨hmin, hmax⟩ ↦ exists_fin_orderIso_of_arch hmin hmax⟩

end Classification

/-! ### 4. General Lexicographic Galaxy and Z-Decompositions -/

section LexDecomposition

/-- General lexicographic-sum reconstruction of any linear `SuccOrder L` over `SuccPredGalaxy L`. -/
@[expose] def discreteLinearOrderSigmaGalaxyOrderIso (L : Type u) [LinearOrder L] [SuccOrder L] :
    L ≃o Σₗ g : SuccPredGalaxy L, g.Fiber := (succPredGalaxyCondensation L).fiberSigmaOrderIso

@[simp, grind =] theorem discreteLinearOrderSigmaGalaxyOrderIso_apply (L : Type u) [LinearOrder L]
    [SuccOrder L] (x : L) :
    discreteLinearOrderSigmaGalaxyOrderIso L x = toLex ⟨SuccPredGalaxy.mk x, ⟨x, rfl⟩⟩ := rfl

@[simp, grind =] theorem discreteLinearOrderSigmaGalaxyOrderIso_symm_apply (L : Type u)
    [LinearOrder L] [SuccOrder L] (p : Σₗ g : SuccPredGalaxy L, g.Fiber) :
    (discreteLinearOrderSigmaGalaxyOrderIso L).symm p = (ofLex p).2.1 := rfl

/-- **Unbounded discrete `ℤ`-decomposition**: any discrete linear order without endpoints
decomposes as `SuccPredGalaxy L ×ₗ ℤ`. -/
theorem discreteLinearOrder_lexGalaxyZDecomposition (L : Type u) [LinearOrder L] [SuccOrder L]
    [PredOrder L] [NoMinOrder L] [NoMaxOrder L] : Nonempty (L ≃o SuccPredGalaxy L ×ₗ ℤ) :=
  have hfiber : ∀ g : SuccPredGalaxy L, Nonempty (g.Fiber ≃o ℤ) := fun _ ↦
    ⟨orderIsoIntOfLinearSuccPredArch⟩
  ⟨(discreteLinearOrderSigmaGalaxyOrderIso L).trans
    ((OrderIso.sigmaLexCongr (OrderIso.refl (SuccPredGalaxy L))
      (fun g ↦ Classical.choice (hfiber g))).trans (OrderIso.sigmaLexProdLex _ ℤ))⟩

/-- **Nonstandard `Th(ℕ, <)` model decomposition**: any discrete linear order with a bottom element
and no maximal element decomposes as `ℕ ⊕ₗ ({g : SuccPredGalaxy L // ⊥ < g} ×ₗ ℤ)`. -/
theorem nonstandardNatModel_lexGalaxyZDecomposition (L : Type u) [LinearOrder L] [SuccOrder L]
    [PredOrder L] [OrderBot L] [NoMaxOrder L] :
    Nonempty (L ≃o ℕ ⊕ₗ ({g : SuccPredGalaxy L // ⊥ < g} ×ₗ ℤ)) := by
  let H : Set L := {x : L | SuccPredGalaxy.mk x = ⊥}
  have hH : IsLowerSet H := fun _ _ hyx hx ↦
    le_antisymm (hx ▸ (SuccPredGalaxy.mk_le_mk_iff.mpr (Or.inl hyx))) bot_le
  let eBotIso : ↥H ≃o (⊥ : SuccPredGalaxy L).Fiber :=
    ⟨⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  let _ : OrderBot (⊥ : SuccPredGalaxy L).Fiber :=
    { bot := ⟨⊥, rfl⟩, bot_le := fun _ ↦ Subtype.mk_le_mk.mpr bot_le }
  let φ : ↥(Hᶜ) →o {g : SuccPredGalaxy L // ⊥ < g} :=
    ⟨fun x ↦ ⟨SuccPredGalaxy.mk x.1, bot_lt_iff_ne_bot.mpr x.2⟩,
      fun _ _ hxy ↦ Subtype.mk_le_mk.mpr (SuccPredGalaxy.mk_le_mk_iff.mpr (Or.inl hxy))⟩
  have hfib : ∀ g : {g : SuccPredGalaxy L // ⊥ < g}, Nonempty (φ.fiber g ≃o ℤ) := fun ⟨g, hg⟩ ↦
    let eF : φ.fiber ⟨g, hg⟩ ≃o g.Fiber :=
      ⟨⟨fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩,
        fun y ↦ ⟨⟨y.1, fun hbot ↦ hg.ne' (y.2.symm.trans hbot)⟩, Subtype.ext y.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    have _ := SuccPredGalaxy.noMinOrder_fiber_of_ne_bot hg.ne'
    ⟨eF.trans orderIsoIntOfLinearSuccPredArch⟩
  exact ⟨(PaperLib.IsLowerSet.sumLexComplOrderIso hH).trans (OrderIso.sumLexCongr
    (eBotIso.trans orderIsoNatOfLinearSuccPredArch)
    ((OrderHom.fiberSigmaOrderIso φ).trans ((OrderIso.sigmaLexCongr (OrderIso.refl _)
      fun g ↦ Classical.choice (hfib g)).trans (OrderIso.sigmaLexProdLex _ ℤ))))⟩

end LexDecomposition

/-! ### 5. Ehrenfeucht–Fraïssé Characterization of Elementary Equivalence -/

section EhrenfeuchtFraisse

private lemma infinite_orderDual (M : Type*) [Infinite M] : Infinite Mᵒᵈ :=
  Infinite.of_injective (OrderDual.toDual : M → Mᵒᵈ) OrderDual.toDual.injective

private lemma succ_iterate_toDual {M : Type*} [Preorder M] [PredOrder M] (x : M) (n : ℕ) :
    Order.succ^[n] (OrderDual.toDual x) = OrderDual.toDual (Order.pred^[n] x) := by
  induction n generalizing x with
  | zero => rfl | succ _ ih => simp only [Function.iterate_succ_apply]; exact ih _

private lemma pred_iterate_toDual {M : Type*} [Preorder M] [SuccOrder M] (x : M) (n : ℕ) :
    Order.pred^[n] (OrderDual.toDual x) = OrderDual.toDual (Order.succ^[n] x) := by
  induction n generalizing x with
  | zero => rfl | succ _ ih => simp only [Function.iterate_succ_apply]; exact ih _

private lemma not_isMax_succ_iterate_of_infinite_of_isMin {M : Type*} [LinearOrder M]
    [SuccOrder M] [Infinite M] {m : M} (hm : IsMin m) (e : ℕ) : ¬ IsMax (Order.succ^[e] m) := by
  intro hmax
  have hsurj : Function.Surjective (fun k : Fin (e + 1) ↦ Order.succ^[k.1] m) := fun z ↦
    let ⟨k, hke, hzk⟩ := exists_succ_iterate_of_le_of_le_succ_iterate (x := m) (y := z)
      (not_lt.mp fun h ↦ h.not_ge (hm h.le)) (not_lt.mp fun h ↦ h.not_ge (hmax h.le))
    ⟨⟨k, Nat.lt_succ_of_le hke⟩, hzk.symm⟩
  have _ : Finite M := Finite.of_surjective _ hsurj; exact not_finite M

private lemma not_isMin_pred_iterate_of_infinite_of_isMax {M : Type*} [LinearOrder M]
    [PredOrder M] [Infinite M] {t : M} (ht : IsMax t) (e : ℕ) : ¬ IsMin (Order.pred^[e] t) := by
  have _ := infinite_orderDual M
  have h := not_isMax_succ_iterate_of_infinite_of_isMin (M := Mᵒᵈ) ht.toDual e
  rwa [succ_iterate_toDual] at h

section IterateHelpers

variable {M : Type*} [LinearOrder M] [SuccOrder M] [PredOrder M]

private lemma lt_pred_iterate_iff_succ_iterate_lt {a : M} {r : ℕ}
    (ha : ∀ e < r, ¬ IsMin (Order.pred^[e] a)) (u : M) :
    u < Order.pred^[r] a ↔ Order.succ^[r] u < a := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply' Order.pred, Function.iterate_succ_apply' Order.succ]
    have hstep := ih fun e he ↦ ha e (he.trans (Nat.lt_succ_self r))
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hlt := (hstep (Order.succ u)).mp ((Order.succ_le_of_lt h).trans_lt
        (Order.pred_lt_of_not_isMin (ha r (Nat.lt_succ_self r))))
      rwa [← Function.iterate_succ_apply Order.succ, Function.iterate_succ_apply' Order.succ] at hlt
    · have hlt := (hstep (Order.succ u)).mpr (by
        rwa [← Function.iterate_succ_apply Order.succ, Function.iterate_succ_apply' Order.succ])
      exact (Order.lt_succ_of_not_isMax fun hm ↦
        hm.not_lt (hm.succ_eq ▸ hlt)).trans_le (Order.le_pred_of_lt hlt)

private lemma pred_iterate_succ_iterate_eq {x : M} {c : ℕ}
    (hx : ∀ e < c, ¬ IsMax (Order.succ^[e] x)) : Order.pred^[c] (Order.succ^[c] x) = x :=
  match c with
  | 0 => rfl
  | c + 1 => Order.pred_succ_iterate_of_not_isMax x (c + 1) (hx c (Nat.lt_succ_self c))

private lemma succ_iterate_pred_iterate_eq {x : M} {c : ℕ}
    (hx : ∀ e < c, ¬ IsMin (Order.pred^[e] x)) : Order.succ^[c] (Order.pred^[c] x) = x := by
  apply OrderDual.toDual.injective; rw [← pred_iterate_toDual, ← succ_iterate_toDual]
  exact pred_iterate_succ_iterate_eq (M := Mᵒᵈ) fun e he ↦ by
    rw [succ_iterate_toDual]; exact fun h ↦ hx e he h.ofDual

private lemma lt_pred_iterate_iff_succ_iterate_lt_of_infinite (u a : M) (r : ℕ) :
    u < Order.pred^[r] a ↔ Order.succ^[r] u < a := by
  classical
  by_cases ha : ∀ e < r, ¬ IsMin (Order.pred^[e] a)
  · exact lt_pred_iterate_iff_succ_iterate_lt ha u
  · push Not at ha; let e := Nat.find ha
    have he_lt := (Nat.find_spec ha).1; have he_min := (Nat.find_spec ha).2
    have hnotMin : ∀ j < e, ¬ IsMin (Order.pred^[j] a) := fun j hj ↦ by
      have hs := Nat.find_min ha hj; push Not at hs; exact hs (hj.trans he_lt)
    have hpred_r : Order.pred^[r] a = Order.pred^[e] a := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he_lt.le
      rw [hk, Nat.add_comm,
        Function.iterate_add_apply]; exact Function.iterate_fixed he_min.pred_eq k
    refine iff_of_false (fun h ↦ by rw [hpred_r] at h; exact h.not_ge (he_min h.le)) fun h ↦ ?_
    have hle1 : a ≤ Order.succ^[r] (Order.pred^[e] a) := by
      conv_lhs => rw [← succ_iterate_pred_iterate_eq hnotMin]
      exact Monotone.monotone_iterate_of_le_map Order.succ_mono (Order.le_succ _) he_lt.le
    exact h.not_ge (hle1.trans ((Order.succ_mono.iterate r)
      (not_lt.mp fun hlt ↦ hlt.not_ge (he_min hlt.le))))

private lemma pred_iterate_succ_iterate_of_le {x : M} {d c : ℕ} (hdc : d ≤ c)
    (hx : ∀ e < c, ¬ IsMax (Order.succ^[e] x)) :
    Order.pred^[d] (Order.succ^[c] x) = Order.succ^[c - d] x := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hdc
  rw [show c - d = r by omega, hr, Function.iterate_add_apply Order.succ d r x]
  exact pred_iterate_succ_iterate_eq fun e he ↦ by
    rw [← Function.iterate_add_apply Order.succ]; exact hx (e + r) (by omega)

private lemma pred_iterate_succ_iterate_of_lt {x : M} {c d : ℕ} (hcd : c < d)
    (hx : ∀ e < c, ¬ IsMax (Order.succ^[e] x)) :
    Order.pred^[d] (Order.succ^[c] x) = Order.pred^[d - c] x := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hcd.le
  rw [show d - c = r by omega, hr, Nat.add_comm, Function.iterate_add_apply Order.pred,
    pred_iterate_succ_iterate_eq hx]

private lemma isMin_pred_iterate_succ_iterate_iff [Infinite M] {m : M} (hm : IsMin m) (c d : ℕ) :
    IsMin (Order.pred^[d] (Order.succ^[c] m)) ↔ c ≤ d := by
  have hnotMax : ∀ e < c, ¬ IsMax (Order.succ^[e] m) :=
    fun e _ ↦ not_isMax_succ_iterate_of_infinite_of_isMin hm e
  rcases le_or_gt d c with hdc | hcd
  · rw [pred_iterate_succ_iterate_of_le hdc hnotMax]
    by_cases h0 : c - d = 0
    · rw [h0, Function.iterate_zero_apply]; exact iff_of_true hm (by omega)
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero h0)
      rw [hk, Function.iterate_succ_apply' Order.succ]
      exact iff_of_false (not_isMin_of_lt (Order.lt_succ_of_not_isMax
        (not_isMax_succ_iterate_of_infinite_of_isMin hm k))) (by omega)
  · rw [pred_iterate_succ_iterate_of_lt hcd hnotMax, Function.iterate_fixed hm.pred_eq]
    exact iff_of_true hm hcd.le

private lemma isMax_succ_iterate_pred_iterate_iff [Infinite M] {t : M} (ht : IsMax t) (c d : ℕ) :
    IsMax (Order.succ^[d] (Order.pred^[c] t)) ↔ c ≤ d := by
  have _ := infinite_orderDual M
  have h := isMin_pred_iterate_succ_iterate_iff (M := Mᵒᵈ) ht.toDual c d
  rwa [succ_iterate_toDual, pred_iterate_toDual, isMin_toDual_iff] at h

end IterateHelpers

private lemma succ_iterate_lt_succ_iterate_iff_of_not_isMax {M : Type*} [LinearOrder M]
    [SuccOrder M] {u v : M} {c : ℕ} (hv : ∀ e < c, ¬ IsMax (Order.succ^[e] v)) :
    Order.succ^[c] u < Order.succ^[c] v ↔ u < v := by
  cases c with
  | zero => rfl
  | succ c =>
    rw [Function.iterate_succ_apply' Order.succ, Function.iterate_succ_apply' Order.succ]
    have hc := hv c (Nat.lt_succ_self c); rw [Order.lt_succ_iff_of_not_isMax hc]
    refine ⟨fun h ↦ by_contra fun hvu ↦ ?_, fun huv ↦ ?_⟩
    · have hle := (Order.succ_mono.iterate c) (not_lt.mp hvu)
      exact hc ((le_antisymm ((Order.le_succ _).trans h) hle) ▸ Order.max_of_succ_le (h.trans hle))
    · rw [← Function.iterate_succ_apply' Order.succ, Function.iterate_succ_apply Order.succ]
      exact (Order.succ_mono.iterate c) (Order.succ_le_of_lt huv)

private lemma le_succ_iterate_iff_pred_iterate_le {M : Type*} [Preorder M] [SuccOrder M]
    [PredOrder M] (a b : M) (n : ℕ) : Order.pred^[n] a ≤ b ↔ a ≤ Order.succ^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply Order.pred, Function.iterate_succ_apply' Order.succ]
    exact (ih _ _).trans Order.pred_le_iff_le_succ

private lemma exists_minimal_succ_iterate_le {M : Type*} [LinearOrder M] [SuccOrder M]
    {a x : M} {K' : ℕ} (hax : a ≤ x) (hxK : x ≤ Order.succ^[K'] a) :
    ∃ c ≤ K', (∀ e < c, ¬ IsMax (Order.succ^[e] a)) ∧ x = Order.succ^[c] a := by
  classical
  have hC : ∃ c ≤ K', x ≤ Order.succ^[c] a := ⟨K', le_rfl, hxK⟩
  let c := Nat.find hC; have hc_le := (Nat.find_spec hC).1; have hxc := (Nat.find_spec hC).2
  refine ⟨c, hc_le, fun e he hmax ↦ ?_, ?_⟩
  · have hxe := not_le.mp fun hle ↦ (Nat.find_min hC he) ⟨he.le.trans hc_le, hle⟩
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le he.le
    have hsucc : Order.succ^[c] a = Order.succ^[e] a := by
      rw [hr, Nat.add_comm, Function.iterate_add_apply]; exact Function.iterate_fixed hmax.succ_eq r
    exact hxe.not_ge (hsucc ▸ hxc)
  · rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
    · have hxc' : x ≤ Order.succ^[0] a := hc0 ▸ hxc
      rw [Function.iterate_zero_apply] at hxc'; rw [hc0, Function.iterate_zero_apply]
      exact le_antisymm hxc' hax
    · obtain ⟨c', hc'⟩ := Nat.exists_eq_add_of_le' hc_pos
      have hlt : Order.succ^[c'] a < x :=
        not_le.mp fun hle ↦ (Nat.find_min hC (by omega)) ⟨by omega, hle⟩
      exact le_antisymm hxc
        (by rw [hc', Function.iterate_succ_apply' Order.succ]; exact Order.succ_le_of_lt hlt)

private def distBound : ℕ → ℕ | 0 => 0 | k + 1 => 2 * distBound k + 1

private lemma distBound_eq (k : ℕ) : distBound k = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [distBound, ih, Nat.pow_succ]; have := Nat.one_le_pow k 2 (by omega); omega

section DistAgreeSection

variable {M : Type u} {N : Type v}
variable [LinearOrder M] [SuccOrder M] [PredOrder M] [LinearOrder N] [SuccOrder N] [PredOrder N]

private def DistAgree (K : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  (∀ i j, a i ≤ a j ↔ b i ≤ b j) ∧
  (∀ i j, ∀ d ≤ K, Order.succ^[d] (a i) < a j ↔ Order.succ^[d] (b i) < b j) ∧
  (∀ i, ∀ d ≤ K, IsMin (Order.pred^[d] (a i)) ↔ IsMin (Order.pred^[d] (b i))) ∧
  (∀ i, ∀ d ≤ K, IsMax (Order.succ^[d] (a i)) ↔ IsMax (Order.succ^[d] (b i)))

private lemma DistAgree.mono {K K' n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : DistAgree K a b) (hK : K' ≤ K) : DistAgree K' a b :=
  ⟨h.1, fun i j d hd ↦ h.2.1 i j d (hd.trans hK),
    fun i d hd ↦ h.2.2.1 i d (hd.trans hK), fun i d hd ↦ h.2.2.2 i d (hd.trans hK)⟩

private lemma DistAgree.symm {K n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : DistAgree K a b) :
    DistAgree K b a :=
  ⟨fun i j ↦ (h.1 i j).symm, fun i j d hd ↦ (h.2.1 i j d hd).symm,
    fun i d hd ↦ (h.2.2.1 i d hd).symm, fun i d hd ↦ (h.2.2.2 i d hd).symm⟩

private lemma DistAgree.snoc {K K' n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : DistAgree K a b)
    (hK : K' ≤ K) {x : M} {y : N} (hle : ∀ j, (x ≤ a j ↔ y ≤ b j) ∧ (a j ≤ x ↔ b j ≤ y))
    (hlt : ∀ j, ∀ d ≤ K', (Order.succ^[d] x < a j ↔ Order.succ^[d] y < b j) ∧
      (Order.succ^[d] (a j) < x ↔ Order.succ^[d] (b j) < y))
    (hmin : ∀ d ≤ K', IsMin (Order.pred^[d] x) ↔ IsMin (Order.pred^[d] y))
    (hmax : ∀ d ≤ K', IsMax (Order.succ^[d] x) ↔ IsMax (Order.succ^[d] y)) :
    DistAgree K' (Fin.snoc a x) (Fin.snoc b y) := by
  refine ⟨fun i j ↦ ?_, fun i j d hd ↦ ?_, fun i d hd ↦ ?_, fun i d hd ↦ ?_⟩
  · cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
    exacts [iff_of_true le_rfl le_rfl, (hle _).1, (hle _).2, h.1 _ _]
  · cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
    exacts [iff_of_false (Order.le_succ_iterate d x).not_gt (Order.le_succ_iterate d y).not_gt,
      (hlt _ d hd).1, (hlt _ d hd).2, h.2.1 _ _ d (hd.trans hK)]
  · cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
    exacts [hmin d hd, h.2.2.1 _ d (hd.trans hK)]
  · cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
    exacts [hmax d hd, h.2.2.2 _ d (hd.trans hK)]

private lemma DistAgree.snoc_of_far {K K' n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : DistAgree K a b) (hK : K' ≤ K) {x : M} {y : N} (hne : ∀ j, a j ≠ x)
    (hbelow : ∀ j, a j < x → (∀ d ≤ K', Order.succ^[d] (a j) < x ∧ Order.succ^[d] (b j) < y))
    (habove : ∀ j, x < a j → (∀ d ≤ K', Order.succ^[d] x < a j ∧ Order.succ^[d] y < b j))
    (hmin : ∀ d ≤ K', IsMin (Order.pred^[d] x) ↔ IsMin (Order.pred^[d] y))
    (hmax : ∀ d ≤ K', IsMax (Order.succ^[d] x) ↔ IsMax (Order.succ^[d] y)) :
    DistAgree K' (Fin.snoc a x) (Fin.snoc b y) := by
  refine h.snoc hK (fun j ↦ ?_) (fun j d hd ↦ ?_) hmin hmax
  · rcases lt_or_gt_of_ne (hne j) with hj | hj
    · have hyj : b j < y := by simpa using (hbelow j hj 0 K'.zero_le).2
      exact ⟨iff_of_false hj.not_ge hyj.not_ge, iff_of_true hj.le hyj.le⟩
    · have hyj : y < b j := by simpa using (habove j hj 0 K'.zero_le).2
      exact ⟨iff_of_true hj.le hyj.le, iff_of_false hj.not_ge hyj.not_ge⟩
  · rcases lt_or_gt_of_ne (hne j) with hj | hj
    · have hy0 : b j < y := by simpa using (hbelow j hj 0 K'.zero_le).2
      exact ⟨iff_of_false (hj.le.trans (Order.le_succ_iterate d x)).not_gt
        (hy0.le.trans (Order.le_succ_iterate d y)).not_gt,
        iff_of_true (hbelow j hj d hd).1 (hbelow j hj d hd).2⟩
    · have hy0 : y < b j := by simpa using (habove j hj 0 K'.zero_le).2
      exact ⟨iff_of_true (habove j hj d hd).1 (habove j hj d hd).2, iff_of_false
        (hj.le.trans (Order.le_succ_iterate d (a j))).not_gt
        (hy0.le.trans (Order.le_succ_iterate d (b j))).not_gt⟩

private lemma DistAgree.exists_snoc_near_above {K K' n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : DistAgree K a b) (hK : 2 * K' ≤ K) {i : Fin n} {c : ℕ} (hc : c ≤ K')
    (hnotMax : ∀ e < c, ¬ IsMax (Order.succ^[e] (a i))) {x : M} (hx : x = Order.succ^[c] (a i)) :
    ∃ y : N, DistAgree K' (Fin.snoc a x) (Fin.snoc b y) := by
  subst hx
  have hb_notMax : ∀ e < c, ¬ IsMax (Order.succ^[e] (b i)) :=
    fun e he ↦ (h.2.2.2 i e (by omega)).not.mp (hnotMax e he)
  have hlt : ∀ j, ∀ d ≤ K',
      (Order.succ^[d] (Order.succ^[c] (a i)) < a j ↔
        Order.succ^[d] (Order.succ^[c] (b i)) < b j) ∧
      (Order.succ^[d] (a j) < Order.succ^[c] (a i) ↔
        Order.succ^[d] (b j) < Order.succ^[c] (b i)) := fun j d hd ↦ by
    refine ⟨by simp only [← Function.iterate_add_apply Order.succ]; exact h.2.1 i j _ (by omega),
      ?_⟩
    rcases le_or_gt c d with hcd | hdc
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hcd
      rw [hm, Function.iterate_add_apply Order.succ c m,
        Function.iterate_add_apply Order.succ c m,
        succ_iterate_lt_succ_iterate_iff_of_not_isMax (fun e he ↦ hnotMax e (by omega)),
        succ_iterate_lt_succ_iterate_iff_of_not_isMax (fun e he ↦ hb_notMax e (by omega))]
      exact h.2.1 j i m (by omega)
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hdc.le
      obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le' (by omega : 0 < r)
      have ha_sub : ∀ e < d, ¬ IsMax (Order.succ^[e] (Order.succ^[r] (a i))) := fun e he ↦ by
        rw [← Function.iterate_add_apply Order.succ]; exact hnotMax (e + r) (by omega)
      have hb_sub : ∀ e < d, ¬ IsMax (Order.succ^[e] (Order.succ^[r] (b i))) := fun e he ↦ by
        rw [← Function.iterate_add_apply Order.succ]; exact hb_notMax (e + r) (by omega)
      rw [hr, Function.iterate_add_apply Order.succ d r, Function.iterate_add_apply Order.succ d r,
        succ_iterate_lt_succ_iterate_iff_of_not_isMax ha_sub,
        succ_iterate_lt_succ_iterate_iff_of_not_isMax hb_sub,
        hr', Function.iterate_succ_apply' Order.succ, Function.iterate_succ_apply' Order.succ,
        Order.lt_succ_iff_of_not_isMax (hnotMax r' (by omega)),
        Order.lt_succ_iff_of_not_isMax (hb_notMax r' (by omega)), ← not_lt, ← not_lt]
      exact not_congr (h.2.1 i j r' (by omega))
  refine ⟨Order.succ^[c] (b i), h.snoc (by omega) (fun j ↦ ?_) hlt (fun d hd ↦ ?_)
    (fun d hd ↦ ?_)⟩
  · have h0 := hlt j 0 K'.zero_le; simp only [Function.iterate_zero_apply, ← not_lt] at h0 ⊢
    exact ⟨not_congr h0.2, not_congr h0.1⟩
  · rcases le_or_gt d c with hdc | hcd
    · rw [pred_iterate_succ_iterate_of_le hdc hnotMax,
        pred_iterate_succ_iterate_of_le hdc hb_notMax]
      by_cases heq : c - d = 0
      · rw [heq, Function.iterate_zero_apply, Function.iterate_zero_apply]
        exact h.2.2.1 i 0 (by omega)
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero heq)
        rw [hm, Function.iterate_succ_apply' Order.succ, Function.iterate_succ_apply' Order.succ]
        exact iff_of_false (not_isMin_of_lt (Order.lt_succ_of_not_isMax (hnotMax m (by omega))))
          (not_isMin_of_lt (Order.lt_succ_of_not_isMax (hb_notMax m (by omega))))
    · rw [pred_iterate_succ_iterate_of_lt hcd hnotMax,
      pred_iterate_succ_iterate_of_lt hcd hb_notMax]
      exact h.2.2.1 i (d - c) (by omega)
  · rw [← Function.iterate_add_apply Order.succ, ← Function.iterate_add_apply Order.succ]
    exact h.2.2.2 i (d + c) (by omega)

section InfiniteHelpers

variable [Infinite M] [Infinite N]

omit [Infinite M] [Infinite N] in
private lemma DistAgree.dual {K n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : DistAgree K a b) :
    DistAgree K (OrderDual.toDual ∘ a) (OrderDual.toDual ∘ b) := by
  refine ⟨fun i j ↦ h.1 j i, fun i j d hd ↦ ?_, fun i d hd ↦ ?_, fun i d hd ↦ ?_⟩
  · simp only [Function.comp_apply, succ_iterate_toDual, OrderDual.toDual_lt_toDual]
    rw [lt_pred_iterate_iff_succ_iterate_lt_of_infinite,
      lt_pred_iterate_iff_succ_iterate_lt_of_infinite]; exact h.2.1 j i d hd
  · simpa only [Function.comp_apply, pred_iterate_toDual, isMin_toDual_iff] using h.2.2.2 i d hd
  · simpa only [Function.comp_apply, succ_iterate_toDual, isMax_toDual_iff] using h.2.2.1 i d hd

private lemma DistAgree.ofDual {K n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : DistAgree K (OrderDual.toDual ∘ a) (OrderDual.toDual ∘ b)) : DistAgree K a b :=
  have _ := infinite_orderDual M; have _ := infinite_orderDual N; h.dual

private lemma exists_far_boundary_match (hMin : (∃ m : M, IsMin m) ↔ (∃ m : N, IsMin m))
    (hMax : (∃ t : M, IsMax t) ↔ (∃ t : N, IsMax t)) (K' : ℕ) (x : M) :
    ∃ y : N, (∀ d ≤ K', IsMin (Order.pred^[d] x) ↔ IsMin (Order.pred^[d] y)) ∧
      (∀ d ≤ K', IsMax (Order.succ^[d] x) ↔ IsMax (Order.succ^[d] y)) := by
  classical
  by_cases hxMin : ∃ d ≤ K', IsMin (Order.pred^[d] x)
  · let c := Nat.find hxMin; have hc_min := (Nat.find_spec hxMin).2
    have hnotMin : ∀ e < c, ¬ IsMin (Order.pred^[e] x) := fun e he hm ↦
      (Nat.find_min hxMin he) ⟨he.le.trans (Nat.find_spec hxMin).1, hm⟩
    have hx_eq := (succ_iterate_pred_iterate_eq hnotMin).symm
    obtain ⟨n₀, hn₀⟩ := hMin.mp ⟨_, hc_min⟩
    refine ⟨Order.succ^[c] n₀, fun d _ ↦ ?_, fun d _ ↦ ?_⟩
    · rw [hx_eq, isMin_pred_iterate_succ_iterate_iff hc_min,
        isMin_pred_iterate_succ_iterate_iff hn₀]
    · rw [hx_eq, ← Function.iterate_add_apply Order.succ, ← Function.iterate_add_apply Order.succ]
      exact iff_of_false (not_isMax_succ_iterate_of_infinite_of_isMin hc_min _)
        (not_isMax_succ_iterate_of_infinite_of_isMin hn₀ _)
  · by_cases hxMax : ∃ d ≤ K', IsMax (Order.succ^[d] x)
    · let c := Nat.find hxMax; have hc_max := (Nat.find_spec hxMax).2
      have hnotMax : ∀ e < c, ¬ IsMax (Order.succ^[e] x) := fun e he hm ↦
        (Nat.find_min hxMax he) ⟨he.le.trans (Nat.find_spec hxMax).1, hm⟩
      have hx_eq := (pred_iterate_succ_iterate_eq hnotMax).symm
      obtain ⟨t₀, ht₀⟩ := hMax.mp ⟨_, hc_max⟩
      refine ⟨Order.pred^[c] t₀, fun d _ ↦ ?_, fun d _ ↦ ?_⟩
      · rw [hx_eq, ← Function.iterate_add_apply Order.pred, ← Function.iterate_add_apply Order.pred]
        exact iff_of_false (not_isMin_pred_iterate_of_infinite_of_isMax hc_max _)
          (not_isMin_pred_iterate_of_infinite_of_isMax ht₀ _)
      · rw [hx_eq, isMax_succ_iterate_pred_iterate_iff hc_max,
          isMax_succ_iterate_pred_iterate_iff ht₀]
    · push Not at hxMin hxMax
      rcases Classical.em (∃ n₀ : N, IsMin n₀) with ⟨n₀, hn₀⟩ | hNMin
      · refine ⟨Order.succ^[K' + 1] n₀, fun d hd ↦ ?_, fun d hd ↦ ?_⟩
        · rw [isMin_pred_iterate_succ_iterate_iff hn₀]; exact iff_of_false (hxMin d hd) (by omega)
        · rw [← Function.iterate_add_apply Order.succ]
          exact iff_of_false (hxMax d hd) (not_isMax_succ_iterate_of_infinite_of_isMin hn₀ _)
      · rcases Classical.em (∃ t₀ : N, IsMax t₀) with ⟨t₀, ht₀⟩ | hNMax
        · refine ⟨Order.pred^[K' + 1] t₀, fun d hd ↦ ?_, fun d hd ↦ ?_⟩
          · rw [← Function.iterate_add_apply Order.pred]
            exact iff_of_false (hxMin d hd) (not_isMin_pred_iterate_of_infinite_of_isMax ht₀ _)
          · rw [isMax_succ_iterate_pred_iterate_iff ht₀]; exact iff_of_false (hxMax d hd) (by omega)
        · exact ⟨Classical.arbitrary N, fun d hd ↦ iff_of_false (hxMin d hd) fun h ↦ hNMin ⟨_, h⟩,
            fun d hd ↦ iff_of_false (hxMax d hd) fun h ↦ hNMax ⟨_, h⟩⟩

private lemma not_isMin_pred_of_lt {P : Type*} [LinearOrder P] [SuccOrder P] [PredOrder P]
    {a x : P} {d : ℕ} (h : Order.succ^[d] a < x) : ¬ IsMin (Order.pred^[d] x) :=
  not_isMin_of_lt ((lt_pred_iterate_iff_succ_iterate_lt_of_infinite a x d).mpr h)

omit [Infinite M] [Infinite N] in
private lemma DistAgree.exists_snoc_far_between {K K' n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : DistAgree K a b) (hK : 2 * K' + 1 ≤ K) {x : M} (hL : ∃ i, a i < x)
    (hU : ∃ j, x < a j) (hne : ∀ j, a j ≠ x)
    (hfarL : ∀ j, a j < x → Order.succ^[K'] (a j) < x)
    (hfarU : ∀ j, x < a j → Order.succ^[K'] x < a j) :
    ∃ y : N, DistAgree K' (Fin.snoc a x) (Fin.snoc b y) := by
  classical
  obtain ⟨i₀, hi₀, hmax⟩ := (Finset.univ.filter fun i ↦ a i < x).exists_max_image a
    (by simpa [Finset.Nonempty] using hL)
  obtain ⟨j₀, hj₀, hmin⟩ := (Finset.univ.filter fun j ↦ x < a j).exists_min_image a
    (by simpa [Finset.Nonempty] using hU)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ hmax hj₀ hmin
  have hs : Order.succ^[K' + 1] (a i₀) ≤ x := by
    rw [Function.iterate_succ_apply' Order.succ]; exact Order.succ_le_of_lt (hfarL i₀ hi₀)
  have ha_gap : Order.succ^[2 * K' + 1] (a i₀) < a j₀ := by
    have hle := (Order.succ_mono.iterate K') hs
    rw [← Function.iterate_add_apply Order.succ, show K' + (K' + 1) = 2 * K' + 1 by omega] at hle
    exact hle.trans_lt (hfarU j₀ hj₀)
  have hb_gap : Order.succ^[2 * K' + 1] (b i₀) < b j₀ := (h.2.1 i₀ j₀ (2 * K' + 1) hK).mp ha_gap
  let y : N := Order.succ^[K' + 1] (b i₀)
  have hby_below : ∀ d ≤ K', Order.succ^[d] (b i₀) < y := fun d hd ↦ by
    have hn : ¬ IsMax (Order.succ^[d] (b i₀)) := not_isMax_of_lt
      ((Monotone.monotone_iterate_of_le_map Order.succ_mono (Order.le_succ (b i₀))
        (by omega : d ≤ 2 * K' + 1)).trans_lt hb_gap)
    have hlt : Order.succ^[d] (b i₀) < Order.succ^[d + 1] (b i₀) := by
      rw [Function.iterate_succ_apply' Order.succ]; exact Order.lt_succ_of_not_isMax hn
    exact hlt.trans_le
      (Monotone.monotone_iterate_of_le_map Order.succ_mono (Order.le_succ _) (by omega))
  have hby_above : ∀ d ≤ K', Order.succ^[d] y < b j₀ := fun d hd ↦ by
    dsimp only [y]; rw [← Function.iterate_add_apply Order.succ]
    exact (Monotone.monotone_iterate_of_le_map Order.succ_mono (Order.le_succ (b i₀))
      (by omega : d + (K' + 1) ≤ 2 * K' + 1)).trans_lt hb_gap
  have hay_below : ∀ d ≤ K', Order.succ^[d] (a i₀) < x := fun d hd ↦
    (Monotone.monotone_iterate_of_le_map Order.succ_mono (Order.le_succ _) hd).trans_lt
      (hfarL i₀ hi₀)
  have hay_above : ∀ d ≤ K', Order.succ^[d] x < a j₀ := fun d hd ↦
    (Monotone.monotone_iterate_of_le_map Order.succ_mono (Order.le_succ _) hd).trans_lt
      (hfarU j₀ hj₀)
  exact ⟨y, h.snoc_of_far (by omega) hne
    (fun j hj d hd ↦ ⟨((Order.succ_mono.iterate d) (hmax j hj)).trans_lt (hay_below d hd),
      ((Order.succ_mono.iterate d) ((h.1 j i₀).mp (hmax j hj))).trans_lt (hby_below d hd)⟩)
    (fun j hj d hd ↦ ⟨(hay_above d hd).trans_le (hmin j hj),
      (hby_above d hd).trans_le ((h.1 j₀ j).mp (hmin j hj))⟩)
    (fun d hd ↦ iff_of_false (not_isMin_pred_of_lt (hay_below d hd))
      (not_isMin_pred_of_lt (hby_below d hd)))
    (fun d hd ↦ iff_of_false (not_isMax_of_lt (hay_above d hd))
      (not_isMax_of_lt (hby_above d hd)))⟩

private lemma DistAgree.exists_snoc_far_above (hMax : (∃ t : M, IsMax t) ↔ (∃ t : N, IsMax t))
    {K K' n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : DistAgree K a b) (hK : 2 * K' + 1 ≤ K)
    {x : M} (hL : ∃ i, a i < x) (hU : ¬ ∃ j, x < a j) (hne : ∀ j, a j ≠ x)
    (hfarL : ∀ j, a j < x → Order.succ^[K'] (a j) < x) :
    ∃ y : N, DistAgree K' (Fin.snoc a x) (Fin.snoc b y) := by
  classical
  obtain ⟨i₀, hi₀, hmax⟩ := (Finset.univ.filter fun i ↦ a i < x).exists_max_image a
    (by simpa [Finset.Nonempty] using hL)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ hmax
  have hbelow_x : ∀ j, a j ≤ a i₀ := fun j ↦
    hmax j (lt_of_le_of_ne (not_lt.mp fun hlt ↦ hU ⟨j, hlt⟩) (hne j))
  have hay_below : ∀ d ≤ K', Order.succ^[d] (a i₀) < x := fun d hd ↦
    (Monotone.monotone_iterate_of_le_map Order.succ_mono (Order.le_succ _) hd).trans_lt
      (hfarL i₀ hi₀)
  have hs : Order.succ^[K' + 1] (a i₀) ≤ x := by
    rw [Function.iterate_succ_apply' Order.succ]; exact Order.succ_le_of_lt (hfarL i₀ hi₀)
  have hY : ∃ y : N, Order.succ^[K'] (b i₀) < y ∧
      ∀ d ≤ K', IsMax (Order.succ^[d] x) ↔ IsMax (Order.succ^[d] y) := by
    by_cases hxMax : ∃ d ≤ K', IsMax (Order.succ^[d] x)
    · let c := Nat.find hxMax
      have hc_le := (Nat.find_spec hxMax).1; have hc_max := (Nat.find_spec hxMax).2
      have hnotMax : ∀ e < c, ¬ IsMax (Order.succ^[e] x) := fun e he hm ↦
        (Nat.find_min hxMax he) ⟨he.le.trans hc_le, hm⟩
      have hx_eq := (pred_iterate_succ_iterate_eq hnotMax).symm
      obtain ⟨t₀, ht₀⟩ := hMax.mp ⟨_, hc_max⟩
      have ha_kc : ¬ IsMax (Order.succ^[K' + c] (a i₀)) := by
        rcases eq_or_lt_of_le (Nat.zero_le c) with h0 | hc_pos
        · rw [← h0, Nat.add_zero]; exact not_isMax_of_lt (hfarL i₀ hi₀)
        · obtain ⟨c', hc'⟩ := Nat.exists_eq_add_of_le' hc_pos
          have h2 := (Order.succ_mono.iterate c') hs
          rw [← Function.iterate_add_apply Order.succ, show c' + (K' + 1) = K' + c by omega] at h2
          exact fun hm ↦ hnotMax c' (by omega) (hm.mono h2)
      have hb_kc : ¬ IsMax (Order.succ^[K' + c] (b i₀)) :=
        (h.2.2.2 i₀ (K' + c) (by omega)).not.mp ha_kc
      refine ⟨Order.pred^[c] t₀, ?_, fun _ _ ↦ by
        rw [hx_eq, isMax_succ_iterate_pred_iterate_iff hc_max,
          isMax_succ_iterate_pred_iterate_iff ht₀]⟩
      rw [lt_pred_iterate_iff_succ_iterate_lt_of_infinite,
        ← Function.iterate_add_apply Order.succ, Nat.add_comm c K']
      exact lt_of_le_of_ne (not_lt.mp fun hlt ↦ hlt.not_ge (ht₀ hlt.le))
        fun heq ↦ hb_kc (by rw [heq]; exact ht₀)
    · push Not at hxMax
      have ha_notMax : ¬ IsMax (Order.succ^[2 * K' + 1] (a i₀)) := by
        have hle := (Order.succ_mono.iterate K') hs
        rw [← Function.iterate_add_apply Order.succ, show K' + (K' + 1) =
          2 * K' + 1 by omega] at hle
        exact fun hm ↦ hxMax K' le_rfl (hm.mono hle)
      have hb_notMax_le : ∀ e ≤ 2 * K' + 1, ¬ IsMax (Order.succ^[e] (b i₀)) := fun e he hm ↦
        (h.2.2.2 i₀ (2 * K' + 1) hK).not.mp ha_notMax (hm.mono
          (Monotone.monotone_iterate_of_le_map Order.succ_mono (Order.le_succ (b i₀)) he))
      refine ⟨Order.succ^[K' + 1] (b i₀), ?_, fun d hd ↦ iff_of_false (hxMax d hd) fun hm ↦ by
        rw [← Function.iterate_add_apply Order.succ] at hm
        exact hb_notMax_le (d + (K' + 1)) (by omega) hm⟩
      rw [Function.iterate_succ_apply' Order.succ]
      exact Order.lt_succ_of_not_isMax (hb_notMax_le K' (by omega))
  obtain ⟨y, hby_far, hmax_match⟩ := hY
  have hby_below : ∀ d ≤ K', Order.succ^[d] (b i₀) < y := fun d hd ↦
    (Monotone.monotone_iterate_of_le_map Order.succ_mono (Order.le_succ (b i₀)) hd).trans_lt hby_far
  exact ⟨y, h.snoc_of_far (by omega) hne
    (fun j _ d hd ↦ ⟨((Order.succ_mono.iterate d) (hbelow_x j)).trans_lt (hay_below d hd),
      ((Order.succ_mono.iterate d) ((h.1 j i₀).mp (hbelow_x j))).trans_lt (hby_below d hd)⟩)
    (fun j hj ↦ (hU ⟨j, hj⟩).elim)
    (fun d hd ↦ iff_of_false (not_isMin_pred_of_lt (hay_below d hd))
      (not_isMin_pred_of_lt (hby_below d hd))) hmax_match⟩

private lemma DistAgree.exists_snoc (hMin : (∃ m : M, IsMin m) ↔ (∃ m : N, IsMin m))
    (hMax : (∃ t : M, IsMax t) ↔ (∃ t : N, IsMax t)) {K K' n : ℕ} {a : Fin n → M}
    {b : Fin n → N} (h : DistAgree K a b) (hK : 2 * K' + 1 ≤ K) (x : M) :
    ∃ y : N, DistAgree K' (Fin.snoc a x) (Fin.snoc b y) := by
  classical
  by_cases hA : ∃ i, a i ≤ x ∧ x ≤ Order.succ^[K'] (a i)
  · obtain ⟨i, hi_le, hi_bound⟩ := hA
    obtain ⟨c, hc_le, hnotMax, hx_eq⟩ := exists_minimal_succ_iterate_le hi_le hi_bound
    exact h.exists_snoc_near_above (by omega) hc_le hnotMax hx_eq
  · by_cases hB : ∃ i, x ≤ a i ∧ a i ≤ Order.succ^[K'] x
    · obtain ⟨i, hi_le, hi_bound⟩ := hB
      have _ := infinite_orderDual M; have _ := infinite_orderDual N
      have hi'_bound : OrderDual.toDual x ≤ Order.succ^[K'] (OrderDual.toDual (a i)) := by
        rw [succ_iterate_toDual, OrderDual.toDual_le_toDual]
        exact (le_succ_iterate_iff_pred_iterate_le (a i) x K').mpr hi_bound
      obtain ⟨c, hc_le, hnotMax, hx_eq⟩ := exists_minimal_succ_iterate_le (M := Mᵒᵈ)
        (OrderDual.toDual_le_toDual.mpr hi_le) hi'_bound
      obtain ⟨y', hy'⟩ := h.dual.exists_snoc_near_above (by omega) hc_le hnotMax hx_eq
      refine ⟨OrderDual.ofDual y', DistAgree.ofDual ?_⟩
      simpa only [Fin.comp_snoc, OrderDual.toDual_ofDual] using hy'
    · push Not at hA hB
      have hne : ∀ j, a j ≠ x := fun j hxj ↦ by
        have := hA j; rw [hxj] at this; exact (this le_rfl).not_ge (Order.le_succ_iterate K' x)
      have hfarL : ∀ j, a j < x → Order.succ^[K'] (a j) < x := fun j hj ↦ hA j hj.le
      have hfarU : ∀ j, x < a j → Order.succ^[K'] x < a j := fun j hj ↦ hB j hj.le
      by_cases hL : ∃ i, a i < x
      · by_cases hU : ∃ j, x < a j
        · exact h.exists_snoc_far_between hK hL hU hne hfarL hfarU
        · exact h.exists_snoc_far_above hMax hK hL hU hne hfarL
      · by_cases hU : ∃ j, x < a j
        · have _ := infinite_orderDual M; have _ := infinite_orderDual N
          have hMax' : (∃ t : Mᵒᵈ, IsMax t) ↔ (∃ t : Nᵒᵈ, IsMax t) := by
            simpa only [OrderDual.exists, isMax_toDual_iff] using hMin
          obtain ⟨y', hy'⟩ := h.dual.exists_snoc_far_above hMax' hK
            (let ⟨j, hj⟩ := hU; ⟨j, OrderDual.toDual_lt_toDual.mpr hj⟩)
            (fun ⟨j, hj⟩ ↦ hL ⟨j, OrderDual.toDual_lt_toDual.mp hj⟩)
            (fun j heq ↦ hne j (OrderDual.toDual.injective heq))
            (fun j hj ↦ by
              rw [Function.comp_apply, succ_iterate_toDual, OrderDual.toDual_lt_toDual,
                lt_pred_iterate_iff_succ_iterate_lt_of_infinite]
              exact hfarU j (OrderDual.toDual_lt_toDual.mp hj))
          refine ⟨OrderDual.ofDual y', DistAgree.ofDual ?_⟩
          simpa only [Fin.comp_snoc, OrderDual.toDual_ofDual] using hy'
        · obtain ⟨y, hyMin, hyMax⟩ := exists_far_boundary_match hMin hMax K' x
          have hempty : IsEmpty (Fin n) := ⟨fun j ↦ (lt_trichotomy (a j) x).elim
            (fun h1 ↦ hL ⟨j, h1⟩) fun h2 ↦ h2.elim (hne j) fun h3 ↦ hU ⟨j, h3⟩⟩
          exact ⟨y, h.snoc (by omega) (fun j ↦ hempty.elim j) (fun j ↦ hempty.elim j) hyMin hyMax⟩

private lemma DistAgree.bfEquiv [Language.order.Structure M] [Language.order.OrderedStructure M]
    [Language.order.Structure N] [Language.order.OrderedStructure N]
    (hMin : (∃ m : M, IsMin m) ↔ (∃ m : N, IsMin m))
    (hMax : (∃ t : M, IsMax t) ↔ (∃ t : N, IsMax t))
    (k : ℕ) {n : ℕ} {a : Fin n → M} {b : Fin n → N} (h : DistAgree (distBound k) a b) :
    TauCeti.BFEquiv (L := Language.order) (k : Ordinal.{0}) n a b := by
  induction k generalizing n with
  | zero =>
    rw [Nat.cast_zero, TauCeti.BFEquiv.zero, TauCeti.sameAtomicType_order_iff]
    exact ⟨fun i j ↦ by rw [le_antisymm_iff, le_antisymm_iff, h.1 i j, h.1 j i], h.1⟩
  | succ k ih =>
    have hK : 2 * distBound k + 1 ≤ distBound (k + 1) := by rw [distBound]
    rw [Nat.cast_succ, TauCeti.BFEquiv.add_one]
    refine ⟨ih (h.mono (by rw [distBound]; omega)), fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y, hy⟩ := h.exists_snoc hMin hMax hK x; exact ⟨y, ih hy⟩
    · obtain ⟨x, hx⟩ := h.symm.exists_snoc hMin.symm hMax.symm hK y; exact ⟨x, ih hx.symm⟩

private lemma bfEquiv_omega0_of_infinite_discreteLinearOrder
    [Language.order.Structure M] [Language.order.OrderedStructure M]
    [Language.order.Structure N] [Language.order.OrderedStructure N]
    (hMin : (∃ m : M, IsMin m) ↔ (∃ m : N, IsMin m))
    (hMax : (∃ t : M, IsMax t) ↔ (∃ t : N, IsMax t)) :
    TauCeti.BFEquiv (L := Language.order) (Ordinal.omega0 : Ordinal.{0}) 0
      (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
  refine (TauCeti.BFEquiv.limit Ordinal.isSuccLimit_omega0 _ _).mpr fun β hβ ↦ ?_
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hβ; have _ : distBound k = 2 ^ k - 1 := distBound_eq k
  exact DistAgree.bfEquiv hMin hMax k ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
    fun i ↦ i.elim0⟩

end InfiniteHelpers

end DistAgreeSection

private lemma noBotOrder_iff_not_exists_isMin (M : Type*) [LinearOrder M] :
    NoBotOrder M ↔ ¬ ∃ m : M, IsMin m :=
  ⟨fun h ⟨m, hm⟩ ↦ let ⟨_, hb⟩ := h.exists_not_ge m; hb (hm (le_of_not_ge hb)),
    fun h ↦ ⟨fun a ↦ by by_contra! ha; exact h ⟨a, fun y _ ↦ ha y⟩⟩⟩

private lemma noTopOrder_iff_not_exists_isMax (M : Type*) [LinearOrder M] :
    NoTopOrder M ↔ ¬ ∃ t : M, IsMax t :=
  ⟨fun h ⟨t, ht⟩ ↦ let ⟨_, hb⟩ := h.exists_not_le t; hb (ht (le_of_not_ge hb)),
    fun h ↦ ⟨fun a ↦ by by_contra! ha; exact h ⟨a, fun y _ ↦ ha y⟩⟩⟩

/-- **Complete Ehrenfeucht–Fraïssé characterization of elementary equivalence for discrete linear
orders**: `M ≅[Language.order] N` iff `M` and `N` agree on emptiness, existence of a minimum,
existence of a maximum, and `ENat.card`. -/
theorem discreteLinearOrder_elementaryEquiv_iff {M : Type u} {N : Type v}
    [LinearOrder M] [SuccOrder M] [PredOrder M] [LinearOrder N] [SuccOrder N] [PredOrder N]
    [Language.order.Structure M] [Language.order.OrderedStructure M]
    [Language.order.Structure N] [Language.order.OrderedStructure N] :
    (M ≅[Language.order] N) ↔ (IsEmpty M ↔ IsEmpty N) ∧
      ((∃ m : M, IsMin m) ↔ (∃ m : N, IsMin m)) ∧
      ((∃ t : M, IsMax t) ↔ (∃ t : N, IsMax t)) ∧ ENat.card M = ENat.card N := by
  constructor
  · intro h
    refine ⟨not_nonempty_iff.symm.trans ((not_congr h.nonempty_iff).trans not_nonempty_iff),
      ?_, ?_, ?_⟩
    · have hnb := (realize_noBotOrder_iff (L := Language.order)).symm.trans
        ((h.realize_sentence Language.order.noBotOrderSentence).trans
          (realize_noBotOrder_iff (L := Language.order)))
      rwa [noBotOrder_iff_not_exists_isMin, noBotOrder_iff_not_exists_isMin, not_iff_not] at hnb
    · have hnt := (realize_noTopOrder_iff (L := Language.order)).symm.trans
        ((h.realize_sentence Language.order.noTopOrderSentence).trans
          (realize_noTopOrder_iff (L := Language.order)))
      rwa [noTopOrder_iff_not_exists_isMax, noTopOrder_iff_not_exists_isMax, not_iff_not] at hnt
    · by_cases hinf : Infinite M
      · have _ := h.infinite_iff.mp hinf
        rw [ENat.card_eq_top_of_infinite, ENat.card_eq_top_of_infinite]
      · have _ : Finite M := not_infinite_iff_finite.mp hinf
        have _ : Finite N := not_infinite_iff_finite.mp (h.infinite_iff.not.mp hinf)
        have _ := Fintype.ofFinite M; have _ := Fintype.ofFinite N
        have h1 : N ⊨ Sentence.cardGe Language.order (Fintype.card M) := (h.realize_sentence _).mp
          ((Sentence.realize_cardGe Language.order _).mpr (by rw [Cardinal.mk_fintype]))
        have h2 : M ⊨ Sentence.cardGe Language.order (Fintype.card N) := (h.realize_sentence _).mpr
          ((Sentence.realize_cardGe Language.order _).mpr (by rw [Cardinal.mk_fintype]))
        rw [Sentence.realize_cardGe, Cardinal.mk_fintype, Nat.cast_le] at h1 h2
        simp only [ENat.card_eq_coe_fintype_card, Nat.cast_inj]; exact le_antisymm h1 h2
  · rintro ⟨hEmpty, hMin, hMax, hCard⟩
    by_cases hE : IsEmpty M
    · have _ := hEmpty.mp hE
      exact StrongHomClass.elementarilyEquivalent
        ({ toEquiv := Equiv.equivOfIsEmpty M N, map_rel_iff' := fun {a} ↦ hE.elim a } : M ≃o N)
    · have _ := not_isEmpty_iff.mp hE; have _ := not_isEmpty_iff.mp (hEmpty.not.mp hE)
      by_cases hinf : Infinite M
      · have _ : Infinite N := Classical.byContradiction fun hfin ↦
          (ENat.card_lt_top.mpr (not_infinite_iff_finite.mp hfin)).ne
            (hCard.symm.trans ENat.card_eq_top_of_infinite)
        exact FirstOrder.Language.elementarilyEquivalent_iff_bfEquiv_omega0.mpr
          (bfEquiv_omega0_of_infinite_discreteLinearOrder hMin hMax)
      · have _ : Finite M := not_infinite_iff_finite.mp hinf
        have _ : Finite N := Classical.byContradiction fun hfinN ↦
          (ENat.card_lt_top.mpr inferInstance).ne
            (hCard.trans (@ENat.card_eq_top_of_infinite N (not_finite_iff_infinite.mp hfinN)))
        have hnat : Nat.card M = Nat.card N := by
          have _ := Fintype.ofFinite M; have _ := Fintype.ofFinite N
          simp only [ENat.card_eq_coe_fintype_card, Nat.cast_inj] at hCard
          simpa only [Nat.card_eq_fintype_card] using hCard
        exact StrongHomClass.elementarilyEquivalent
          (Classical.choice (OrderIso.nonempty_iff_natCard_eq.mpr hnat))

/-- **Elementary equivalence of discrete linear orders from galaxy invariants**: if two discrete
linear orders agree on emptiness, endpoint existence, and `ENat.card`, then
`M ≅[Language.order] N`. -/
theorem discreteLinearOrder_elementaryEquiv_of_galaxies {M : Type u} {N : Type v}
    [LinearOrder M] [SuccOrder M] [PredOrder M] [LinearOrder N] [SuccOrder N] [PredOrder N]
    [Language.order.Structure M] [Language.order.OrderedStructure M]
    [Language.order.Structure N] [Language.order.OrderedStructure N]
    (hEmpty : IsEmpty M ↔ IsEmpty N) (hMin : (∃ m : M, IsMin m) ↔ (∃ m : N, IsMin m))
    (hMax : (∃ t : M, IsMax t) ↔ (∃ t : N, IsMax t)) (hCard : ENat.card M = ENat.card N) :
    M ≅[Language.order] N := discreteLinearOrder_elementaryEquiv_iff.mpr ⟨hEmpty, hMin, hMax, hCard⟩

/-- Bundled `SuccOrder` on `α ×ₗ β` when `β` is a `SuccOrder` with `NoMaxOrder`. -/
@[instance_reducible] def prodLexSuccOrder (α β : Type*) [Preorder α] [Preorder β]
    [SuccOrder β] [NoMaxOrder β] : SuccOrder (α ×ₗ β) where
  succ x := toLex ((ofLex x).1, Order.succ (ofLex x).2)
  le_succ _ := Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, Order.le_succ _⟩)
  max_of_succ_le hx := (Prod.Lex.le_iff.mp hx).elim (fun h ↦ (lt_irrefl _ h).elim)
    fun ⟨_, h⟩ ↦ (not_isMax _ (Order.max_of_succ_le h)).elim
  succ_le_of_lt h := (Prod.Lex.lt_iff.mp h).elim (fun h ↦ Prod.Lex.le_iff.mpr (Or.inl h))
    fun ⟨e, h⟩ ↦ Prod.Lex.le_iff.mpr (Or.inr ⟨e, Order.succ_le_of_lt h⟩)

/-- Bundled `PredOrder` on `α ×ₗ β` when `β` is a `PredOrder` with `NoMinOrder`. -/
@[instance_reducible] def prodLexPredOrder (α β : Type*) [Preorder α] [Preorder β]
    [PredOrder β] [NoMinOrder β] : PredOrder (α ×ₗ β) where
  pred x := toLex ((ofLex x).1, Order.pred (ofLex x).2)
  pred_le _ := Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, Order.pred_le _⟩)
  min_of_le_pred hx := (Prod.Lex.le_iff.mp hx).elim (fun h ↦ (lt_irrefl _ h).elim)
    fun ⟨_, h⟩ ↦ (not_isMin _ (Order.min_of_le_pred h)).elim
  le_pred_of_lt h := (Prod.Lex.lt_iff.mp h).elim (fun h ↦ Prod.Lex.le_iff.mpr (Or.inl h))
    fun ⟨e, h⟩ ↦ Prod.Lex.le_iff.mpr (Or.inr ⟨e, Order.le_pred_of_lt h⟩)

attribute [local instance] FirstOrder.Language.orderStructure

private lemma instOrderedStructureOrder (M : Type*) [LE M] :
    @Language.OrderedStructure Language.order M _ _ (Language.orderStructure M) := ⟨fun _ ↦ Iff.rfl⟩

attribute [local instance] instOrderedStructureOrder

private lemma infinite_of_succOrder_noMaxOrder (L : Type*) [LinearOrder L] [SuccOrder L]
    [Nonempty L] [NoMaxOrder L] : Infinite L :=
  Infinite.of_injective (fun n : ℕ ↦ Order.succ^[n] (Classical.arbitrary L)) fun m n hmn ↦
    (lt_trichotomy m n).elim
      (fun h ↦ (not_isMax _ (Order.isMax_iterate_succ_of_eq_of_lt hmn h)).elim)
      fun h ↦ h.elim id fun h ↦
        (not_isMax _ (Order.isMax_iterate_succ_of_eq_of_lt hmn.symm h)).elim

private lemma infinite_elementaryEquiv_of_endpoints {M : Type u} {N : Type v}
    [LinearOrder M] [SuccOrder M] [PredOrder M] [Infinite M] [LinearOrder N] [SuccOrder N]
    [PredOrder N] [Infinite N] [Language.order.Structure M] [Language.order.OrderedStructure M]
    [Language.order.Structure N] [Language.order.OrderedStructure N]
    (hMin : (∃ m : M, IsMin m) ↔ (∃ m : N, IsMin m))
    (hMax : (∃ t : M, IsMax t) ↔ (∃ t : N, IsMax t)) : M ≅[Language.order] N :=
  discreteLinearOrder_elementaryEquiv_of_galaxies
    (iff_of_false (not_isEmpty_iff.mpr inferInstance) (not_isEmpty_iff.mpr inferInstance))
    hMin hMax (by rw [ENat.card_eq_top_of_infinite, ENat.card_eq_top_of_infinite])

/-- Any nonempty discrete linear order without endpoints is elementarily equivalent to `ℤ`. -/
theorem unbounded_discreteLinearOrder_elementaryEquiv_int (L : Type u)
    [LinearOrder L] [SuccOrder L] [PredOrder L] [Nonempty L] [NoMinOrder L] [NoMaxOrder L]
    [Language.order.Structure L] [Language.order.OrderedStructure L] : L ≅[Language.order] ℤ :=
  have _ := infinite_of_succOrder_noMaxOrder L
  infinite_elementaryEquiv_of_endpoints
    (iff_of_false (fun ⟨m, hm⟩ ↦ not_isMin m hm) (fun ⟨m, hm⟩ ↦ not_isMin m hm))
    (iff_of_false (fun ⟨t, ht⟩ ↦ not_isMax t ht) (fun ⟨t, ht⟩ ↦ not_isMax t ht))

/-- For any nonempty linear order `I`, `I ×ₗ ℤ` is elementarily equivalent to `ℤ`. -/
theorem prodLex_int_elementaryEquiv_int (I : Type u) [LinearOrder I] [Nonempty I] :
    (I ×ₗ ℤ) ≅[Language.order] ℤ :=
  let _ := prodLexSuccOrder I ℤ; let _ := prodLexPredOrder I ℤ
  have _ : Nonempty (I ×ₗ ℤ) := ⟨toLex (Classical.arbitrary I, 0)⟩
  unbounded_discreteLinearOrder_elementaryEquiv_int (I ×ₗ ℤ)

/-- Any discrete linear order with a bottom and no maximum is elementarily equivalent to `ℕ`. -/
theorem bot_unbounded_discreteLinearOrder_elementaryEquiv_nat (L : Type u)
    [LinearOrder L] [SuccOrder L] [PredOrder L] [OrderBot L] [NoMaxOrder L]
    [Language.order.Structure L] [Language.order.OrderedStructure L] : L ≅[Language.order] ℕ :=
  have _ := infinite_of_succOrder_noMaxOrder L
  infinite_elementaryEquiv_of_endpoints (iff_of_true ⟨⊥, isMin_bot⟩ ⟨(⊥ : ℕ), isMin_bot⟩)
    (iff_of_false (fun ⟨t, ht⟩ ↦ not_isMax t ht) (fun ⟨t, ht⟩ ↦ not_isMax t ht))

/-- For any linear order `I`, `ℕ ⊕ₗ (I ×ₗ ℤ)` is elementarily equivalent to `ℕ`. -/
theorem nat_sumLex_prodLex_int_elementaryEquiv_nat (I : Type u) [LinearOrder I] :
    (ℕ ⊕ₗ (I ×ₗ ℤ)) ≅[Language.order] ℕ :=
  let _ := prodLexSuccOrder I ℤ; let _ := prodLexPredOrder I ℤ
  bot_unbounded_discreteLinearOrder_elementaryEquiv_nat (ℕ ⊕ₗ (I ×ₗ ℤ))

/-- Any infinite bounded discrete linear order is elementarily equivalent to `ℕ ⊕ₗ ℕᵒᵈ`. -/
theorem bounded_infinite_discreteLinearOrder_elementaryEquiv (L : Type u)
    [LinearOrder L] [SuccOrder L] [PredOrder L] [OrderBot L] [OrderTop L] [Infinite L]
    [Language.order.Structure L] [Language.order.OrderedStructure L] :
    L ≅[Language.order] (ℕ ⊕ₗ ℕᵒᵈ) :=
  have _ : Infinite (ℕ ⊕ₗ ℕᵒᵈ) := Infinite.of_injective
    (fun n : ℕ ↦ toLex (Sum.inl n : ℕ ⊕ ℕᵒᵈ)) fun _ _ h ↦ Sum.inl.inj (toLex.injective h)
  infinite_elementaryEquiv_of_endpoints
    (iff_of_true ⟨⊥, isMin_bot⟩ ⟨⊥, isMin_bot⟩) (iff_of_true ⟨⊤, isMax_top⟩ ⟨⊤, isMax_top⟩)

end EhrenfeuchtFraisse

/-! ### 6. Concrete Positive and Negative Witnesses -/

section Witnesses

attribute [local instance] FirstOrder.Language.orderStructure instOrderedStructureOrder

/-- Positive nonstandard `ℤ`-model witness: `ℚ ×ₗ ℤ` is elementarily equivalent to `ℤ`,
yet not order-isomorphic to `ℤ`. -/
private theorem ratProdLexInt_witness :
    ((ℚ ×ₗ ℤ) ≅[Language.order] ℤ) ∧ IsEmpty ((ℚ ×ₗ ℤ) ≃o ℤ) := by
  refine ⟨prodLex_int_elementaryEquiv_int ℚ, ⟨fun e ↦ ?_⟩⟩
  let a : ℤ := e (toLex ((0 : ℚ), (0 : ℤ))); let b : ℤ := e (toLex ((1 : ℚ), (0 : ℤ)))
  let m : ℕ := (b - a).toNat + 1
  have hle (k : ℕ) : a ≤ e (toLex ((0 : ℚ), (k : ℤ))) :=
    e.monotone (Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, Int.natCast_nonneg k⟩))
  have hf : ∀ k : Fin (m + 1), (e (toLex ((0 : ℚ), (k.1 : ℤ))) - a).toNat < m := fun k ↦ by
    have _ := hle k.1
    have _ : e (toLex ((0 : ℚ), (k.1 : ℤ))) ≤ b :=
      e.monotone (Prod.Lex.le_iff.mpr (Or.inl zero_lt_one))
    omega
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (m + 1) ↦
    (⟨(e (toLex ((0 : ℚ), (k.1 : ℤ))) - a).toNat, hf k⟩ : Fin m)) (by simp)
  have _ := hle k₁.1; have _ := hle k₂.1
  have hv := congrArg Fin.val heq; dsimp only at hv
  have heqZ : e (toLex ((0 : ℚ), (k₁.1 : ℤ))) = e (toLex ((0 : ℚ), (k₂.1 : ℤ))) := by omega
  exact hne (Fin.ext (Int.ofNat.inj (congrArg (fun p : ℚ ×ₗ ℤ ↦ (ofLex p).2) (e.injective heqZ))))

/-- Positive nonstandard `ℕ`-model witness: `ℕ ⊕ₗ (ℚ ×ₗ ℤ)` is a discrete `[OrderBot] [NoMaxOrder]`
linear order satisfying `ℕ ⊕ₗ (ℚ ×ₗ ℤ) ≅[Language.order] ℕ`, yet not order-isomorphic to `ℕ`. -/
private theorem natSumLexRatProdLexInt_witness :
    Nonempty (SuccOrder (ℕ ⊕ₗ (ℚ ×ₗ ℤ))) ∧ Nonempty (PredOrder (ℕ ⊕ₗ (ℚ ×ₗ ℤ))) ∧
    ((ℕ ⊕ₗ (ℚ ×ₗ ℤ)) ≅[Language.order] ℕ) ∧ IsEmpty ((ℕ ⊕ₗ (ℚ ×ₗ ℤ)) ≃o ℕ) := by
  let _ := prodLexSuccOrder ℚ ℤ; let _ := prodLexPredOrder ℚ ℤ
  refine ⟨⟨inferInstance⟩, ⟨inferInstance⟩, nat_sumLex_prodLex_int_elementaryEquiv_nat ℚ,
    ⟨fun e ↦ ?_⟩⟩
  let b : ℕ := e (toLex (Sum.inr (toLex ((0 : ℚ), (0 : ℤ)))))
  have hf : ∀ k : Fin (b + 2), e (toLex (Sum.inl k.1 : ℕ ⊕ (ℚ ×ₗ ℤ))) < b + 1 := fun k ↦
    Nat.lt_succ_of_le (e.monotone (Sum.Lex.inl_le_inr k.1 _))
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (b + 2) ↦
    (⟨e (toLex (Sum.inl k.1 : ℕ ⊕ (ℚ ×ₗ ℤ))), hf k⟩ : Fin (b + 1))) (by simp)
  exact hne (Fin.ext (Sum.inl.inj (toLex.injective (e.injective (congrArg Fin.val heq)))))

/-- Negative witness: `ℤ` and `ℕ` are not elementarily equivalent in `Language.order`. -/
theorem not_int_elementaryEquiv_nat : ¬ (ℤ ≅[Language.order] ℕ) := fun h ↦
  let ⟨m, hm⟩ := (discreteLinearOrder_elementaryEquiv_iff.mp h).2.1.mpr ⟨(⊥ : ℕ), isMin_bot⟩
  not_isMin m hm

/-- Negative witness: `Fin 3` and `Fin 4` are not elementarily equivalent in `Language.order`. -/
theorem not_finThree_elementaryEquiv_finFour : ¬ (Fin 3 ≅[Language.order] Fin 4) := fun h ↦ by
  have hcard := (discreteLinearOrder_elementaryEquiv_iff.mp h).2.2.2
  simp [ENat.card_eq_coe_fintype_card] at hcard

end Witnesses

end PaperLib.Order.HiraguchiHausdorffGalaxy
