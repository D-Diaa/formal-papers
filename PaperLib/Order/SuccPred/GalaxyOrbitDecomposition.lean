/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.LinearOrder.Condensation.Basic
public import Mathlib.Order.SuccPred.Archimedean
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Order.SuccPred.Int
public import TauCeti.Order.SuccPred.Sum

import PaperLib.Order.Hom.LexicographicFiber
import PaperLib.Order.Hom.SigmaLex
import PaperLib.Order.LinearOrder.LocallyFiniteBlock.Classification
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Cover
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Order.Iterate
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Sigma
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.SuccPred.LinearLocallyFinite
import Mathlib.Order.SuccPred.Nat
import Mathlib.Order.Sum.Order
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import TauCeti.Order.SuccPred.Iterate

/-!
# Discrete Galaxy Orbit Decomposition and Lexicographic Preservation

Develops the discrete reachability galaxy decomposition of linear `SuccOrder`/`PredOrder` types,
classifies each galaxy as a convex integer interval and as `ℤ`, `ℕ`, `ℕᵒᵈ`, or `Fin n` (`0 < n`),
reconstructs the ambient order lexicographically over its galaxy quotient, and proves lifting and
quotient-collapsing of discrete successor-predecessor structures under lexicographic products.

## Main definitions and results

* `PaperLib.Order.GalaxyHigmanBourbakiWitt.sameGalaxy`,
  `succPred_sameGalaxy_equivRelation_convex`: discrete reachability equivalence relation with
  convex classes.
* `PaperLib.Order.GalaxyHigmanBourbakiWitt.sameGalaxyCondensation`, `GalaxyQuotient`,
  `GalaxyQuotient.Fiber`: galaxy condensation and its nonempty archimedean discrete fibers.
* `PaperLib.Order.GalaxyHigmanBourbakiWitt.GalaxyType`, `linearSuccPred_galaxyIso_intInterval`:
  exact four-way classification into `Set.univ`, `Set.Ici 0`, `Set.Iic 0`, and `Set.Icc 0 k` (or
  `ℤ`, `ℕ`, `ℕᵒᵈ`, `Fin n`).
* `PaperLib.Order.GalaxyHigmanBourbakiWitt.galaxySigmaLexOrderIso`,
  `lexProdIntOrderIso_of_noEndpoints`, `natSumLexProdIntOrderIso_of_orderBot_noMax`:
  lexicographic reconstruction over `GalaxyQuotient L`.
* `PaperLib.Order.GalaxyHigmanBourbakiWitt.prodLexSuccOrder`, `prodLexPredOrder`,
  `sigmaLexSuccOrder`, `sigmaLexPredOrder`, `sameGalaxy_prodLex_iff`,
  `galaxyQuotientProdLexOrderIso`: lifting and collapsing of discrete successor-predecessor
  structures on lexicographic products.
-/

public section

universe u v

namespace PaperLib.Order.GalaxyHigmanBourbakiWitt

section SameGalaxy

/-- Two elements `x` and `y` in a linear successor order belong to the same discrete galaxy if each
is bounded by finitely many successor steps from the other. -/
@[expose]
def sameGalaxy (L : Type u) [LinearOrder L] [SuccOrder L] (x y : L) : Prop :=
  ∃ k : ℕ, x ≤ Order.succ^[k] y ∧ y ≤ Order.succ^[k] x

theorem sameGalaxy_def (L : Type u) [LinearOrder L] [SuccOrder L] (x y : L) :
    sameGalaxy L x y = ∃ k : ℕ, x ≤ Order.succ^[k] y ∧ y ≤ Order.succ^[k] x := rfl

theorem sameGalaxy_iff (L : Type u) [LinearOrder L] [SuccOrder L] (x y : L) :
    sameGalaxy L x y ↔ ∃ k : ℕ, x ≤ Order.succ^[k] y ∧ y ≤ Order.succ^[k] x := Iff.rfl

@[refl]
theorem sameGalaxy_refl (L : Type u) [LinearOrder L] [SuccOrder L] (x : L) : sameGalaxy L x x :=
  ⟨0, le_rfl, le_rfl⟩

@[symm]
theorem sameGalaxy_symm {L : Type u} [LinearOrder L] [SuccOrder L] {x y : L}
    (h : sameGalaxy L x y) : sameGalaxy L y x := let ⟨k, h₁, h₂⟩ := h; ⟨k, h₂, h₁⟩

theorem sameGalaxy_comm {L : Type u} [LinearOrder L] [SuccOrder L] (x y : L) :
    sameGalaxy L x y ↔ sameGalaxy L y x := ⟨sameGalaxy_symm, sameGalaxy_symm⟩

private theorem succ_iterate_monotone {L : Type u} [LinearOrder L] [SuccOrder L] (k : ℕ) :
    Monotone (Order.succ^[k] : L → L) := Order.succ_mono.iterate k

@[trans]
theorem sameGalaxy_trans {L : Type u} [LinearOrder L] [SuccOrder L] {x y z : L}
    (hxy : sameGalaxy L x y) (hyz : sameGalaxy L y z) : sameGalaxy L x z := by
  obtain ⟨k₁, hxy₁, hyx₁⟩ := hxy; obtain ⟨k₂, hyz₂, hzy₂⟩ := hyz
  refine ⟨k₁ + k₂,
    hxy₁.trans (by rw [Function.iterate_add_apply]; exact succ_iterate_monotone k₁ hyz₂),
    hzy₂.trans ?_⟩
  rw [Nat.add_comm, Function.iterate_add_apply]; exact succ_iterate_monotone k₂ hyx₁

theorem equivalence_sameGalaxy (L : Type u) [LinearOrder L] [SuccOrder L] :
    Equivalence (sameGalaxy L) := ⟨sameGalaxy_refl L, sameGalaxy_symm, sameGalaxy_trans⟩

theorem sameGalaxy_succ (L : Type u) [LinearOrder L] [SuccOrder L] (x : L) :
    sameGalaxy L x (Order.succ x) := ⟨1, (Order.le_succ x).trans (Order.le_succ _), le_rfl⟩

theorem sameGalaxy_succ_iterate (L : Type u) [LinearOrder L] [SuccOrder L] (x : L) (k : ℕ) :
    sameGalaxy L x (Order.succ^[k] x) :=
  ⟨k, (Order.le_succ_iterate k x).trans (Order.le_succ_iterate k _), le_rfl⟩

private theorem exists_eq_succ_iterate_of_le_of_le_succ_iterate {L : Type u} [LinearOrder L]
    [SuccOrder L] {x y : L} {k : ℕ} (hxy : x ≤ y) (hyx : y ≤ Order.succ^[k] x) :
    ∃ m : ℕ, y = Order.succ^[m] x := by
  induction k with
  | zero => simp only [Function.iterate_zero, id_eq] at hyx; exact ⟨0, le_antisymm hyx hxy⟩
  | succ k ih =>
    rcases le_or_gt y (Order.succ^[k] x) with hk | hk
    · exact ih hk
    · have hle := Order.succ_le_of_lt hk
      rw [← Function.iterate_succ_apply' Order.succ k x] at hle; exact ⟨k + 1, le_antisymm hyx hle⟩

theorem sameGalaxy_of_le_iff_exists_succ_iterate {L : Type u} [LinearOrder L] [SuccOrder L]
    {x y : L} (hxy : x ≤ y) : sameGalaxy L x y ↔ ∃ k : ℕ, y = Order.succ^[k] x :=
  ⟨fun ⟨_, _, hyx⟩ ↦ exists_eq_succ_iterate_of_le_of_le_succ_iterate hxy hyx,
    fun ⟨k, hk⟩ ↦ hk ▸ sameGalaxy_succ_iterate L x k⟩

theorem sameGalaxy_iff_exists_eq_succ_iterate {L : Type u} [LinearOrder L] [SuccOrder L]
    {x y : L} : sameGalaxy L x y ↔ ∃ k : ℕ, y = Order.succ^[k] x ∨ x = Order.succ^[k] y := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ hk.elim (fun h ↦ h ▸ sameGalaxy_succ_iterate L x k)
    (fun h ↦ h ▸ sameGalaxy_symm (sameGalaxy_succ_iterate L y k))⟩
  rcases le_total x y with hxy | hyx
  · exact ((sameGalaxy_of_le_iff_exists_succ_iterate hxy).mp h).imp fun _ ↦ Or.inl
  · exact ((sameGalaxy_of_le_iff_exists_succ_iterate hyx).mp (sameGalaxy_symm h)).imp fun _ ↦ Or.inr

theorem succ_iterate_lt_of_lt_not_sameGalaxy {L : Type u} [LinearOrder L] [SuccOrder L]
    {x y : L} (hxy : x < y) (hnot : ¬ sameGalaxy L x y) (k : ℕ) : Order.succ^[k] x < y :=
  lt_of_le_of_ne (Order.succ_iterate_le_of_forall_ne hxy.le fun m _ hm ↦
    hnot (hm ▸ sameGalaxy_succ_iterate L x m)) fun heq ↦
      hnot (heq ▸ sameGalaxy_succ_iterate L x k)

section Pred

theorem pred_iterate_le_iff_le_succ_iterate {L : Type u} [LinearOrder L] [SuccOrder L]
    [PredOrder L] (k : ℕ) (a b : L) : Order.pred^[k] b ≤ a ↔ b ≤ Order.succ^[k] a := by
  induction k generalizing a b with | zero => simp | succ k ih =>
    rw [Function.iterate_succ_apply', Order.pred_le_iff_le_succ, ih, Function.iterate_succ_apply]

theorem sameGalaxy_pred (L : Type u) [LinearOrder L] [SuccOrder L] [PredOrder L] (x : L) :
    sameGalaxy L x (Order.pred x) :=
  ⟨1, by rw [Function.iterate_one]; exact Order.le_succ_pred x,
    by rw [Function.iterate_one]; exact (Order.pred_le x).trans (Order.le_succ x)⟩

theorem sameGalaxy_iff_exists_pred_iterate_le {L : Type u} [LinearOrder L] [SuccOrder L]
    [PredOrder L] {x y : L} :
    sameGalaxy L x y ↔ ∃ k : ℕ, Order.pred^[k] y ≤ x ∧ Order.pred^[k] x ≤ y := by
  simp_rw [sameGalaxy_iff, pred_iterate_le_iff_le_succ_iterate, and_comm]

private theorem exists_eq_pred_iterate_of_le_of_pred_iterate_le {L : Type u} [LinearOrder L]
    [PredOrder L] {x y : L} {k : ℕ} (hxy : x ≤ y) (hyx : Order.pred^[k] y ≤ x) :
    ∃ m : ℕ, x = Order.pred^[m] y := by
  induction k with
  | zero => simp only [Function.iterate_zero, id_eq] at hyx; exact ⟨0, le_antisymm hxy hyx⟩
  | succ k ih =>
    rcases le_or_gt (Order.pred^[k] y) x with hk | hk
    · exact ih hk
    · have hle := Order.le_pred_of_lt hk
      rw [← Function.iterate_succ_apply' Order.pred k y] at hle; exact ⟨k + 1, le_antisymm hle hyx⟩

theorem sameGalaxy_of_le_iff_exists_pred_iterate {L : Type u} [LinearOrder L] [SuccOrder L]
    [PredOrder L] {x y : L} (hxy : x ≤ y) :
    sameGalaxy L x y ↔ ∃ k : ℕ, x = Order.pred^[k] y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨k, hpk, _⟩ := sameGalaxy_iff_exists_pred_iterate_le.mp h
    exact exists_eq_pred_iterate_of_le_of_pred_iterate_le hxy hpk
  · rintro ⟨k, rfl⟩; exact sameGalaxy_iff_exists_pred_iterate_le.mpr
      ⟨k, le_rfl, (Order.pred_iterate_le k y).trans' (Order.pred_iterate_le k _)⟩

theorem sameGalaxy_iff_exists_eq_pred_iterate {L : Type u} [LinearOrder L] [SuccOrder L]
    [PredOrder L] {x y : L} :
    sameGalaxy L x y ↔ ∃ k : ℕ, y = Order.pred^[k] x ∨ x = Order.pred^[k] y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases le_total x y with hxy | hyx
    · exact ((sameGalaxy_of_le_iff_exists_pred_iterate hxy).mp h).imp fun _ ↦ Or.inr
    · exact ((sameGalaxy_of_le_iff_exists_pred_iterate hyx).mp (sameGalaxy_symm h)).imp
        fun _ ↦ Or.inl
  · rintro ⟨k, rfl | rfl⟩
    · exact sameGalaxy_symm
        ((sameGalaxy_of_le_iff_exists_pred_iterate (Order.pred_iterate_le k x)).mpr ⟨k, rfl⟩)
    · exact (sameGalaxy_of_le_iff_exists_pred_iterate (Order.pred_iterate_le k y)).mpr ⟨k, rfl⟩

end Pred

theorem ordConnected_sameGalaxy (L : Type u) [LinearOrder L] [SuccOrder L] (x : L) :
    Set.OrdConnected {y : L | sameGalaxy L x y} where
  out' y hy z hz w hw := by
    obtain ⟨k, _, hzy⟩ := sameGalaxy_trans (sameGalaxy_symm hy) hz
    exact sameGalaxy_trans hy ⟨k, hw.1.trans (Order.le_succ_iterate k w), hw.2.trans hzy⟩

theorem succPred_sameGalaxy_equivRelation_convex (L : Type u) [LinearOrder L] [SuccOrder L] :
    Equivalence (sameGalaxy L) ∧ ∀ x : L, Set.OrdConnected {y : L | sameGalaxy L x y} :=
  ⟨equivalence_sameGalaxy L, ordConnected_sameGalaxy L⟩

/-- Setoid of discrete galaxies on `L`. -/
@[expose]
def sameGalaxySetoid (L : Type u) [LinearOrder L] [SuccOrder L] : Setoid L :=
  ⟨sameGalaxy L, equivalence_sameGalaxy L⟩

theorem sameGalaxySetoid_def (L : Type u) [LinearOrder L] [SuccOrder L] :
    (sameGalaxySetoid L).r = sameGalaxy L := rfl

@[simp] theorem sameGalaxySetoid_r_iff (L : Type u) [LinearOrder L] [SuccOrder L] (x y : L) :
    (sameGalaxySetoid L).r x y ↔ sameGalaxy L x y := Iff.rfl

/-- Condensation of a linear successor order by its discrete galaxy equivalence relation. -/
@[expose]
def sameGalaxyCondensation (L : Type u) [LinearOrder L] [SuccOrder L] :
    PaperLib.Order.Condensation L :=
  PaperLib.Order.Condensation.ofIsCondensation (sameGalaxySetoid L) (ordConnected_sameGalaxy L)

theorem sameGalaxyCondensation_def (L : Type u) [LinearOrder L] [SuccOrder L] :
    (sameGalaxyCondensation L).r = sameGalaxy L := rfl

@[simp] theorem sameGalaxyCondensation_r_iff (L : Type u) [LinearOrder L] [SuccOrder L]
    (x y : L) : (sameGalaxyCondensation L).r x y ↔ sameGalaxy L x y := Iff.rfl

/-- The ordered quotient of discrete galaxies of `L`. -/
@[expose]
def GalaxyQuotient (L : Type u) [LinearOrder L] [SuccOrder L] : Type u :=
  (sameGalaxyCondensation L).Quotient

namespace GalaxyQuotient

noncomputable instance instLinearOrder (L : Type u) [LinearOrder L] [SuccOrder L] :
    LinearOrder (GalaxyQuotient L) :=
  inferInstanceAs (LinearOrder (sameGalaxyCondensation L).Quotient)

instance instNonempty (L : Type u) [LinearOrder L] [SuccOrder L] [Nonempty L] :
    Nonempty (GalaxyQuotient L) := inferInstanceAs (Nonempty (sameGalaxyCondensation L).Quotient)

instance instIsEmpty (L : Type u) [LinearOrder L] [SuccOrder L] [IsEmpty L] :
    IsEmpty (GalaxyQuotient L) := inferInstanceAs (IsEmpty (sameGalaxyCondensation L).Quotient)

/-- Quotient projection from `L` to `GalaxyQuotient L`. -/
@[expose]
def mk {L : Type u} [LinearOrder L] [SuccOrder L] (x : L) : GalaxyQuotient L :=
  (sameGalaxyCondensation L).mk x

/-- Order-preserving quotient map from `L` to `GalaxyQuotient L`. -/
@[expose]
def mkOrderHom (L : Type u) [LinearOrder L] [SuccOrder L] : L →o GalaxyQuotient L :=
  (sameGalaxyCondensation L).quotientOrderHom

@[simp] theorem mkOrderHom_apply (L : Type u) [LinearOrder L] [SuccOrder L] (x : L) :
    mkOrderHom L x = mk x := rfl

theorem surjective_mk (L : Type u) [LinearOrder L] [SuccOrder L] :
    Function.Surjective (mk : L → GalaxyQuotient L) := (sameGalaxyCondensation L).surjective_mk

/-- The fiber of `L` over a galaxy `g : GalaxyQuotient L`. -/
@[expose]
def Fiber {L : Type u} [LinearOrder L] [SuccOrder L] (g : GalaxyQuotient L) : Type u :=
  {x : L // mk x = g}

section Props

variable {L : Type u} [LinearOrder L] [SuccOrder L]

@[simp] theorem mk_eq_mk_iff {x y : L} : mk x = mk y ↔ sameGalaxy L x y :=
  (sameGalaxyCondensation L).mk_eq_mk_iff

theorem mk_le_mk_iff {x y : L} : mk x ≤ mk y ↔ x ≤ y ∨ sameGalaxy L x y :=
  (sameGalaxyCondensation L).mk_le_mk_iff

theorem mk_lt_mk_iff {x y : L} : mk x < mk y ↔ x < y ∧ ¬ sameGalaxy L x y :=
  (sameGalaxyCondensation L).mk_lt_mk_iff

theorem mk_mono : Monotone (mk : L → GalaxyQuotient L) := (mkOrderHom L).monotone

@[elab_as_elim]
theorem ind {motive : GalaxyQuotient L → Prop} (h : ∀ x : L, motive (mk x))
    (g : GalaxyQuotient L) : motive g := (sameGalaxyCondensation L).ind h g

@[elab_as_elim]
theorem ind₂ {motive : GalaxyQuotient L → GalaxyQuotient L → Prop}
    (h : ∀ x y : L, motive (mk x) (mk y)) (g₁ g₂ : GalaxyQuotient L) : motive g₁ g₂ :=
  (sameGalaxyCondensation L).ind₂ h g₁ g₂

instance instOrderBot [OrderBot L] : OrderBot (GalaxyQuotient L) where
  bot := mk (⊥ : L)
  bot_le g := by induction g using ind with | h x => exact mk_mono bot_le

theorem bot_eq [OrderBot L] : (⊥ : GalaxyQuotient L) = mk (⊥ : L) := rfl

instance instOrderTop [OrderTop L] : OrderTop (GalaxyQuotient L) where
  top := mk (⊤ : L)
  le_top g := by induction g using ind with | h x => exact mk_mono le_top

theorem top_eq [OrderTop L] : (⊤ : GalaxyQuotient L) = mk (⊤ : L) := rfl

@[ext] theorem fiber_ext {g : GalaxyQuotient L} {x y : g.Fiber} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

instance instLinearOrderFiber (g : GalaxyQuotient L) : LinearOrder g.Fiber :=
  inferInstanceAs (LinearOrder {x : L // mk x = g})

@[simp] theorem fiber_le_iff {g : GalaxyQuotient L} {x y : g.Fiber} : x ≤ y ↔ x.1 ≤ y.1 := Iff.rfl

@[simp] theorem fiber_lt_iff {g : GalaxyQuotient L} {x y : g.Fiber} : x < y ↔ x.1 < y.1 := Iff.rfl

instance instNonemptyFiber (g : GalaxyQuotient L) : Nonempty g.Fiber :=
  let ⟨x, hx⟩ := surjective_mk L g; ⟨⟨x, hx⟩⟩

theorem ordConnected_fiberSet (g : GalaxyQuotient L) : Set.OrdConnected {x : L | mk x = g} := by
  obtain ⟨x₀, rfl⟩ := surjective_mk L g
  convert ordConnected_sameGalaxy L x₀ using 1
  ext y; simp only [Set.mem_ofPred_eq, mk_eq_mk_iff, sameGalaxy_comm]

noncomputable instance instSuccOrderFiber (g : GalaxyQuotient L) : SuccOrder g.Fiber :=
  @Set.OrdConnected.succOrder L _ {x : L | mk x = g} ⟨(ordConnected_fiberSet g).out'⟩ _

noncomputable instance instPredOrderFiber [PredOrder L] (g : GalaxyQuotient L) :
    PredOrder g.Fiber :=
  @Set.OrdConnected.predOrder L _ {x : L | mk x = g} ⟨(ordConnected_fiberSet g).out'⟩ _

@[simp] theorem coe_succ_fiber {g : GalaxyQuotient L} (x : g.Fiber) :
    (Order.succ x).1 = Order.succ x.1 :=
  @coe_succ_of_mem L _ {y : L | mk y = g} ⟨(ordConnected_fiberSet g).out'⟩ _ x
    ((mk_eq_mk_iff.mpr (sameGalaxy_symm (sameGalaxy_succ L x.1))).trans x.2)

@[simp] theorem coe_succ_iterate_fiber {g : GalaxyQuotient L} (k : ℕ) (x : g.Fiber) :
    (Order.succ^[k] x).1 = Order.succ^[k] x.1 := by
  induction k with | zero => rfl | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_succ_fiber, ih]

@[simp] theorem coe_pred_fiber [PredOrder L] {g : GalaxyQuotient L} (x : g.Fiber) :
    (Order.pred x).1 = Order.pred x.1 :=
  @coe_pred_of_mem L _ {y : L | mk y = g} ⟨(ordConnected_fiberSet g).out'⟩ _ x
    ((mk_eq_mk_iff.mpr (sameGalaxy_symm (sameGalaxy_pred L x.1))).trans x.2)

@[simp] theorem coe_pred_iterate_fiber [PredOrder L] {g : GalaxyQuotient L} (k : ℕ) (x : g.Fiber) :
    (Order.pred^[k] x).1 = Order.pred^[k] x.1 := by
  induction k with | zero => rfl | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_pred_fiber, ih]

theorem isMax_fiber_iff {g : GalaxyQuotient L} {x : g.Fiber} : IsMax x ↔ IsMax x.1 := by
  rw [← Order.succ_eq_iff_isMax, ← Order.succ_eq_iff_isMax]
  exact ⟨fun h ↦ (coe_succ_fiber x).symm.trans (congrArg Subtype.val h),
    fun h ↦ by ext; rw [coe_succ_fiber, h]⟩

theorem isMin_fiber_iff [PredOrder L] {g : GalaxyQuotient L} {x : g.Fiber} :
    IsMin x ↔ IsMin x.1 := by
  rw [← Order.pred_eq_iff_isMin, ← Order.pred_eq_iff_isMin]
  exact ⟨fun h ↦ (coe_pred_fiber x).symm.trans (congrArg Subtype.val h),
    fun h ↦ by ext; rw [coe_pred_fiber, h]⟩

instance instIsSuccArchimedeanFiber (g : GalaxyQuotient L) : IsSuccArchimedean g.Fiber where
  exists_succ_iterate_of_le {a b} hab := by
    have hrel : sameGalaxy L a.1 b.1 := mk_eq_mk_iff.mp (a.2.trans b.2.symm)
    obtain ⟨k, hk⟩ := (sameGalaxy_of_le_iff_exists_succ_iterate (fiber_le_iff.mp hab)).mp hrel
    exact ⟨k, by ext; rw [coe_succ_iterate_fiber, ← hk]⟩

instance instIsPredArchimedeanFiber [PredOrder L] (g : GalaxyQuotient L) :
    IsPredArchimedean g.Fiber := LinearOrder.isPredArchimedean_of_isSuccArchimedean

end Props

end GalaxyQuotient

end SameGalaxy

section Classification

/-- The four isomorphism types of discrete linear galaxies. -/
inductive GalaxyType : Type
  | int | nat | natDual | fin (k : ℕ)
  deriving DecidableEq

/-- The canonical representative linear order for each `GalaxyType`. -/
@[expose]
def GalaxyType.Model : GalaxyType → Type
  | .int => ℤ | .nat => ℕ | .natDual => ℕᵒᵈ | .fin k => Fin (k + 1)

@[simp] theorem GalaxyType.Model_int : GalaxyType.Model .int = ℤ := rfl

@[simp] theorem GalaxyType.Model_nat : GalaxyType.Model .nat = ℕ := rfl

@[simp] theorem GalaxyType.Model_natDual : GalaxyType.Model .natDual = ℕᵒᵈ := rfl

@[simp] theorem GalaxyType.Model_fin (k : ℕ) : GalaxyType.Model (.fin k) = Fin (k + 1) := rfl

instance GalaxyType.instLinearOrderModel : ∀ t : GalaxyType, LinearOrder t.Model
  | .int => inferInstanceAs (LinearOrder ℤ) | .nat => inferInstanceAs (LinearOrder ℕ)
  | .natDual => inferInstanceAs (LinearOrder ℕᵒᵈ)
  | .fin k => inferInstanceAs (LinearOrder (Fin (k + 1)))

instance GalaxyType.instNonemptyModel : ∀ t : GalaxyType, Nonempty t.Model
  | .int => inferInstanceAs (Nonempty ℤ) | .nat => inferInstanceAs (Nonempty ℕ)
  | .natDual => inferInstanceAs (Nonempty ℕᵒᵈ)
  | .fin k => inferInstanceAs (Nonempty (Fin (k + 1)))

instance GalaxyType.instSuccOrderModel : ∀ t : GalaxyType, SuccOrder t.Model
  | .int => inferInstanceAs (SuccOrder ℤ) | .nat => inferInstanceAs (SuccOrder ℕ)
  | .natDual => inferInstanceAs (SuccOrder ℕᵒᵈ)
  | .fin k => inferInstanceAs (SuccOrder (Fin (k + 1)))

instance GalaxyType.instPredOrderModel : ∀ t : GalaxyType, PredOrder t.Model
  | .int => inferInstanceAs (PredOrder ℤ) | .nat => inferInstanceAs (PredOrder ℕ)
  | .natDual => inferInstanceAs (PredOrder ℕᵒᵈ)
  | .fin k => inferInstanceAs (PredOrder (Fin (k + 1)))

instance GalaxyType.instIsSuccArchimedeanModel : ∀ t : GalaxyType, IsSuccArchimedean t.Model
  | .int => inferInstanceAs (IsSuccArchimedean ℤ) | .nat => inferInstanceAs (IsSuccArchimedean ℕ)
  | .natDual => inferInstanceAs (IsSuccArchimedean ℕᵒᵈ)
  | .fin k => inferInstanceAs (IsSuccArchimedean (Fin (k + 1)))

instance GalaxyType.instIsPredArchimedeanModel : ∀ t : GalaxyType, IsPredArchimedean t.Model
  | .int => inferInstanceAs (IsPredArchimedean ℤ) | .nat => inferInstanceAs (IsPredArchimedean ℕ)
  | .natDual => inferInstanceAs (IsPredArchimedean ℕᵒᵈ)
  | .fin k => inferInstanceAs (IsPredArchimedean (Fin (k + 1)))

/-- The canonical convex integer interval associated with each `GalaxyType`. -/
@[expose]
def GalaxyType.IntInterval : GalaxyType → Set ℤ
  | .int => Set.univ | .nat => Set.Ici 0 | .natDual => Set.Iic 0 | .fin k => Set.Icc 0 (k : ℤ)

@[simp] theorem GalaxyType.IntInterval_int : GalaxyType.IntInterval .int = Set.univ := rfl

@[simp] theorem GalaxyType.IntInterval_nat : GalaxyType.IntInterval .nat = Set.Ici 0 := rfl

@[simp] theorem GalaxyType.IntInterval_natDual : GalaxyType.IntInterval .natDual = Set.Iic 0 := rfl

@[simp] theorem GalaxyType.IntInterval_fin (k : ℕ) :
    GalaxyType.IntInterval (.fin k) = Set.Icc (0 : ℤ) (k : ℤ) := rfl

theorem GalaxyType.ordConnected_intInterval (t : GalaxyType) : Set.OrdConnected t.IntInterval := by
  cases t with
  | int => exact Set.ordConnected_univ | nat => exact Set.ordConnected_Ici
  | natDual => exact Set.ordConnected_Iic | fin _ => exact Set.ordConnected_Icc

theorem GalaxyType.nonempty_intInterval (t : GalaxyType) : t.IntInterval.Nonempty := by
  cases t with
  | int => exact ⟨(0 : ℤ), trivial⟩
  | nat => exact ⟨(0 : ℤ), by simp⟩
  | natDual => exact ⟨(0 : ℤ), by simp⟩
  | fin k => exact ⟨(0 : ℤ), by simp⟩

/-- Canonical order isomorphism `ℕ ≃o Set.Ici (0 : ℤ)`. -/
@[expose]
def orderIsoNatIciZero : ℕ ≃o ↥(Set.Ici (0 : ℤ)) where
  toFun n := ⟨(n : ℤ), Int.natCast_nonneg n⟩
  invFun z := z.1.toNat
  left_inv := Int.toNat_natCast
  right_inv z := Subtype.ext (Int.toNat_of_nonneg z.2)
  map_rel_iff' := by intro _ _; exact Int.ofNat_le

@[simp] theorem orderIsoNatIciZero_apply (n : ℕ) : (orderIsoNatIciZero n : ℤ) = (n : ℤ) := rfl

@[simp] theorem orderIsoNatIciZero_symm_apply (z : ↥(Set.Ici (0 : ℤ))) :
    orderIsoNatIciZero.symm z = z.1.toNat := rfl

/-- Canonical order isomorphism `ℕᵒᵈ ≃o Set.Iic (0 : ℤ)`. -/
@[expose]
def orderIsoNatDualIicZero : ℕᵒᵈ ≃o ↥(Set.Iic (0 : ℤ)) where
  toFun n := ⟨-((OrderDual.ofDual n : ℕ) : ℤ), by
    simpa only [Set.mem_Iic, Left.neg_nonpos_iff] using Int.natCast_nonneg (OrderDual.ofDual n)⟩
  invFun z := OrderDual.toDual (-z.1).toNat
  left_inv n := by simp only [neg_neg, Int.toNat_natCast, OrderDual.toDual_ofDual]
  right_inv z := by
    ext; simp [OrderDual.ofDual_toDual, Int.toNat_of_nonneg (Int.neg_nonneg.mpr z.2)]
  map_rel_iff' := by
    intro a b; simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk, neg_le_neg_iff, Int.ofNat_le]
    exact OrderDual.toDual_le_toDual.symm

@[simp] theorem orderIsoNatDualIicZero_apply (n : ℕᵒᵈ) :
    (orderIsoNatDualIicZero n : ℤ) = -((OrderDual.ofDual n : ℕ) : ℤ) := rfl

@[simp] theorem orderIsoNatDualIicZero_symm_apply (z : ↥(Set.Iic (0 : ℤ))) :
    orderIsoNatDualIicZero.symm z = OrderDual.toDual (-z.1).toNat := rfl

/-- Canonical order isomorphism `Fin (k + 1) ≃o Set.Icc (0 : ℤ) (k : ℤ)`. -/
@[expose]
def orderIsoFinIccZero (k : ℕ) : Fin (k + 1) ≃o ↥(Set.Icc (0 : ℤ) (k : ℤ)) where
  toFun i := ⟨(i.1 : ℤ), Int.natCast_nonneg i.1, by exact_mod_cast Nat.le_of_lt_succ i.2⟩
  invFun z := ⟨z.1.toNat, Nat.lt_succ_of_le (Int.ofNat_le.mp
    (by rw [Int.toNat_of_nonneg z.2.1]; exact z.2.2))⟩
  left_inv i := by ext; simp only [Int.toNat_natCast]
  right_inv z := by ext; exact Int.toNat_of_nonneg z.2.1
  map_rel_iff' := by intro _ _; exact Int.ofNat_le.trans Fin.val_fin_le.symm

@[simp] theorem orderIsoFinIccZero_apply (k : ℕ) (i : Fin (k + 1)) :
    (orderIsoFinIccZero k i : ℤ) = (i.1 : ℤ) := rfl

@[simp] theorem orderIsoFinIccZero_symm_apply_val (k : ℕ) (z : ↥(Set.Icc (0 : ℤ) (k : ℤ))) :
    ((orderIsoFinIccZero k).symm z).1 = z.1.toNat := rfl

/-- Canonical order isomorphism between `t.Model` and `↥t.IntInterval`. -/
def GalaxyType.modelOrderIsoIntInterval : ∀ t : GalaxyType, t.Model ≃o ↥t.IntInterval
  | .int => PaperLib.Order.orderIsoIntUniv | .nat => orderIsoNatIciZero
  | .natDual => orderIsoNatDualIicZero | .fin k => orderIsoFinIccZero k

private theorem exists_isMin_of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) : (∃ m : α, IsMin m) ↔ ∃ m : β, IsMin m :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨e m, e.isMin_apply.mpr hm⟩, fun ⟨m, hm⟩ ↦ ⟨e.symm m, e.symm.isMin_apply.mpr hm⟩⟩

private theorem exists_isMax_of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) : (∃ M : α, IsMax M) ↔ ∃ M : β, IsMax M :=
  ⟨fun ⟨M, hM⟩ ↦ ⟨e M, e.isMax_apply.mpr hM⟩, fun ⟨M, hM⟩ ↦ ⟨e.symm M, e.symm.isMax_apply.mpr hM⟩⟩

private theorem not_exists_isMin_int : ¬ ∃ m : ℤ, IsMin m :=
  fun ⟨m, hm⟩ ↦ absurd (hm (Int.sub_one_lt_of_le (le_refl m)).le) (by lia)

private theorem not_exists_isMax_int : ¬ ∃ M : ℤ, IsMax M :=
  fun ⟨M, hM⟩ ↦ absurd (hM (Int.lt_add_one_iff.mpr (le_refl M)).le) (by lia)

private theorem not_exists_isMax_nat : ¬ ∃ M : ℕ, IsMax M :=
  fun ⟨M, hM⟩ ↦ absurd (hM (Nat.le_succ M)) (by lia)

private theorem not_exists_isMin_natDual : ¬ ∃ m : ℕᵒᵈ, IsMin m := fun ⟨m, hm⟩ ↦
  absurd (hm (OrderDual.toDual_le_toDual.mpr (Nat.le_succ (OrderDual.ofDual m))))
    (by change ¬ OrderDual.ofDual m + 1 ≤ OrderDual.ofDual m; lia)

private theorem model_hasMin_iff (t : GalaxyType) :
    (∃ m : t.Model, IsMin m) ↔ t = .nat ∨ ∃ k, t = .fin k := by
  cases t with
  | int => exact ⟨fun h ↦ absurd h not_exists_isMin_int, by rintro (h | ⟨_, h⟩) <;> cases h⟩
  | nat => dsimp only [GalaxyType.Model]; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨⊥, isMin_bot⟩⟩
  | natDual =>
    exact ⟨fun h ↦ absurd h not_exists_isMin_natDual, by rintro (h | ⟨_, h⟩) <;> cases h⟩
  | fin k =>
    dsimp only [GalaxyType.Model]; exact ⟨fun _ ↦ Or.inr ⟨k, rfl⟩, fun _ ↦ ⟨⊥, isMin_bot⟩⟩

private theorem model_hasMax_iff (t : GalaxyType) :
    (∃ M : t.Model, IsMax M) ↔ t = .natDual ∨ ∃ k, t = .fin k := by
  cases t with
  | int => exact ⟨fun h ↦ absurd h not_exists_isMax_int, by rintro (h | ⟨_, h⟩) <;> cases h⟩
  | nat => exact ⟨fun h ↦ absurd h not_exists_isMax_nat, by rintro (h | ⟨_, h⟩) <;> cases h⟩
  | natDual => dsimp only [GalaxyType.Model]; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨⊤, isMax_top⟩⟩
  | fin k =>
    dsimp only [GalaxyType.Model]; exact ⟨fun _ ↦ Or.inr ⟨k, rfl⟩, fun _ ↦ ⟨⊤, isMax_top⟩⟩

theorem GalaxyType.model_orderIso_iff {t₁ t₂ : GalaxyType} :
    Nonempty (t₁.Model ≃o t₂.Model) ↔ t₁ = t₂ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨OrderIso.refl _⟩⟩
  have hmin : (t₁ = .nat ∨ ∃ k, t₁ = .fin k) ↔ (t₂ = .nat ∨ ∃ k, t₂ = .fin k) := by
    rw [← model_hasMin_iff t₁, ← model_hasMin_iff t₂]; exact exists_isMin_of_orderIso e
  have hmax : (t₁ = .natDual ∨ ∃ k, t₁ = .fin k) ↔ (t₂ = .natDual ∨ ∃ k, t₂ = .fin k) := by
    rw [← model_hasMax_iff t₁, ← model_hasMax_iff t₂]; exact exists_isMax_of_orderIso e
  cases t₁ <;> cases t₂ <;> simp at hmin hmax <;> try rfl
  dsimp only [GalaxyType.Model] at e
  have hcard := Nat.card_congr e.toEquiv
  simp only [Nat.card_fin] at hcard; exact congrArg GalaxyType.fin (Nat.succ.inj hcard)

theorem GalaxyType.intInterval_orderIso_iff {t₁ t₂ : GalaxyType} :
    Nonempty (↥t₁.IntInterval ≃o ↥t₂.IntInterval) ↔ t₁ = t₂ :=
  ⟨fun ⟨e⟩ ↦ model_orderIso_iff.mp
    ⟨((modelOrderIsoIntInterval t₁).trans e).trans (modelOrderIsoIntInterval t₂).symm⟩,
    fun h ↦ h ▸ ⟨OrderIso.refl _⟩⟩

section FiberClassification

variable {L : Type u} [LinearOrder L] [SuccOrder L] [PredOrder L]

private noncomputable def orderIsoFinOfBotTop (α : Type u) [LinearOrder α] [SuccOrder α]
    [PredOrder α] [IsSuccArchimedean α] [OrderBot α] [OrderTop α] :
    Σ' n : ℕ, 0 < n ∧ Nonempty (α ≃o Fin n) :=
  let N := (toZ (⊥ : α) (⊤ : α)).toNat + 1
  ⟨N, Nat.succ_pos _, ⟨(orderIsoRangeOfLinearSuccPredArch : α ≃o Finset.range N).trans
    ⟨⟨fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩, fun i ↦ ⟨i.1, Finset.mem_range.mpr i.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩⟩⟩

theorem exists_isMin_fiber_iff (g : GalaxyQuotient L) :
    (∃ m : g.Fiber, IsMin m) ↔ ∃ m : L, GalaxyQuotient.mk m = g ∧ IsMin m :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨m.1, m.2, GalaxyQuotient.isMin_fiber_iff.mp hm⟩,
    fun ⟨m, hm_eq, hm⟩ ↦ ⟨⟨m, hm_eq⟩, GalaxyQuotient.isMin_fiber_iff.mpr hm⟩⟩

omit [PredOrder L] in
theorem exists_isMax_fiber_iff (g : GalaxyQuotient L) :
    (∃ M : g.Fiber, IsMax M) ↔ ∃ M : L, GalaxyQuotient.mk M = g ∧ IsMax M :=
  ⟨fun ⟨M, hM⟩ ↦ ⟨M.1, M.2, GalaxyQuotient.isMax_fiber_iff.mp hM⟩,
    fun ⟨M, hM_eq, hM⟩ ↦ ⟨⟨M, hM_eq⟩, GalaxyQuotient.isMax_fiber_iff.mpr hM⟩⟩

theorem nonempty_fiber_orderIso_int_iff (g : GalaxyQuotient L) :
    Nonempty (g.Fiber ≃o ℤ) ↔ (¬ ∃ m : g.Fiber, IsMin m) ∧ (¬ ∃ M : g.Fiber, IsMax M) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨fun h ↦ not_exists_isMin_int ((exists_isMin_of_orderIso e).mp h),
    fun h ↦ not_exists_isMax_int ((exists_isMax_of_orderIso e).mp h)⟩, fun ⟨hmin, hmax⟩ ↦ ?_⟩
  have _ : NoMinOrder g.Fiber := ⟨fun a ↦ not_isMin_iff.mp (fun h ↦ hmin ⟨a, h⟩)⟩
  have _ : NoMaxOrder g.Fiber := ⟨fun a ↦ not_isMax_iff.mp (fun h ↦ hmax ⟨a, h⟩)⟩
  exact ⟨orderIsoIntOfLinearSuccPredArch⟩

theorem nonempty_fiber_orderIso_nat_iff (g : GalaxyQuotient L) :
    Nonempty (g.Fiber ≃o ℕ) ↔ (∃ m : g.Fiber, IsMin m) ∧ (¬ ∃ M : g.Fiber, IsMax M) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨(exists_isMin_of_orderIso e).mpr ⟨⊥, isMin_bot⟩,
    fun h ↦ not_exists_isMax_nat ((exists_isMax_of_orderIso e).mp h)⟩, fun ⟨⟨m, hm⟩, hmax⟩ ↦ ?_⟩
  let _ : OrderBot g.Fiber :=
    { bot := m, bot_le := fun _ ↦ le_of_not_gt fun h ↦ h.not_ge (hm h.le) }
  have _ : NoMaxOrder g.Fiber := ⟨fun a ↦ not_isMax_iff.mp (fun h ↦ hmax ⟨a, h⟩)⟩
  exact ⟨orderIsoNatOfLinearSuccPredArch⟩

theorem nonempty_fiber_orderIso_natDual_iff (g : GalaxyQuotient L) :
    Nonempty (g.Fiber ≃o ℕᵒᵈ) ↔ (¬ ∃ m : g.Fiber, IsMin m) ∧ (∃ M : g.Fiber, IsMax M) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨fun h ↦ not_exists_isMin_natDual ((exists_isMin_of_orderIso e).mp h),
    (exists_isMax_of_orderIso e).mpr ⟨⊤, isMax_top⟩⟩, fun ⟨hmin, ⟨M, hM⟩⟩ ↦ ?_⟩
  let _ : OrderBot (g.Fiber)ᵒᵈ :=
    { bot := OrderDual.toDual M
      bot_le := fun x ↦ by
        change OrderDual.ofDual x ≤ M; exact le_of_not_gt fun h ↦ h.not_ge (hM h.le) }
  have _ : NoMaxOrder (g.Fiber)ᵒᵈ := ⟨fun a ↦
    let ⟨b, hb⟩ := not_isMin_iff.mp (fun h ↦ hmin ⟨OrderDual.ofDual a, h⟩)
    ⟨OrderDual.toDual b, hb⟩⟩
  let eDual : (g.Fiber)ᵒᵈ ≃o ℕ := orderIsoNatOfLinearSuccPredArch
  exact ⟨⟨⟨fun x ↦ OrderDual.toDual (eDual (OrderDual.toDual x)),
    fun n ↦ OrderDual.ofDual (eDual.symm (OrderDual.ofDual n)), fun _ ↦ by simp, fun _ ↦ by simp⟩,
    fun {_ _} ↦ by
      dsimp; rw [OrderDual.toDual_le_toDual, eDual.le_iff_le, OrderDual.toDual_le_toDual]⟩⟩

theorem exists_pos_nonempty_fiber_orderIso_fin_iff (g : GalaxyQuotient L) :
    (∃ n : ℕ, 0 < n ∧ Nonempty (g.Fiber ≃o Fin n)) ↔
      (∃ m : g.Fiber, IsMin m) ∧ (∃ M : g.Fiber, IsMax M) := by
  constructor
  · rintro ⟨n, hn, ⟨e⟩⟩; let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
    exact ⟨(exists_isMin_of_orderIso e).mpr ⟨⊥, isMin_bot⟩,
      (exists_isMax_of_orderIso e).mpr ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩,
        fun x _ ↦ Nat.le_sub_one_of_lt x.2⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨M, hM⟩⟩
    let _ : OrderBot g.Fiber :=
      { bot := m, bot_le := fun _ ↦ le_of_not_gt fun h ↦ h.not_ge (hm h.le) }
    let _ : OrderTop g.Fiber :=
      { top := M, le_top := fun _ ↦ le_of_not_gt fun h ↦ h.not_ge (hM h.le) }
    exact orderIsoFinOfBotTop g.Fiber |>.elim fun n ⟨hn, he⟩ ↦ ⟨n, hn, he⟩

theorem nonempty_fiber_orderIso_intUniv_iff (g : GalaxyQuotient L) :
    Nonempty (g.Fiber ≃o (Set.univ : Set ℤ)) ↔
      (¬ ∃ m : g.Fiber, IsMin m) ∧ (¬ ∃ M : g.Fiber, IsMax M) := by
  rw [← nonempty_fiber_orderIso_int_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.trans PaperLib.Order.orderIsoIntUniv.symm⟩,
    fun ⟨e⟩ ↦ ⟨e.trans PaperLib.Order.orderIsoIntUniv⟩⟩

theorem nonempty_fiber_orderIso_iciZero_iff (g : GalaxyQuotient L) :
    Nonempty (g.Fiber ≃o ↥(Set.Ici (0 : ℤ))) ↔
      (∃ m : g.Fiber, IsMin m) ∧ (¬ ∃ M : g.Fiber, IsMax M) := by
  rw [← nonempty_fiber_orderIso_nat_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.trans orderIsoNatIciZero.symm⟩, fun ⟨e⟩ ↦ ⟨e.trans orderIsoNatIciZero⟩⟩

theorem nonempty_fiber_orderIso_iicZero_iff (g : GalaxyQuotient L) :
    Nonempty (g.Fiber ≃o ↥(Set.Iic (0 : ℤ))) ↔
      (¬ ∃ m : g.Fiber, IsMin m) ∧ (∃ M : g.Fiber, IsMax M) := by
  rw [← nonempty_fiber_orderIso_natDual_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.trans orderIsoNatDualIicZero.symm⟩,
    fun ⟨e⟩ ↦ ⟨e.trans orderIsoNatDualIicZero⟩⟩

theorem exists_nonempty_fiber_orderIso_iccZero_iff (g : GalaxyQuotient L) :
    (∃ k : ℕ, Nonempty (g.Fiber ≃o ↥(Set.Icc (0 : ℤ) (k : ℤ)))) ↔
      (∃ m : g.Fiber, IsMin m) ∧ (∃ M : g.Fiber, IsMax M) := by
  rw [← exists_pos_nonempty_fiber_orderIso_fin_iff]
  refine ⟨fun ⟨k, ⟨e⟩⟩ ↦ ⟨k + 1, Nat.succ_pos k, ⟨e.trans (orderIsoFinIccZero k).symm⟩⟩, ?_⟩
  rintro ⟨n, hn, ⟨e⟩⟩
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨k, rfl⟩
  exact ⟨k, ⟨e.trans (orderIsoFinIccZero k)⟩⟩

/-- Every discrete galaxy fiber is order-isomorphic to one of the four canonical convex integer
intervals `Set.univ`, `Set.Ici 0`, `Set.Iic 0`, or `Set.Icc 0 k`. -/
theorem linearSuccPred_galaxyIso_intInterval (g : GalaxyQuotient L) :
    Nonempty (g.Fiber ≃o (Set.univ : Set ℤ)) ∨ Nonempty (g.Fiber ≃o ↥(Set.Ici (0 : ℤ))) ∨
      Nonempty (g.Fiber ≃o ↥(Set.Iic (0 : ℤ))) ∨
      ∃ k : ℕ, Nonempty (g.Fiber ≃o ↥(Set.Icc (0 : ℤ) (k : ℤ))) := by
  by_cases hmin : ∃ m : g.Fiber, IsMin m <;> by_cases hmax : ∃ M : g.Fiber, IsMax M
  · exact Or.inr (Or.inr (Or.inr ((exists_nonempty_fiber_orderIso_iccZero_iff g).mpr ⟨hmin, hmax⟩)))
  · exact Or.inr (Or.inl ((nonempty_fiber_orderIso_iciZero_iff g).mpr ⟨hmin, hmax⟩))
  · exact Or.inr (Or.inr (Or.inl ((nonempty_fiber_orderIso_iicZero_iff g).mpr ⟨hmin, hmax⟩)))
  · exact Or.inl ((nonempty_fiber_orderIso_intUniv_iff g).mpr ⟨hmin, hmax⟩)

/-- Every discrete galaxy fiber is order-isomorphic to `ℤ`, `ℕ`, `ℕᵒᵈ`, or `Fin n` for a
positive `n : ℕ`. -/
theorem linearSuccPred_galaxyIso_model (g : GalaxyQuotient L) :
    Nonempty (g.Fiber ≃o ℤ) ∨ Nonempty (g.Fiber ≃o ℕ) ∨ Nonempty (g.Fiber ≃o ℕᵒᵈ) ∨
      ∃ n : ℕ, 0 < n ∧ Nonempty (g.Fiber ≃o Fin n) := by
  by_cases hmin : ∃ m : g.Fiber, IsMin m <;> by_cases hmax : ∃ M : g.Fiber, IsMax M
  · exact Or.inr (Or.inr (Or.inr ((exists_pos_nonempty_fiber_orderIso_fin_iff g).mpr ⟨hmin, hmax⟩)))
  · exact Or.inr (Or.inl ((nonempty_fiber_orderIso_nat_iff g).mpr ⟨hmin, hmax⟩))
  · exact Or.inr (Or.inr (Or.inl ((nonempty_fiber_orderIso_natDual_iff g).mpr ⟨hmin, hmax⟩)))
  · exact Or.inl ((nonempty_fiber_orderIso_int_iff g).mpr ⟨hmin, hmax⟩)

theorem existsUnique_galaxyType_fiber (g : GalaxyQuotient L) :
    ∃! t : GalaxyType, Nonempty (g.Fiber ≃o t.Model) := by
  have hex : ∃ t : GalaxyType, Nonempty (g.Fiber ≃o t.Model) := by
    rcases linearSuccPred_galaxyIso_model g with h | h | h | ⟨n, hn, h⟩
    · exact ⟨.int, h⟩
    · exact ⟨.nat, h⟩
    · exact ⟨.natDual, h⟩
    · rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨k, rfl⟩; exact ⟨.fin k, h⟩
  obtain ⟨t, ht⟩ := hex; refine ⟨t, ht, fun t' ⟨e'⟩ ↦ ?_⟩
  obtain ⟨e⟩ := ht; exact GalaxyType.model_orderIso_iff.mp ⟨e'.symm.trans e⟩

theorem existsUnique_galaxyType_intInterval (g : GalaxyQuotient L) :
    ∃! t : GalaxyType, Nonempty (g.Fiber ≃o ↥t.IntInterval) := by
  obtain ⟨t, ⟨e⟩, huniq⟩ := existsUnique_galaxyType_fiber g
  exact ⟨t, ⟨e.trans (GalaxyType.modelOrderIsoIntInterval t)⟩,
    fun t' ⟨e'⟩ ↦ huniq t' ⟨e'.trans (GalaxyType.modelOrderIsoIntInterval t').symm⟩⟩

end FiberClassification

end Classification

section Reconstruction

variable (L : Type u) [LinearOrder L] [SuccOrder L]

/-- Exact lexicographic sigma decomposition of a linear successor order over its galaxies. -/
@[expose]
def galaxySigmaLexOrderIso : L ≃o Σₗ g : GalaxyQuotient L, g.Fiber where
  toFun x := toLex (⟨GalaxyQuotient.mk x, ⟨x, rfl⟩⟩ : Σ g : GalaxyQuotient L, g.Fiber)
  invFun p := (ofLex p).2.1
  left_inv _ := rfl
  right_inv p := by
    induction p using Lex.rec with
    | _ p => rcases p with ⟨g, ⟨x, hx⟩⟩; dsimp only at hx ⊢; subst hx; rfl
  map_rel_iff' := by
    intro x y
    have hdir : ∀ (g₁ g₂ : GalaxyQuotient L) (a : g₁.Fiber) (b : g₂.Fiber),
        toLex (⟨g₁, a⟩ : Σ g : GalaxyQuotient L, g.Fiber) ≤ toLex ⟨g₂, b⟩ → a.1 ≤ b.1 := by
      intro g₁ g₂ a b h; cases h with
      | left _ _ hlt =>
        have hx := a.2; have hy := b.2; rw [← hx, ← hy] at hlt
        exact (GalaxyQuotient.mk_lt_mk_iff.mp hlt).1.le
      | right _ _ hle => exact hle
    have hrev : x ≤ y →
        toLex (⟨GalaxyQuotient.mk x, ⟨x, rfl⟩⟩ : Σ g : GalaxyQuotient L, g.Fiber) ≤
          toLex ⟨GalaxyQuotient.mk y, ⟨y, rfl⟩⟩ := by
      intro hxy; rcases eq_or_lt_of_le (GalaxyQuotient.mk_mono hxy) with heq | hlt
      · have hcast : ∀ {g₁ g₂ : GalaxyQuotient L} (_ : g₁ = g₂) (a : g₁.Fiber) (b : g₂.Fiber),
            a.1 ≤ b.1 →
              toLex (⟨g₁, a⟩ : Σ g : GalaxyQuotient L, g.Fiber) ≤ toLex ⟨g₂, b⟩ := by
          rintro g _ rfl a b h; exact Sigma.Lex.right a b h
        exact hcast heq ⟨x, rfl⟩ ⟨y, rfl⟩ hxy
      · exact Sigma.Lex.left _ _ hlt
    exact ⟨fun h ↦ hdir _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ h, hrev⟩

@[simp, grind =]
theorem galaxySigmaLexOrderIso_apply (x : L) :
    galaxySigmaLexOrderIso L x =
      toLex (⟨GalaxyQuotient.mk x, ⟨x, rfl⟩⟩ : Σ g : GalaxyQuotient L, g.Fiber) := rfl

@[simp, grind =]
theorem galaxySigmaLexOrderIso_symm_apply (p : Σₗ g : GalaxyQuotient L, g.Fiber) :
    (galaxySigmaLexOrderIso L).symm p = (ofLex p).2.1 := rfl

theorem lexProdIntOrderIso_of_noEndpoints [PredOrder L] [NoMinOrder L] [NoMaxOrder L] :
    Nonempty (L ≃o GalaxyQuotient L ×ₗ ℤ) := by
  have hfib : ∀ g : GalaxyQuotient L, Nonempty (g.Fiber ≃o ℤ) := fun g ↦
    (nonempty_fiber_orderIso_int_iff g).mpr
      ⟨fun ⟨m, hm⟩ ↦ absurd (GalaxyQuotient.isMin_fiber_iff.mp hm) (not_isMin m.1),
       fun ⟨M, hM⟩ ↦ absurd (GalaxyQuotient.isMax_fiber_iff.mp hM) (not_isMax M.1)⟩
  let e₁ : (Σₗ g : GalaxyQuotient L, g.Fiber) ≃o (Σₗ _ : GalaxyQuotient L, ℤ) :=
    OrderIso.sigmaLexCongr (OrderIso.refl (GalaxyQuotient L)) (fun g ↦ Classical.choice (hfib g))
  exact ⟨((galaxySigmaLexOrderIso L).trans e₁).trans (OrderIso.sigmaLexProdLex _ ℤ)⟩

theorem natSumLexProdIntOrderIso_of_orderBot_noMax [PredOrder L] [OrderBot L] [NoMaxOrder L] :
    Nonempty (L ≃o ℕ ⊕ₗ ({g : GalaxyQuotient L // ⊥ < g} ×ₗ ℤ)) := by
  let H : Set L := {x : L | GalaxyQuotient.mk x = ⊥}
  have hH_lower : IsLowerSet H := fun _ _ hxy hx ↦
    le_bot_iff.mp ((GalaxyQuotient.mk_mono hxy).trans hx.le)
  let eH : ↥H ≃o (⊥ : GalaxyQuotient L).Fiber :=
    ⟨⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hbot_nat : Nonempty ((⊥ : GalaxyQuotient L).Fiber ≃o ℕ) :=
    (nonempty_fiber_orderIso_nat_iff (⊥ : GalaxyQuotient L)).mpr
      ⟨⟨⟨⊥, GalaxyQuotient.bot_eq.symm⟩, GalaxyQuotient.isMin_fiber_iff.mpr isMin_bot⟩,
       fun ⟨M, hM⟩ ↦ absurd (GalaxyQuotient.isMax_fiber_iff.mp hM) (not_isMax M.1)⟩
  let φ : ↥(Hᶜ) →o {g : GalaxyQuotient L // ⊥ < g} :=
    ⟨fun x ↦ ⟨GalaxyQuotient.mk x.1, bot_lt_iff_ne_bot.mpr x.2⟩,
      fun _ _ hxy ↦ GalaxyQuotient.mk_mono hxy⟩
  have hfib_int : ∀ g : {g : GalaxyQuotient L // ⊥ < g}, Nonempty (φ.fiber g ≃o ℤ) := fun g ↦ by
    let eFib : φ.fiber g ≃o g.1.Fiber :=
      ⟨⟨fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩,
        fun y ↦ ⟨⟨y.1, fun hy ↦ ne_of_gt g.2 (y.2.symm.trans hy)⟩, Subtype.ext y.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    refine ⟨eFib.trans (Classical.choice ((nonempty_fiber_orderIso_int_iff g.1).mpr ⟨?_, ?_⟩))⟩
    · rintro ⟨m, hm⟩
      have hm_bot : m.1 = ⊥ := (GalaxyQuotient.isMin_fiber_iff.mp hm).eq_bot
      have hgt : ⊥ < g.1 := g.2
      rw [← m.2, hm_bot, ← GalaxyQuotient.bot_eq] at hgt; exact lt_irrefl ⊥ hgt
    · rintro ⟨M, hM⟩; exact absurd (GalaxyQuotient.isMax_fiber_iff.mp hM) (not_isMax M.1)
  let eHc := ((OrderHom.fiberSigmaOrderIso φ).trans
    (OrderIso.sigmaLexCongr (OrderIso.refl _) (fun g ↦ Classical.choice (hfib_int g)))).trans
    (OrderIso.sigmaLexProdLex _ ℤ)
  exact ⟨(PaperLib.IsLowerSet.sumLexComplOrderIso hH_lower).trans
    (OrderIso.sumLexCongr (eH.trans (Classical.choice hbot_nat)) eHc)⟩

end Reconstruction

section LexProducts

section SuccPredStructures

/-- Dependent lexicographic successor order on `Σₗ q : Q, B q` with bottom-bounded fibers. -/
@[instance_reducible]
noncomputable def sigmaLexSuccOrder (Q : Type u) (B : Q → Type v) [LinearOrder Q] [SuccOrder Q]
    [∀ q, LinearOrder (B q)] [∀ q, OrderBot (B q)] [∀ q, SuccOrder (B q)] :
    SuccOrder (Σₗ q : Q, B q) := by
  classical
  let step : (Σₗ q : Q, B q) → (Σₗ q : Q, B q) := Lex.rec fun ⟨q, b⟩ ↦
    if IsMax b then if IsMax q then toLex ⟨q, b⟩ else toLex ⟨Order.succ q, ⊥⟩
    else toLex ⟨q, Order.succ b⟩
  have hstep : ∀ (q : Q) (b : B q), step (toLex ⟨q, b⟩) =
      if IsMax b then if IsMax q then toLex ⟨q, b⟩ else toLex ⟨Order.succ q, ⊥⟩
      else toLex ⟨q, Order.succ b⟩ := fun _ _ ↦ rfl
  refine SuccOrder.ofCore step ?_ ?_
  · intro p hp r
    induction p using Lex.rec with | _ p => induction r using Lex.rec with | _ r =>
      rcases p with ⟨q, b⟩; rcases r with ⟨q', b'⟩; rw [hstep]
      by_cases hb : IsMax b
      · have hq : ¬ IsMax q := fun hq ↦ hp fun s hs ↦ by
          induction s using Lex.rec with | _ s =>
            rcases s with ⟨q₂, b₂⟩; cases hs with
            | left _ _ hlt => exact absurd (hq hlt.le) hlt.not_ge
            | right _ _ hbb₂ => exact Sigma.Lex.right _ _ (hb hbb₂)
        simp only [hb, hq, ↓reduceIte]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · cases h with
          | left _ _ hqq' =>
            rcases eq_or_lt_of_le (Order.succ_le_of_lt hqq') with rfl | hlt <;>
              [exact Sigma.Lex.right _ _ bot_le; exact Sigma.Lex.left _ _ hlt]
          | right _ _ hbb' => exact absurd hbb' hb.not_lt
        · cases h with
          | left _ _ hsq => exact Sigma.Lex.left _ _ ((Order.lt_succ_of_not_isMax hq).trans hsq)
          | right _ _ _ => exact Sigma.Lex.left _ _ (Order.lt_succ_of_not_isMax hq)
      · simp only [hb, ↓reduceIte]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · cases h with
          | left _ _ h => exact Sigma.Lex.left _ _ h
          | right _ _ h => exact Sigma.Lex.right _ _ (Order.succ_le_of_lt h)
        · cases h with
          | left _ _ h => exact Sigma.Lex.left _ _ h
          | right _ _ h => exact Sigma.Lex.right _ _ ((Order.lt_succ_of_not_isMax hb).trans_le h)
  · intro p hp; induction p using Lex.rec with | _ p =>
      rcases p with ⟨q, b⟩; rw [hstep]
      have hq : IsMax q := fun q' hqq' ↦ by_contra fun hnot ↦ by
        have hlt := lt_of_le_not_ge hqq' hnot
        cases hp (Sigma.Lex.left b (⊥ : B q') hlt) with
        | left _ _ hlt' => exact lt_asymm hlt hlt' | right _ _ _ => exact hlt.ne rfl
      have hb : IsMax b := fun b' hbb' ↦ by
        cases hp (Sigma.Lex.right b b' hbb') with
        | left _ _ hlt => exact (lt_irrefl q hlt).elim | right _ _ hle => exact hle
      simp only [hb, hq, ↓reduceIte]

/-- Dependent lexicographic predecessor order on `Σₗ q : Q, B q` with top-bounded fibers. -/
@[instance_reducible]
noncomputable def sigmaLexPredOrder (Q : Type u) (B : Q → Type v) [LinearOrder Q] [PredOrder Q]
    [∀ q, LinearOrder (B q)] [∀ q, OrderTop (B q)] [∀ q, PredOrder (B q)] :
    PredOrder (Σₗ q : Q, B q) := by
  classical
  let step : (Σₗ q : Q, B q) → (Σₗ q : Q, B q) := Lex.rec fun ⟨q, b⟩ ↦
    if IsMin b then if IsMin q then toLex ⟨q, b⟩ else toLex ⟨Order.pred q, ⊤⟩
    else toLex ⟨q, Order.pred b⟩
  have hstep : ∀ (q : Q) (b : B q), step (toLex ⟨q, b⟩) =
      if IsMin b then if IsMin q then toLex ⟨q, b⟩ else toLex ⟨Order.pred q, ⊤⟩
      else toLex ⟨q, Order.pred b⟩ := fun _ _ ↦ rfl
  refine PredOrder.ofCore step ?_ ?_
  · intro p hp r
    induction p using Lex.rec with | _ p => induction r using Lex.rec with | _ r =>
      rcases p with ⟨q, b⟩; rcases r with ⟨q', b'⟩; rw [hstep]
      by_cases hb : IsMin b
      · have hq : ¬ IsMin q := fun hq ↦ hp fun s hs ↦ by
          induction s using Lex.rec with | _ s =>
            rcases s with ⟨q₂, b₂⟩; cases hs with
            | left _ _ hlt => exact absurd (hq hlt.le) hlt.not_ge
            | right _ _ hb₂b => exact Sigma.Lex.right _ _ (hb hb₂b)
        simp only [hb, hq, ↓reduceIte]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · cases h with
          | left _ _ hq'q =>
            rcases eq_or_lt_of_le (Order.le_pred_of_lt hq'q) with rfl | hlt <;>
              [exact Sigma.Lex.right _ _ le_top; exact Sigma.Lex.left _ _ hlt]
          | right _ _ hb'b => exact absurd hb'b hb.not_lt
        · cases h with
          | left _ _ hqp => exact Sigma.Lex.left _ _ (hqp.trans (Order.pred_lt_of_not_isMin hq))
          | right _ _ _ => exact Sigma.Lex.left _ _ (Order.pred_lt_of_not_isMin hq)
      · simp only [hb, ↓reduceIte]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · cases h with
          | left _ _ h => exact Sigma.Lex.left _ _ h
          | right _ _ h => exact Sigma.Lex.right _ _ (Order.le_pred_of_lt h)
        · cases h with
          | left _ _ h => exact Sigma.Lex.left _ _ h
          | right _ _ h => exact Sigma.Lex.right _ _ (h.trans_lt (Order.pred_lt_of_not_isMin hb))
  · intro p hp; induction p using Lex.rec with | _ p =>
      rcases p with ⟨q, b⟩; rw [hstep]
      have hq : IsMin q := fun q' hq'q ↦ by_contra fun hnot ↦ by
        have hlt := lt_of_le_not_ge hq'q hnot
        cases hp (Sigma.Lex.left (⊤ : B q') b hlt) with
        | left _ _ hlt' => exact lt_asymm hlt hlt' | right _ _ _ => exact hlt.ne rfl
      have hb : IsMin b := fun b' hb'b ↦ by
        cases hp (Sigma.Lex.right b' b hb'b) with
        | left _ _ hlt => exact (lt_irrefl q hlt).elim | right _ _ hle => exact hle
      simp only [hb, hq, ↓reduceIte]

/-- Lexicographic successor order on `Q ×ₗ B` when `B` has a least element. -/
@[instance_reducible]
noncomputable def prodLexSuccOrder (Q : Type u) (B : Type v) [LinearOrder Q] [SuccOrder Q]
    [LinearOrder B] [OrderBot B] [SuccOrder B] : SuccOrder (Q ×ₗ B) :=
  let _ := sigmaLexSuccOrder Q (fun _ ↦ B); SuccOrder.ofOrderIso (OrderIso.sigmaLexProdLex Q B)

/-- Lexicographic predecessor order on `Q ×ₗ B` when `B` has a greatest element. -/
@[instance_reducible]
noncomputable def prodLexPredOrder (Q : Type u) (B : Type v) [LinearOrder Q] [PredOrder Q]
    [LinearOrder B] [OrderTop B] [PredOrder B] : PredOrder (Q ×ₗ B) :=
  let _ := sigmaLexPredOrder Q (fun _ ↦ B); PredOrder.ofOrderIso (OrderIso.sigmaLexProdLex Q B)

/-- Lexicographic successor order on `Q ×ₗ B` when `B` has no maximal element. -/
@[instance_reducible]
def prodLexSuccOrderOfNoMax (Q : Type u) (B : Type v) [LinearOrder Q] [LinearOrder B]
    [SuccOrder B] [NoMaxOrder B] : SuccOrder (Q ×ₗ B) :=
  SuccOrder.ofCore (fun p ↦ toLex ((ofLex p).1, Order.succ (ofLex p).2))
    (fun {p} _ r ↦ by
      induction p using Lex.rec with | _ p => induction r using Lex.rec with | _ r =>
        rcases p with ⟨q, b⟩; rcases r with ⟨q', b'⟩
        simp only [ofLex_toLex, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_le_toLex,
          Order.succ_le_iff])
    (fun p hp ↦ by
      induction p using Lex.rec with | _ p =>
        rcases p with ⟨q, b⟩; refine absurd (not_isMax b) fun h ↦ h fun b' hb' ↦ ?_
        have hle : toLex (q, b) ≤ toLex (q, b') := Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, hb'⟩)
        rcases Prod.Lex.toLex_le_toLex.mp (hp hle) with hlt | ⟨_, hle'⟩ <;>
          [exact (lt_irrefl q hlt).elim; exact hle'])

/-- Lexicographic predecessor order on `Q ×ₗ B` when `B` has no minimal element. -/
@[instance_reducible]
def prodLexPredOrderOfNoMin (Q : Type u) (B : Type v) [LinearOrder Q] [LinearOrder B]
    [PredOrder B] [NoMinOrder B] : PredOrder (Q ×ₗ B) :=
  PredOrder.ofCore (fun p ↦ toLex ((ofLex p).1, Order.pred (ofLex p).2))
    (fun {p} _ r ↦ by
      induction p using Lex.rec with | _ p => induction r using Lex.rec with | _ r =>
        rcases p with ⟨q, b⟩; rcases r with ⟨q', b'⟩
        simp only [ofLex_toLex, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_le_toLex,
          Order.le_pred_iff])
    (fun p hp ↦ by
      induction p using Lex.rec with | _ p =>
        rcases p with ⟨q, b⟩; refine absurd (not_isMin b) fun h ↦ h fun b' hb' ↦ ?_
        have hle : toLex (q, b') ≤ toLex (q, b) := Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, hb'⟩)
        rcases Prod.Lex.toLex_le_toLex.mp (hp hle) with hlt | ⟨_, hle'⟩ <;>
          [exact (lt_irrefl q hlt).elim; exact hle'])

end SuccPredStructures

section SuccPredAPI

theorem isMax_prodLex_iff {Q : Type u} {B : Type v} [Preorder Q] [Preorder B]
    (q : Q) (b : B) : IsMax (toLex (q, b)) ↔ IsMax q ∧ IsMax b := by
  refine ⟨fun h ↦ ⟨fun q' hqq' ↦ by_contra fun hnot ↦ ?_, fun b' hbb' ↦ ?_⟩, ?_⟩
  · have hle : toLex (q, b) ≤ toLex (q', b) :=
      Prod.Lex.toLex_le_toLex.mpr (Or.inl (lt_of_le_not_ge hqq' hnot))
    rcases Prod.Lex.toLex_le_toLex.mp (h hle) with hlt | ⟨rfl, _⟩ <;>
      [exact hnot hlt.le; exact hnot le_rfl]
  · have hle : toLex (q, b) ≤ toLex (q, b') := Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, hbb'⟩)
    rcases Prod.Lex.toLex_le_toLex.mp (h hle) with hlt | ⟨_, hle'⟩ <;>
      [exact (lt_irrefl q hlt).elim; exact hle']
  · rintro ⟨hq, hb⟩ r hle; induction r using Lex.rec with | _ r =>
      rcases r with ⟨q', b'⟩; rcases Prod.Lex.toLex_le_toLex.mp hle with hlt | ⟨rfl, hbb'⟩
      · exact ((hq hlt.le).not_gt hlt).elim
      · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, hb hbb'⟩)

theorem isMin_prodLex_iff {Q : Type u} {B : Type v} [Preorder Q] [Preorder B]
    (q : Q) (b : B) : IsMin (toLex (q, b)) ↔ IsMin q ∧ IsMin b := by
  refine ⟨fun h ↦ ⟨fun q' hq'q ↦ by_contra fun hnot ↦ ?_, fun b' hb'b ↦ ?_⟩, ?_⟩
  · have hle : toLex (q', b) ≤ toLex (q, b) :=
      Prod.Lex.toLex_le_toLex.mpr (Or.inl (lt_of_le_not_ge hq'q hnot))
    rcases Prod.Lex.toLex_le_toLex.mp (h hle) with hlt | ⟨rfl, _⟩ <;>
      [exact hnot hlt.le; exact hnot le_rfl]
  · have hle : toLex (q, b') ≤ toLex (q, b) := Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, hb'b⟩)
    rcases Prod.Lex.toLex_le_toLex.mp (h hle) with hlt | ⟨_, hle'⟩ <;>
      [exact (lt_irrefl q hlt).elim; exact hle']
  · rintro ⟨hq, hb⟩ r hle; induction r using Lex.rec with | _ r =>
      rcases r with ⟨q', b'⟩; rcases Prod.Lex.toLex_le_toLex.mp hle with hlt | ⟨rfl, hb'b⟩
      · exact ((hq hlt.le).not_gt hlt).elim
      · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, hb hb'b⟩)

theorem isMax_sigmaLex_iff {Q : Type u} {B : Q → Type v} [Preorder Q] [∀ q, Preorder (B q)]
    [∀ q, Nonempty (B q)] (q : Q) (b : B q) :
    IsMax (toLex (⟨q, b⟩ : Σ i, B i)) ↔ IsMax q ∧ IsMax b := by
  refine ⟨fun h ↦ ⟨fun q' hqq' ↦ by_contra fun hnot ↦ ?_, fun b' hbb' ↦ ?_⟩, ?_⟩
  · obtain ⟨b'⟩ : Nonempty (B q') := inferInstance
    cases h (Sigma.Lex.left b b' (lt_of_le_not_ge hqq' hnot)) with
    | left _ _ hlt => exact hnot hlt.le | right _ _ _ => exact hnot le_rfl
  · cases h (Sigma.Lex.right b b' hbb') with
    | left _ _ hlt => exact (lt_irrefl q hlt).elim | right _ _ hle => exact hle
  · rintro ⟨hq, hb⟩ r hle; induction r using Lex.rec with | _ r =>
      rcases r with ⟨q', b'⟩; cases hle with
      | left _ _ hlt => exact ((hq hlt.le).not_gt hlt).elim
      | right _ _ hbb' => exact Sigma.Lex.right _ _ (hb hbb')

theorem isMin_sigmaLex_iff {Q : Type u} {B : Q → Type v} [Preorder Q] [∀ q, Preorder (B q)]
    [∀ q, Nonempty (B q)] (q : Q) (b : B q) :
    IsMin (toLex (⟨q, b⟩ : Σ i, B i)) ↔ IsMin q ∧ IsMin b := by
  refine ⟨fun h ↦ ⟨fun q' hq'q ↦ by_contra fun hnot ↦ ?_, fun b' hb'b ↦ ?_⟩, ?_⟩
  · obtain ⟨b'⟩ : Nonempty (B q') := inferInstance
    cases h (Sigma.Lex.left b' b (lt_of_le_not_ge hq'q hnot)) with
    | left _ _ hlt => exact hnot hlt.le | right _ _ _ => exact hnot le_rfl
  · cases h (Sigma.Lex.right b' b hb'b) with
    | left _ _ hlt => exact (lt_irrefl q hlt).elim | right _ _ hle => exact hle
  · rintro ⟨hq, hb⟩ r hle; induction r using Lex.rec with | _ r =>
      rcases r with ⟨q', b'⟩; cases hle with
      | left _ _ hlt => exact ((hq hlt.le).not_gt hlt).elim
      | right _ _ hb'b => exact Sigma.Lex.right _ _ (hb hb'b)

private theorem prodLex_succ_of_not_isMax {Q : Type u} {B : Type v} [LinearOrder Q] [LinearOrder B]
    [SuccOrder B] [SuccOrder (Q ×ₗ B)] (q : Q) {b : B} (hb : ¬ IsMax b) :
    Order.succ (toLex (q, b)) = toLex (q, Order.succ b) :=
  Order.succ_eq_of_covBy
    (Prod.Lex.toLex_covBy_toLex_iff.mpr (Or.inl ⟨rfl, Order.covBy_succ_of_not_isMax hb⟩))

private theorem prodLex_succ_of_isMax_of_not_isMax {Q : Type u} {B : Type v} [LinearOrder Q]
    [SuccOrder Q] [LinearOrder B] [OrderBot B] [SuccOrder (Q ×ₗ B)] {q : Q} (hq : ¬ IsMax q)
    {b : B} (hb : IsMax b) : Order.succ (toLex (q, b)) = toLex (Order.succ q, (⊥ : B)) :=
  Order.succ_eq_of_covBy
    (Prod.Lex.toLex_covBy_toLex_iff.mpr (Or.inr ⟨Order.covBy_succ_of_not_isMax hq, hb, isMin_bot⟩))

private theorem prodLex_succ_of_isMax {Q : Type u} {B : Type v} [LinearOrder Q] [SuccOrder Q]
    [LinearOrder B] [OrderBot B] [SuccOrder (Q ×ₗ B)] (q : Q) {b : B} (hb : IsMax b) :
    Order.succ (toLex (q, b)) =
      @ite _ (IsMax q) (Classical.propDecidable _) (toLex (q, b))
        (toLex (Order.succ q, (⊥ : B))) := by
  split_ifs with hq
  · exact Order.succ_eq_iff_isMax.mpr ((isMax_prodLex_iff q b).mpr ⟨hq, hb⟩)
  · exact prodLex_succ_of_isMax_of_not_isMax hq hb

theorem prodLex_covBy_iff_succ {Q : Type u} {B : Type v} [LinearOrder Q] [SuccOrder Q]
    [LinearOrder B] [OrderBot B] [SuccOrder B] {q₁ q₂ : Q} {b₁ b₂ : B} :
    toLex (q₁, b₁) ⋖ toLex (q₂, b₂) ↔
      (q₁ = q₂ ∧ ¬ IsMax b₁ ∧ b₂ = Order.succ b₁) ∨
      (¬ IsMax q₁ ∧ q₂ = Order.succ q₁ ∧ IsMax b₁ ∧ b₂ = (⊥ : B)) := by
  rw [Prod.Lex.toLex_covBy_toLex_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, hc⟩ | ⟨hc, hmax, hmin⟩) <;>
      [exact Or.inl ⟨rfl, hc.lt.not_isMax, (Order.succ_eq_of_covBy hc).symm⟩;
       exact Or.inr ⟨hc.lt.not_isMax, (Order.succ_eq_of_covBy hc).symm, hmax, hmin.eq_bot⟩]
  · rintro (⟨rfl, hb, rfl⟩ | ⟨hq, rfl, hmax, rfl⟩) <;>
      [exact Or.inl ⟨rfl, Order.covBy_succ_of_not_isMax hb⟩;
       exact Or.inr ⟨Order.covBy_succ_of_not_isMax hq, hmax, isMin_bot⟩]

theorem prodLex_covBy_iff_pred {Q : Type u} {B : Type v} [LinearOrder Q] [PredOrder Q]
    [LinearOrder B] [OrderTop B] [PredOrder B] {q₁ q₂ : Q} {b₁ b₂ : B} :
    toLex (q₁, b₁) ⋖ toLex (q₂, b₂) ↔
      (q₁ = q₂ ∧ ¬ IsMin b₂ ∧ b₁ = Order.pred b₂) ∨
      (¬ IsMin q₂ ∧ q₁ = Order.pred q₂ ∧ b₁ = (⊤ : B) ∧ IsMin b₂) := by
  rw [Prod.Lex.toLex_covBy_toLex_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, hc⟩ | ⟨hc, hmax, hmin⟩) <;>
      [exact Or.inl ⟨rfl, hc.lt.not_isMin, (Order.pred_eq_of_covBy hc).symm⟩;
       exact Or.inr ⟨hc.lt.not_isMin, (Order.pred_eq_of_covBy hc).symm, hmax.eq_top, hmin⟩]
  · rintro (⟨rfl, hb, rfl⟩ | ⟨hq, rfl, rfl, hmin⟩) <;>
      [exact Or.inl ⟨rfl, Order.pred_covBy_of_not_isMin hb⟩;
       exact Or.inr ⟨Order.pred_covBy_of_not_isMin hq, isMax_top, hmin⟩]

theorem sigmaLex_succ_of_not_isMax {Q : Type u} {B : Q → Type v} [LinearOrder Q] [SuccOrder Q]
    [∀ q, LinearOrder (B q)] [∀ q, OrderBot (B q)] [∀ q, SuccOrder (B q)]
    (q : Q) {b : B q} (hb : ¬ IsMax b) :
    @Order.succ (Σₗ q : Q, B q) _ (sigmaLexSuccOrder Q B) (toLex ⟨q, b⟩) =
      toLex ⟨q, Order.succ b⟩ := by
  let _ := sigmaLexSuccOrder Q B
  refine Order.succ_eq_of_covBy
    ⟨Sigma.Lex.right _ _ (Order.lt_succ_of_not_isMax hb), fun c hc₁ hc₂ ↦ ?_⟩
  induction c using Lex.rec with | _ c =>
    rcases c with ⟨q', b'⟩; cases hc₁ with
    | left _ _ hqq' => cases hc₂ <;> [exact (lt_asymm hqq' ‹_›).elim; exact (lt_irrefl q hqq').elim]
    | right _ _ hbb' => cases hc₂ with
      | left _ _ hqq' => exact (lt_irrefl q hqq').elim
      | right _ _ hb's => exact ((Order.covBy_succ_of_not_isMax hb).2 hbb' hb's).elim

theorem sigmaLex_succ_of_isMax_of_not_isMax {Q : Type u} {B : Q → Type v} [LinearOrder Q]
    [SuccOrder Q] [∀ q, LinearOrder (B q)] [∀ q, OrderBot (B q)] [∀ q, SuccOrder (B q)]
    {q : Q} (hq : ¬ IsMax q) {b : B q} (hb : IsMax b) :
    @Order.succ (Σₗ q : Q, B q) _ (sigmaLexSuccOrder Q B) (toLex ⟨q, b⟩) =
      toLex ⟨Order.succ q, (⊥ : B (Order.succ q))⟩ := by
  let _ := sigmaLexSuccOrder Q B
  refine Order.succ_eq_of_covBy
    ⟨Sigma.Lex.left _ _ (Order.lt_succ_of_not_isMax hq), fun c hc₁ hc₂ ↦ ?_⟩
  induction c using Lex.rec with | _ c =>
    rcases c with ⟨q', b'⟩; cases hc₁ with
    | left _ _ hqq' => cases hc₂ with
      | left _ _ hq's => exact ((Order.covBy_succ_of_not_isMax hq).2 hqq' hq's).elim
      | right _ _ hb'bot => exact not_lt_of_ge bot_le hb'bot
    | right _ _ hbb' => exact absurd hbb' hb.not_lt

theorem sigmaLex_pred_of_not_isMin {Q : Type u} {B : Q → Type v} [LinearOrder Q] [PredOrder Q]
    [∀ q, LinearOrder (B q)] [∀ q, OrderTop (B q)] [∀ q, PredOrder (B q)]
    (q : Q) {b : B q} (hb : ¬ IsMin b) :
    @Order.pred (Σₗ q : Q, B q) _ (sigmaLexPredOrder Q B) (toLex ⟨q, b⟩) =
      toLex ⟨q, Order.pred b⟩ := by
  let _ := sigmaLexPredOrder Q B
  refine Order.pred_eq_of_covBy
    ⟨Sigma.Lex.right _ _ (Order.pred_lt_of_not_isMin hb), fun c hc₁ hc₂ ↦ ?_⟩
  induction c using Lex.rec with | _ c =>
    rcases c with ⟨q', b'⟩; cases hc₂ with
    | left _ _ hq'q => cases hc₁ <;> [exact (lt_asymm hq'q ‹_›).elim; exact (lt_irrefl q hq'q).elim]
    | right _ _ hb'b => cases hc₁ with
      | left _ _ hqq' => exact (lt_irrefl q hqq').elim
      | right _ _ hpb' => exact ((Order.pred_covBy_of_not_isMin hb).2 hpb' hb'b).elim

theorem sigmaLex_pred_of_isMin_of_not_isMin {Q : Type u} {B : Q → Type v} [LinearOrder Q]
    [PredOrder Q] [∀ q, LinearOrder (B q)] [∀ q, OrderTop (B q)] [∀ q, PredOrder (B q)]
    {q : Q} (hq : ¬ IsMin q) {b : B q} (hb : IsMin b) :
    @Order.pred (Σₗ q : Q, B q) _ (sigmaLexPredOrder Q B) (toLex ⟨q, b⟩) =
      toLex ⟨Order.pred q, (⊤ : B (Order.pred q))⟩ := by
  let _ := sigmaLexPredOrder Q B
  refine Order.pred_eq_of_covBy
    ⟨Sigma.Lex.left _ _ (Order.pred_lt_of_not_isMin hq), fun c hc₁ hc₂ ↦ ?_⟩
  induction c using Lex.rec with | _ c =>
    rcases c with ⟨q', b'⟩; cases hc₂ with
    | left _ _ hq'q => cases hc₁ with
      | left _ _ hpq' => exact ((Order.pred_covBy_of_not_isMin hq).2 hpq' hq'q).elim
      | right _ _ htopb' => exact not_lt_of_ge le_top htopb'
    | right _ _ hb'b => exact absurd hb'b hb.not_lt

end SuccPredAPI

section QuotientCollapsing

private theorem sameGalaxy_prodLex_snd_succ_iterate {Q : Type u} {B : Type v}
    [LinearOrder Q] [LinearOrder B] [SuccOrder B] [SuccOrder (Q ×ₗ B)]
    (q : Q) (b : B) (k : ℕ) :
    sameGalaxy (Q ×ₗ B) (toLex (q, b)) (toLex (q, Order.succ^[k] b)) := by
  induction k with | zero => exact sameGalaxy_refl _ _ | succ k ih =>
    refine sameGalaxy_trans ih ?_; rw [Function.iterate_succ_apply']
    by_cases hmax : IsMax (Order.succ^[k] b)
    · rw [Order.succ_eq_iff_isMax.mpr hmax]
    · rw [← prodLex_succ_of_not_isMax q hmax]; exact sameGalaxy_succ (Q ×ₗ B) _

private theorem sameGalaxy_prodLex_same_fst {Q : Type u} {B : Type v}
    [LinearOrder Q] [LinearOrder B] [SuccOrder B] [IsSuccArchimedean B] [SuccOrder (Q ×ₗ B)]
    (q : Q) (b₁ b₂ : B) : sameGalaxy (Q ×ₗ B) (toLex (q, b₁)) (toLex (q, b₂)) := by
  rcases le_total b₁ b₂ with h | h
  · obtain ⟨k, rfl⟩ := exists_succ_iterate_of_le h; exact sameGalaxy_prodLex_snd_succ_iterate q b₁ k
  · obtain ⟨k, rfl⟩ := exists_succ_iterate_of_le h
    exact sameGalaxy_symm (sameGalaxy_prodLex_snd_succ_iterate q b₂ k)

private theorem sameGalaxy_prodLex_succ_fst {Q : Type u} {B : Type v}
    [LinearOrder Q] [SuccOrder Q] [LinearOrder B] [OrderBot B] [OrderTop B]
    [SuccOrder B] [IsSuccArchimedean B] [SuccOrder (Q ×ₗ B)] (q : Q) (b₁ b₂ : B) :
    sameGalaxy (Q ×ₗ B) (toLex (q, b₁)) (toLex (Order.succ q, b₂)) := by
  refine sameGalaxy_trans (sameGalaxy_prodLex_same_fst q b₁ (⊤ : B))
    (sameGalaxy_trans ?_ (sameGalaxy_prodLex_same_fst (Order.succ q) (⊥ : B) b₂))
  by_cases hq : IsMax q
  · rw [Order.succ_eq_iff_isMax.mpr hq]; exact sameGalaxy_prodLex_same_fst q (⊤ : B) (⊥ : B)
  · rw [← prodLex_succ_of_isMax_of_not_isMax hq isMax_top]
    exact sameGalaxy_succ (Q ×ₗ B) (toLex (q, (⊤ : B)))

private theorem prodLex_succ_iterate_fst_le {Q : Type u} {B : Type v}
    [LinearOrder Q] [SuccOrder Q] [LinearOrder B] [OrderBot B] [SuccOrder B]
    [SuccOrder (Q ×ₗ B)] (p : Q ×ₗ B) (k : ℕ) :
    (ofLex (Order.succ^[k] p)).1 ≤ Order.succ^[k] (ofLex p).1 := by
  induction k with | zero => exact le_rfl | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hstep : ∀ r : Q ×ₗ B, (ofLex (Order.succ r)).1 ≤ Order.succ (ofLex r).1 := fun r ↦ by
      induction r using Lex.rec with | _ r =>
        rcases r with ⟨q, b⟩; by_cases hb : IsMax b
        · rw [prodLex_succ_of_isMax q hb]; split_ifs <;> [exact Order.le_succ q; exact le_rfl]
        · rw [prodLex_succ_of_not_isMax q hb]; exact Order.le_succ q
    exact (hstep (Order.succ^[k] p)).trans (Order.succ_mono ih)

private theorem sameGalaxy_prodLex_of_le {Q : Type u} {B : Type v}
    [LinearOrder Q] [SuccOrder Q] [LinearOrder B] [OrderBot B] [OrderTop B]
    [SuccOrder B] [IsSuccArchimedean B] [SuccOrder (Q ×ₗ B)]
    {q₁ q₂ : Q} (hle : q₁ ≤ q₂) (hq : sameGalaxy Q q₁ q₂) (b₁ b₂ : B) :
    sameGalaxy (Q ×ₗ B) (toLex (q₁, b₁)) (toLex (q₂, b₂)) := by
  obtain ⟨k, rfl⟩ := (sameGalaxy_of_le_iff_exists_succ_iterate hle).mp hq; clear hle hq
  induction k generalizing b₂ with
  | zero => exact sameGalaxy_prodLex_same_fst q₁ b₁ b₂
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact sameGalaxy_trans (ih (⊥ : B)) (sameGalaxy_prodLex_succ_fst _ (⊥ : B) b₂)

theorem sameGalaxy_prodLex_iff {Q : Type u} {B : Type v}
    [LinearOrder Q] [SuccOrder Q] [LinearOrder B] [OrderBot B] [OrderTop B]
    [SuccOrder B] [IsSuccArchimedean B] [SuccOrder (Q ×ₗ B)] (q₁ q₂ : Q) (b₁ b₂ : B) :
    sameGalaxy (Q ×ₗ B) (toLex (q₁, b₁)) (toLex (q₂, b₂)) ↔ sameGalaxy Q q₁ q₂ := by
  refine ⟨fun ⟨k, h₁₂, h₂₁⟩ ↦
    ⟨k, (Prod.Lex.monotone_fst _ _ h₁₂).trans (prodLex_succ_iterate_fst_le _ k),
      (Prod.Lex.monotone_fst _ _ h₂₁).trans (prodLex_succ_iterate_fst_le _ k)⟩, fun hq ↦ ?_⟩
  rcases le_total q₁ q₂ with h | h
  · exact sameGalaxy_prodLex_of_le h hq b₁ b₂
  · exact sameGalaxy_symm (sameGalaxy_prodLex_of_le h (sameGalaxy_symm hq) b₂ b₁)

/-- Collapsing order isomorphism `GalaxyQuotient (Q ×ₗ B) ≃o GalaxyQuotient Q` when `B` is
archimedean and bounded. -/
noncomputable def galaxyQuotientProdLexOrderIso (Q : Type u) (B : Type v)
    [LinearOrder Q] [SuccOrder Q] [LinearOrder B] [OrderBot B] [OrderTop B]
    [SuccOrder B] [IsSuccArchimedean B] [SuccOrder (Q ×ₗ B)] :
    GalaxyQuotient (Q ×ₗ B) ≃o GalaxyQuotient Q :=
  (sameGalaxyCondensation (Q ×ₗ B)).quotientOrderIsoOfSurjective
    ⟨fun p ↦ GalaxyQuotient.mk (ofLex p).1,
      fun _ _ h ↦ GalaxyQuotient.mk_mono (Prod.Lex.monotone_fst _ _ h)⟩
    (fun g ↦ let ⟨q, hq⟩ := GalaxyQuotient.surjective_mk Q g; ⟨toLex (q, (⊥ : B)), hq⟩)
    (fun p₁ p₂ ↦ by
      induction p₁ using Lex.rec with | _ p₁ => induction p₂ using Lex.rec with | _ p₂ =>
        rcases p₁ with ⟨q₁, b₁⟩; rcases p₂ with ⟨q₂, b₂⟩
        change sameGalaxy (Q ×ₗ B) (toLex (q₁, b₁)) (toLex (q₂, b₂)) ↔
          GalaxyQuotient.mk q₁ = GalaxyQuotient.mk q₂
        rw [GalaxyQuotient.mk_eq_mk_iff]; exact sameGalaxy_prodLex_iff q₁ q₂ b₁ b₂)

@[simp]
theorem galaxyQuotientProdLexOrderIso_apply {Q : Type u} {B : Type v}
    [LinearOrder Q] [SuccOrder Q] [LinearOrder B] [OrderBot B] [OrderTop B]
    [SuccOrder B] [IsSuccArchimedean B] [SuccOrder (Q ×ₗ B)] (q : Q) (b : B) :
    galaxyQuotientProdLexOrderIso Q B (GalaxyQuotient.mk (toLex (q, b))) = GalaxyQuotient.mk q :=
  (sameGalaxyCondensation (Q ×ₗ B)).quotientOrderIsoOfSurjective_mk _ _ _ (toLex (q, b))

@[simp]
theorem galaxyQuotientProdLexOrderIso_symm_apply {Q : Type u} {B : Type v}
    [LinearOrder Q] [SuccOrder Q] [LinearOrder B] [OrderBot B] [OrderTop B]
    [SuccOrder B] [IsSuccArchimedean B] [SuccOrder (Q ×ₗ B)] (q : Q) :
    (galaxyQuotientProdLexOrderIso Q B).symm (GalaxyQuotient.mk q) =
      GalaxyQuotient.mk (toLex (q, (⊥ : B))) := by
  apply (galaxyQuotientProdLexOrderIso Q B).injective
  rw [OrderIso.apply_symm_apply, galaxyQuotientProdLexOrderIso_apply]

end QuotientCollapsing

end LexProducts

section Witnesses

/-- Local computable successor structure on `Bool` for finite product witnesses. -/
@[instance_reducible]
def boolSuccOrder : SuccOrder Bool :=
  SuccOrder.ofCore (fun _ ↦ true) (fun {a} ha b ↦ by cases a <;> cases b <;> simp at ha ⊢)
    (fun a _ ↦ by cases a <;> simp_all)

/-- Local computable predecessor structure on `Bool` for finite product witnesses. -/
@[instance_reducible]
def boolPredOrder : PredOrder Bool :=
  PredOrder.ofCore (fun _ ↦ false) (fun {a} ha b ↦ by cases a <;> cases b <;> simp at ha ⊢)
    (fun a _ ↦ by cases a <;> simp_all)

private theorem sameGalaxy_of_arch {L : Type*} [LinearOrder L] [SuccOrder L]
    [IsSuccArchimedean L] (x y : L) : sameGalaxy L x y := by
  rcases le_total x y with h | h
  · obtain ⟨k, rfl⟩ := exists_succ_iterate_of_le h; exact sameGalaxy_succ_iterate L x k
  · obtain ⟨k, rfl⟩ := exists_succ_iterate_of_le h
    exact sameGalaxy_symm (sameGalaxy_succ_iterate L y k)

/-- `ℤ` consists of a single discrete galaxy isomorphic to `ℤ`. -/
private theorem witness_int :
    Nonempty (GalaxyQuotient ℤ ≃o PUnit.{u + 1}) ∧
      ∀ g : GalaxyQuotient ℤ, Nonempty (g.Fiber ≃o ℤ) :=
  ⟨(sameGalaxyCondensation ℤ).nonempty_quotient_orderIso_punit_iff.mpr ⟨⟨0⟩, sameGalaxy_of_arch⟩,
   fun g ↦ (nonempty_fiber_orderIso_int_iff g).mpr
    ⟨fun ⟨m, hm⟩ ↦ absurd (GalaxyQuotient.isMin_fiber_iff.mp hm) (not_isMin m.1),
     fun ⟨M, hM⟩ ↦ absurd (GalaxyQuotient.isMax_fiber_iff.mp hM) (not_isMax M.1)⟩⟩

/-- `Fin 2 ×ₗ ℤ` splits into two `ℤ`-galaxies. -/
private theorem witness_finTwoProdLexInt :
    let _ := prodLexSuccOrderOfNoMax (Fin 2) ℤ; let _ := prodLexPredOrderOfNoMin (Fin 2) ℤ
    Nonempty (GalaxyQuotient (Fin 2 ×ₗ ℤ) ≃o Fin 2) ∧
      ∀ g : GalaxyQuotient (Fin 2 ×ₗ ℤ), Nonempty (g.Fiber ≃o ℤ) := by
  let _ := prodLexSuccOrderOfNoMax (Fin 2) ℤ; let _ := prodLexPredOrderOfNoMin (Fin 2) ℤ
  have hsucc : ∀ (i : Fin 2) (z : ℤ) (k : ℕ),
      Order.succ^[k] (toLex (i, z)) = toLex (i, Order.succ^[k] z) := fun i z k ↦ by
    induction k with | zero => rfl | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
  have hrel : ∀ p₁ p₂ : Fin 2 ×ₗ ℤ,
      sameGalaxy (Fin 2 ×ₗ ℤ) p₁ p₂ ↔ (ofLex p₁).1 = (ofLex p₂).1 := fun p₁ p₂ ↦ by
    induction p₁ using Lex.rec with | _ p₁ => induction p₂ using Lex.rec with | _ p₂ =>
      rcases p₁ with ⟨i₁, z₁⟩; rcases p₂ with ⟨i₂, z₂⟩; simp only [ofLex_toLex]; constructor
      · rintro ⟨k, h₁₂, h₂₁⟩; rw [hsucc] at h₁₂ h₂₁
        exact le_antisymm (Prod.Lex.monotone_fst _ _ h₁₂) (Prod.Lex.monotone_fst _ _ h₂₁)
      · rintro rfl; obtain ⟨k, h₁₂, h₂₁⟩ := sameGalaxy_of_arch z₁ z₂
        exact ⟨k, by rw [hsucc]; exact Prod.Lex.toLex_mono ⟨le_rfl, h₁₂⟩,
          by rw [hsucc]; exact Prod.Lex.toLex_mono ⟨le_rfl, h₂₁⟩⟩
  refine ⟨⟨(sameGalaxyCondensation (Fin 2 ×ₗ ℤ)).quotientOrderIsoOfSurjective
    ⟨fun p ↦ (ofLex p).1, fun _ _ h ↦ Prod.Lex.monotone_fst _ _ h⟩
    (fun i ↦ ⟨toLex (i, 0), rfl⟩) hrel⟩, fun g ↦ (nonempty_fiber_orderIso_int_iff g).mpr ⟨?_, ?_⟩⟩
  · rintro ⟨⟨m, _⟩, hm⟩; induction m using Lex.rec with | _ m =>
      rcases m with ⟨i, z⟩
      have hlt : toLex (i, z - 1) < toLex (i, z) :=
        Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Int.sub_one_lt_of_le (le_refl z)⟩)
      exact (GalaxyQuotient.isMin_fiber_iff.mp hm).not_lt hlt
  · rintro ⟨⟨M, _⟩, hM⟩; induction M using Lex.rec with | _ M =>
      rcases M with ⟨i, z⟩
      have hlt : toLex (i, z) < toLex (i, z + 1) :=
        Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Int.lt_add_one_iff.mpr (le_refl z)⟩)
      exact (GalaxyQuotient.isMax_fiber_iff.mp hM).not_lt hlt

/-- `ℕ ⊕ₗ ℕᵒᵈ` splits into two galaxies: `ℕ` at the bottom and `ℕᵒᵈ` at the top. -/
private theorem witness_natSumLexNatDual :
    Nonempty (GalaxyQuotient (ℕ ⊕ₗ ℕᵒᵈ) ≃o Fin 2) ∧
      Nonempty ((⊥ : GalaxyQuotient (ℕ ⊕ₗ ℕᵒᵈ)).Fiber ≃o ℕ) ∧
      Nonempty ((⊤ : GalaxyQuotient (ℕ ⊕ₗ ℕᵒᵈ)).Fiber ≃o ℕᵒᵈ) := by
  let proj : (ℕ ⊕ₗ ℕᵒᵈ) →o Fin 2 :=
    ⟨fun x ↦ match ofLex x with | Sum.inl _ => 0 | Sum.inr _ => 1, fun x y h ↦ by
      induction x using Lex.rec with | _ x => induction y using Lex.rec with | _ y =>
        rcases x with a | a <;> rcases y with b | b <;>
          first | exact le_rfl | exact Fin.zero_le 1 | exact (Sum.Lex.not_inr_le_inl h).elim⟩
  have hsucc_inl : ∀ (a k : ℕ),
      Order.succ^[k] (toLex (Sum.inl a : ℕ ⊕ ℕᵒᵈ)) = toLex (Sum.inl (Order.succ^[k] a)) :=
    fun a k ↦ by induction k with | zero => rfl | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Sum.Lex.succ_inl]
  have hsucc_inr : ∀ (a : ℕᵒᵈ) (k : ℕ),
      Order.succ^[k] (toLex (Sum.inr a : ℕ ⊕ ℕᵒᵈ)) = toLex (Sum.inr (Order.succ^[k] a)) :=
    fun a k ↦ by induction k with | zero => rfl | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Sum.Lex.succ_inr]
  have hrel : ∀ x y : ℕ ⊕ₗ ℕᵒᵈ, sameGalaxy (ℕ ⊕ₗ ℕᵒᵈ) x y ↔ proj x = proj y := fun x y ↦ by
    induction x using Lex.rec with | _ x => induction y using Lex.rec with | _ y =>
      rcases x with a | a <;> rcases y with b | b
      · obtain ⟨k, h₁, h₂⟩ := sameGalaxy_of_arch a b
        exact iff_of_true ⟨k, by rw [hsucc_inl, Sum.Lex.inl_le_inl_iff]; exact h₁,
          by rw [hsucc_inl, Sum.Lex.inl_le_inl_iff]; exact h₂⟩ rfl
      · exact ⟨fun ⟨_, _, h₂⟩ ↦ by rw [hsucc_inl] at h₂; exact (Sum.Lex.not_inr_le_inl h₂).elim,
          fun h ↦ by have : (0 : Fin 2) = 1 := h; exact absurd this (by decide)⟩
      · exact ⟨fun ⟨_, h₁, _⟩ ↦ by rw [hsucc_inl] at h₁; exact (Sum.Lex.not_inr_le_inl h₁).elim,
          fun h ↦ by have : (1 : Fin 2) = 0 := h; exact absurd this (by decide)⟩
      · obtain ⟨k, h₁, h₂⟩ := sameGalaxy_of_arch a b
        exact iff_of_true ⟨k, by rw [hsucc_inr, Sum.Lex.inr_le_inr_iff]; exact h₁,
          by rw [hsucc_inr, Sum.Lex.inr_le_inr_iff]; exact h₂⟩ rfl
  have hsurj : Function.Surjective proj := fun i ↦ by
    fin_cases i
    · exact ⟨toLex (Sum.inl 0), rfl⟩
    · exact ⟨toLex (Sum.inr (OrderDual.toDual 0)), rfl⟩
  refine ⟨⟨(sameGalaxyCondensation (ℕ ⊕ₗ ℕᵒᵈ)).quotientOrderIsoOfSurjective proj hsurj hrel⟩,
      ?_, ?_⟩
  · refine (nonempty_fiber_orderIso_nat_iff (⊥ : GalaxyQuotient (ℕ ⊕ₗ ℕᵒᵈ))).mpr
      ⟨⟨⟨⊥, GalaxyQuotient.bot_eq.symm⟩, GalaxyQuotient.isMin_fiber_iff.mpr isMin_bot⟩, ?_⟩
    rintro ⟨⟨x, hx⟩, hM⟩; have hxmax := GalaxyQuotient.isMax_fiber_iff.mp hM
    induction x using Lex.rec with | _ x =>
      rcases x with a | a
      · exact hxmax.not_lt (Sum.Lex.inl_lt_inl_iff.mpr (Nat.lt_succ_self a))
      · have heq := (hrel _ _).mp (GalaxyQuotient.mk_eq_mk_iff.mp (hx.trans GalaxyQuotient.bot_eq))
        rw [← Sum.Lex.inl_bot] at heq
        have h01 : (1 : Fin 2) = 0 := heq; exact absurd h01 (by decide)
  · refine (nonempty_fiber_orderIso_natDual_iff (⊤ : GalaxyQuotient (ℕ ⊕ₗ ℕᵒᵈ))).mpr
      ⟨?_, ⟨⟨⊤, GalaxyQuotient.top_eq.symm⟩, GalaxyQuotient.isMax_fiber_iff.mpr isMax_top⟩⟩
    rintro ⟨⟨x, hx⟩, hm⟩; have hxmin := GalaxyQuotient.isMin_fiber_iff.mp hm
    induction x using Lex.rec with | _ x =>
      rcases x with a | a
      · have heq := (hrel _ _).mp (GalaxyQuotient.mk_eq_mk_iff.mp (hx.trans GalaxyQuotient.top_eq))
        rw [← Sum.Lex.inr_top] at heq
        have h01 : (0 : Fin 2) = 1 := heq; exact absurd h01 (by decide)
      · exact hxmin.not_lt (Sum.Lex.inr_lt_inr_iff.mpr
          (OrderDual.toDual_lt_toDual.mpr (Nat.lt_succ_self (OrderDual.ofDual a))))

/-- `Fin 3 ×ₗ Bool` collapses to a single finite galaxy order-isomorphic to `Fin 6`. -/
private theorem witness_finThreeProdLexBool :
    let _ := boolSuccOrder; let _ := boolPredOrder
    let _ := prodLexSuccOrder (Fin 3) Bool; let _ := prodLexPredOrder (Fin 3) Bool
    Nonempty (GalaxyQuotient (Fin 3 ×ₗ Bool) ≃o PUnit.{u + 1}) ∧
      Nonempty ((Fin 3 ×ₗ Bool) ≃o Fin 6) ∧
      ∀ g : GalaxyQuotient (Fin 3 ×ₗ Bool), Nonempty (g.Fiber ≃o Fin 6) := by
  let _ := boolSuccOrder; let _ := boolPredOrder
  let _ := prodLexSuccOrder (Fin 3) Bool; let _ := prodLexPredOrder (Fin 3) Bool
  have _ : IsSuccArchimedean Bool := ⟨fun {a b} hab ↦ by
    cases a <;> cases b <;>
      [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact absurd hab (by decide); exact ⟨0, rfl⟩]⟩
  have hsub : ∀ p₁ p₂ : Fin 3 ×ₗ Bool, sameGalaxy (Fin 3 ×ₗ Bool) p₁ p₂ := fun p₁ p₂ ↦ by
    induction p₁ using Lex.rec with | _ p₁ => induction p₂ using Lex.rec with | _ p₂ =>
      rcases p₁ with ⟨q₁, b₁⟩; rcases p₂ with ⟨q₂, b₂⟩
      exact (sameGalaxy_prodLex_iff q₁ q₂ b₁ b₂).mpr (sameGalaxy_of_arch q₁ q₂)
  let eSix : (Fin 3 ×ₗ Bool) ≃o Fin 6 :=
    { toFun := fun p ↦ ⟨2 * (ofLex p).1.1 + if (ofLex p).2 then 1 else 0, by
        cases (ofLex p).2 <;> have h := (ofLex p).1.2 <;> lia⟩
      invFun := fun i ↦ toLex (⟨i.1 / 2, by have h := i.2; lia⟩, decide (i.1 % 2 = 1))
      left_inv := fun p ↦ by
        induction p using Lex.rec with | _ p =>
          rcases p with ⟨q, b⟩; fin_cases q <;> cases b <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := by
        intro p₁ p₂
        induction p₁ using Lex.rec with | _ p₁ => induction p₂ using Lex.rec with | _ p₂ =>
          rcases p₁ with ⟨q₁, b₁⟩; rcases p₂ with ⟨q₂, b₂⟩
          fin_cases q₁ <;> cases b₁ <;> fin_cases q₂ <;> cases b₂ <;> decide }
  refine ⟨(sameGalaxyCondensation (Fin 3 ×ₗ Bool)).nonempty_quotient_orderIso_punit_iff.mpr
      ⟨⟨toLex (0, false)⟩, hsub⟩, ⟨eSix⟩, fun g ↦ ?_⟩
  obtain ⟨p₀, rfl⟩ := GalaxyQuotient.surjective_mk (Fin 3 ×ₗ Bool) g
  let eFib : (GalaxyQuotient.mk p₀).Fiber ≃o (Fin 3 ×ₗ Bool) :=
    ⟨⟨Subtype.val, fun p ↦ ⟨p, GalaxyQuotient.mk_eq_mk_iff.mpr (hsub p p₀)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  exact ⟨eFib.trans eSix⟩

/-- `Fin 2 ×ₗ ℕ` admits a `SuccOrder` (since `ℕ` has a bottom element) but no `PredOrder`. -/
theorem isEmpty_predOrder_finTwoProdLexNat :
    Nonempty (SuccOrder (Fin 2 ×ₗ ℕ)) ∧ IsEmpty (PredOrder (Fin 2 ×ₗ ℕ)) := by
  refine ⟨⟨prodLexSuccOrder (Fin 2) ℕ⟩, ⟨fun _ ↦ ?_⟩⟩
  have hlt0 : toLex ((0 : Fin 2), (0 : ℕ)) < toLex ((1 : Fin 2), (0 : ℕ)) :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl Fin.zero_lt_one)
  have hlt := Order.pred_lt_of_not_isMin fun h ↦ h.not_lt hlt0
  generalize hp : Order.pred (toLex ((1 : Fin 2), (0 : ℕ))) = p at hlt
  induction p using Lex.rec with | _ p =>
    rcases p with ⟨i, n⟩
    have hi : i = 0 := by
      rcases Prod.Lex.toLex_lt_toLex.mp hlt with h | ⟨rfl, hn⟩
      · exact Fin.ext (by have := Fin.lt_def.mp h; lia)
      · exact absurd hn (Nat.not_lt_zero n)
    subst hi
    have hq : toLex ((0 : Fin 2), n + 1) < toLex ((1 : Fin 2), (0 : ℕ)) :=
      Prod.Lex.toLex_lt_toLex.mpr (Or.inl Fin.zero_lt_one)
    rcases Prod.Lex.toLex_le_toLex.mp (hp ▸ Order.le_pred_of_lt hq) with h | ⟨_, hn⟩ <;>
      [exact lt_irrefl (0 : Fin 2) h; exact Nat.not_succ_le_self n hn]

/-- `Fin 2 ×ₗ ℕᵒᵈ` admits a `PredOrder` (since `ℕᵒᵈ` has a top element) but no `SuccOrder`. -/
theorem isEmpty_succOrder_finTwoProdLexNatDual :
    Nonempty (PredOrder (Fin 2 ×ₗ ℕᵒᵈ)) ∧ IsEmpty (SuccOrder (Fin 2 ×ₗ ℕᵒᵈ)) := by
  refine ⟨⟨prodLexPredOrder (Fin 2) ℕᵒᵈ⟩, ⟨fun _ ↦ ?_⟩⟩
  have hlt0 : toLex ((0 : Fin 2), OrderDual.toDual (0 : ℕ)) <
      toLex ((1 : Fin 2), OrderDual.toDual (0 : ℕ)) :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl Fin.zero_lt_one)
  have hlt := Order.lt_succ_of_not_isMax fun h ↦ h.not_lt hlt0
  generalize hs : Order.succ (toLex ((0 : Fin 2), OrderDual.toDual (0 : ℕ))) = s at hlt
  induction s using Lex.rec with | _ s =>
    rcases s with ⟨i, d⟩
    have hi : i = 1 := by
      rcases Prod.Lex.toLex_lt_toLex.mp hlt with h | ⟨rfl, hd⟩
      · exact Fin.ext (by have := i.2; have := Fin.lt_def.mp h; lia)
      · exact absurd hd (by change ¬ (OrderDual.ofDual d < (0 : ℕ)); exact Nat.not_lt_zero _)
    subst hi
    have hq : toLex ((0 : Fin 2), OrderDual.toDual (0 : ℕ)) <
        toLex ((1 : Fin 2), OrderDual.toDual (OrderDual.ofDual d + 1)) :=
      Prod.Lex.toLex_lt_toLex.mpr (Or.inl Fin.zero_lt_one)
    rcases Prod.Lex.toLex_le_toLex.mp (hs ▸ Order.succ_le_of_lt hq) with h | ⟨_, hd⟩
    · exact lt_irrefl (1 : Fin 2) h
    · have h' : OrderDual.ofDual d + 1 ≤ OrderDual.ofDual d := hd; lia

end Witnesses

end PaperLib.Order.GalaxyHigmanBourbakiWitt
