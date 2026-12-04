module

public import PaperLib.Order.LinearOrder.Condensation.Basic
public import Mathlib.Order.Prod.Lex.Basic

import PaperLib.Order.Hom.SigmaLex
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.TFAE
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.Lex
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.SuccPred.Fin
import Mathlib.Order.SuccPred.Int
import Mathlib.Order.SuccPred.Limit
import Mathlib.Order.SuccPred.LinearLocallyFinite
import Mathlib.Order.SuccPred.Nat
import Mathlib.Order.WellFounded
import Mathlib.Tactic.TFAE
import TauCeti.Order.SuccPred.Basic
import TauCeti.Order.SuccPred.IntermediateValue
import TauCeti.Order.SuccPred.Iterate

/-!
# Discrete Successor-Predecessor Linear Orders, Galois Adjunction Calculus,
  Galaxy Condensation, and Discrete Crossing

This module develops a unified theory of discrete linear orders (`SuccOrder` and `PredOrder`
structures on linear orders), exact Galois adjunction cover-splitting calculus, finite-step
galaxy condensation and order-type classification, signed step distance cocycles, and discrete
intermediate-value, fixed-point, and crossing theorems under standard Lean axioms.

## Main declarations

- `PaperLib.Order.FerrersEtaAlphaSucc.IsDiscreteLinearOrder`,
  `PaperLib.Order.FerrersEtaAlphaSucc.isDiscreteLinearOrder_iff_nonempty_succPred`,
  `PaperLib.Order.FerrersEtaAlphaSucc.discreteLinearOrder_covBy_iff_succEq`,
  `PaperLib.Order.FerrersEtaAlphaSucc.discreteLinearOrder_covBy_iff_predEq`,
  `PaperLib.Order.FerrersEtaAlphaSucc.discreteLinearOrder_Ioo_eq_empty_iff_le_succ`,
  `PaperLib.Order.FerrersEtaAlphaSucc.int_isDiscreteLinearOrder`,
  `PaperLib.Order.FerrersEtaAlphaSucc.nat_isDiscreteLinearOrder`,
  `PaperLib.Order.FerrersEtaAlphaSucc.not_rat_isDiscreteLinearOrder`
- `PaperLib.Order.FerrersEtaAlphaSucc.succPred_galoisConnection_coverSplit`,
  `PaperLib.Order.FerrersEtaAlphaSucc.succPred_galoisConnection_coverSplit_dual`,
  `PaperLib.Order.FerrersEtaAlphaSucc.galoisConnection_upper_eq_iff_coverSplit`,
  `PaperLib.Order.FerrersEtaAlphaSucc.galoisConnection_lower_eq_iff_coverSplit`,
  `PaperLib.Order.FerrersEtaAlphaSucc.galoisInsertion_left_right_eq_iff_strictMono`,
  `PaperLib.Order.FerrersEtaAlphaSucc.galoisInsertion_strictMono_iff_pred_lt`,
  `PaperLib.Order.FerrersEtaAlphaSucc.galoisCoinsertion_right_left_eq_iff_strictMono`,
  `PaperLib.Order.FerrersEtaAlphaSucc.galoisCoinsertion_strictMono_iff_lt_succ`,
  `PaperLib.Order.FerrersEtaAlphaSucc.int_mul_ediv_galoisConnection`,
  `PaperLib.Order.FerrersEtaAlphaSucc.intMulEdivGaloisCoinsertion`,
  `PaperLib.Order.FerrersEtaAlphaSucc.int_ediv_eq_iff_coverSplit`,
  `PaperLib.Order.FerrersEtaAlphaSucc.int_ceilDiv_mul_galoisConnection`,
  `PaperLib.Order.FerrersEtaAlphaSucc.intCeilDivMulGaloisInsertion`,
  `PaperLib.Order.FerrersEtaAlphaSucc.int_ceilDiv_eq_iff_coverSplit`
- `PaperLib.Order.FerrersEtaAlphaSucc.GalaxyRel`,
  `PaperLib.Order.FerrersEtaAlphaSucc.galaxySetoid`,
  `PaperLib.Order.FerrersEtaAlphaSucc.galaxyCondensation`,
  `PaperLib.Order.FerrersEtaAlphaSucc.GalaxyQuotient`,
  `PaperLib.Order.FerrersEtaAlphaSucc.galaxyRel_iff_pred`,
  `PaperLib.Order.FerrersEtaAlphaSucc.galaxyClass_orderIso_classification`,
  `PaperLib.Order.FerrersEtaAlphaSucc.orderIso_galaxyQuotient_prodLex_int`,
  `PaperLib.Order.FerrersEtaAlphaSucc.orderIso_nat_or_nat_sumLex_prodLex_int`,
  `PaperLib.Order.FerrersEtaAlphaSucc.orderIso_natDual_or_prodLex_int_sumLex_natDual`,
  `PaperLib.Order.FerrersEtaAlphaSucc.orderIso_fin_or_nat_sumLex_prodLex_int_sumLex_natDual`
- `PaperLib.Order.FerrersEtaAlphaSucc.galaxyDist`,
  `PaperLib.Order.FerrersEtaAlphaSucc.galaxyDist?`,
  `PaperLib.Order.FerrersEtaAlphaSucc.galaxyDist_add`,
  `PaperLib.Order.FerrersEtaAlphaSucc.galaxyDist_symm`,
  `PaperLib.Order.FerrersEtaAlphaSucc.succPred_orderIso_preservesGalaxyDist`,
  `PaperLib.Order.FerrersEtaAlphaSucc.orderIsoGalaxyQuotientCongr`
- `PaperLib.Order.FerrersEtaAlphaSucc.discreteIVT_of_le_succ`,
  `PaperLib.Order.FerrersEtaAlphaSucc.discreteCrossing_of_le_succ`,
  `PaperLib.Order.FerrersEtaAlphaSucc.discreteFixedPoint_of_le_succ`,
  `PaperLib.Order.FerrersEtaAlphaSucc.discreteFixedPoint_of_monotone`,
  `PaperLib.Order.FerrersEtaAlphaSucc.exists_antitone_no_fixedPoint_finTwo`
-/

public section

universe u

namespace PaperLib.Order.FerrersEtaAlphaSucc

open _root_.Order Function

/-! ### 1. Discrete linear orders and `SuccOrder` / `PredOrder` equivalence -/

/-- A linear order `α` is discrete if every non-maximal element has an immediate cover above it
and every non-minimal element has an immediate cover below it. -/
@[expose]
def IsDiscreteLinearOrder (α : Type*) [LinearOrder α] : Prop :=
  (∀ a : α, ¬ IsMax a → ∃ b : α, a ⋖ b) ∧
    (∀ b : α, ¬ IsMin b → ∃ a : α, a ⋖ b)

/-- Definitional expansion of `IsDiscreteLinearOrder`. -/
theorem isDiscreteLinearOrder_def (α : Type*) [LinearOrder α] :
    IsDiscreteLinearOrder α ↔
      (∀ a : α, ¬ IsMax a → ∃ b : α, a ⋖ b) ∧
        (∀ b : α, ¬ IsMin b → ∃ a : α, a ⋖ b) := Iff.rfl

/-- Characterization of `IsDiscreteLinearOrder`. -/
theorem isDiscreteLinearOrder_iff {α : Type*} [LinearOrder α] :
    IsDiscreteLinearOrder α ↔
      (∀ a : α, ¬ IsMax a → ∃ b : α, a ⋖ b) ∧
        (∀ b : α, ¬ IsMin b → ∃ a : α, a ⋖ b) := Iff.rfl

/-- Constructs a `SuccOrder` from a discrete linear order witness via `SuccOrder.ofCore`. -/
@[instance_reducible]
noncomputable def succOrderOfIsDiscrete {α : Type*} [LinearOrder α]
    (h : IsDiscreteLinearOrder α) : SuccOrder α := by
  classical
  refine SuccOrder.ofCore
    (fun a ↦ if ha : IsMax a then a else Classical.choose (h.1 a ha)) ?_ ?_
  · intro a ha c
    have hcov : a ⋖ Classical.choose (h.1 a ha) := Classical.choose_spec (h.1 a ha)
    simp only [ha, ↓reduceDIte]
    constructor
    · intro hac
      by_contra! hlt
      exact hcov.2 hac hlt
    · intro hbc
      exact hcov.lt.trans_le hbc
  · intro a ha
    simp [ha]

/-- Constructs a `PredOrder` from a discrete linear order witness via `PredOrder.ofCore`. -/
@[instance_reducible]
noncomputable def predOrderOfIsDiscrete {α : Type*} [LinearOrder α]
    (h : IsDiscreteLinearOrder α) : PredOrder α := by
  classical
  refine PredOrder.ofCore
    (fun b ↦ if hb : IsMin b then b else Classical.choose (h.2 b hb)) ?_ ?_
  · intro b hb c
    have hcov : Classical.choose (h.2 b hb) ⋖ b := Classical.choose_spec (h.2 b hb)
    simp only [hb, ↓reduceDIte]
    constructor
    · intro hcb
      by_contra! hlt
      exact hcov.2 hlt hcb
    · intro hca
      exact hca.trans_lt hcov.lt
  · intro b hb
    simp [hb]

/-- Every linear order admitting both `SuccOrder` and `PredOrder` is discrete. -/
theorem isDiscreteLinearOrder_of_succPred {α : Type*} [LinearOrder α]
    [SuccOrder α] [PredOrder α] : IsDiscreteLinearOrder α :=
  ⟨fun a ha ↦ ⟨Order.succ a, Order.covBy_succ_of_not_isMax ha⟩,
   fun b hb ↦ ⟨Order.pred b, Order.pred_covBy_of_not_isMin hb⟩⟩

/-- A linear order is discrete if and only if it admits both `SuccOrder` and `PredOrder`. -/
theorem isDiscreteLinearOrder_iff_nonempty_succPred {α : Type*} [LinearOrder α] :
    IsDiscreteLinearOrder α ↔ Nonempty (SuccOrder α) ∧ Nonempty (PredOrder α) := by
  refine ⟨fun h ↦ ⟨⟨succOrderOfIsDiscrete h⟩, ⟨predOrderOfIsDiscrete h⟩⟩, ?_⟩
  rintro ⟨⟨_⟩, ⟨_⟩⟩
  exact isDiscreteLinearOrder_of_succPred

/-- In a discrete linear order with `SuccOrder`, `a ⋖ b` holds iff `a < b` and
`Order.succ a = b`. -/
theorem discreteLinearOrder_covBy_iff_succEq {α : Type*} [LinearOrder α] [SuccOrder α]
    {a b : α} : a ⋖ b ↔ a < b ∧ Order.succ a = b := by
  refine ⟨fun h ↦ ⟨h.lt, Order.succ_eq_of_covBy h⟩, ?_⟩
  rintro ⟨hab, rfl⟩
  exact Order.covBy_succ_of_not_isMax (not_isMax_of_lt hab)

/-- In a discrete linear order with `PredOrder`, `a ⋖ b` holds iff `a < b` and
`Order.pred b = a`. -/
theorem discreteLinearOrder_covBy_iff_predEq {α : Type*} [LinearOrder α] [PredOrder α]
    {a b : α} : a ⋖ b ↔ a < b ∧ Order.pred b = a := by
  refine ⟨fun h ↦ ⟨h.lt, Order.pred_eq_of_covBy h⟩, ?_⟩
  rintro ⟨hab, rfl⟩
  exact Order.pred_covBy_of_not_isMin (not_isMin_of_lt hab)

/-- The open interval `Set.Ioo a b` is empty iff `b ≤ Order.succ a`. -/
theorem discreteLinearOrder_Ioo_eq_empty_iff_le_succ {α : Type*} [LinearOrder α] [SuccOrder α]
    {a b : α} : Set.Ioo a b = ∅ ↔ b ≤ Order.succ a := by
  by_cases ha : IsMax a
  · rw [ha.succ_eq]
    refine ⟨fun _ ↦ not_lt.mp fun hab ↦ ha.not_lt hab, fun _ ↦ ?_⟩
    ext x
    simp only [Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
    intro hax
    exact (ha.not_lt hax).elim
  · rw [Set.eq_empty_iff_forall_notMem]
    refine ⟨fun h ↦ not_lt.mp fun hlt ↦ h (Order.succ a) ⟨Order.lt_succ_of_not_isMax ha, hlt⟩, ?_⟩
    intro h x hx
    exact (Order.succ_le_of_lt hx.1).not_gt (hx.2.trans_le h)

/-- Dual characterization of empty open intervals via `Order.pred`. -/
theorem discreteLinearOrder_Ioo_eq_empty_iff_pred_le {α : Type*} [LinearOrder α] [PredOrder α]
    {a b : α} : Set.Ioo a b = ∅ ↔ Order.pred b ≤ a := by
  by_cases hb : IsMin b
  · rw [hb.pred_eq]
    refine ⟨fun _ ↦ not_lt.mp fun hba ↦ hb.not_lt hba, fun _ ↦ ?_⟩
    ext x
    simp only [Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hxb
    exact hb.not_lt hxb
  · rw [Set.eq_empty_iff_forall_notMem]
    refine ⟨fun h ↦ not_lt.mp fun hlt ↦ h (Order.pred b) ⟨hlt, Order.pred_lt_of_not_isMin hb⟩, ?_⟩
    intro h x hx
    exact (Order.le_pred_of_lt hx.2).not_gt (h.trans_lt hx.1)

private theorem isDiscreteLinearOrder_of_orderIso {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (φ : X ≃o Y) (hX : IsDiscreteLinearOrder X) : IsDiscreteLinearOrder Y := by
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hna : ¬ IsMax (φ.symm b) := fun hm ↦ hb (φ.symm.isMax_apply.mp hm)
    obtain ⟨c, hc⟩ := hX.1 (φ.symm b) hna
    refine ⟨φ c, ?_⟩
    simpa using (apply_covBy_apply_iff φ).mpr hc
  · have hnb : ¬ IsMin (φ.symm b) := fun hm ↦ hb (φ.symm.isMin_apply.mp hm)
    obtain ⟨a, ha⟩ := hX.2 (φ.symm b) hnb
    refine ⟨φ a, ?_⟩
    simpa using (apply_covBy_apply_iff φ).mpr ha

/-- Order isomorphisms preserve `IsDiscreteLinearOrder`. -/
theorem isDiscreteLinearOrder_iff_of_orderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) : IsDiscreteLinearOrder α ↔ IsDiscreteLinearOrder β :=
  ⟨isDiscreteLinearOrder_of_orderIso e, isDiscreteLinearOrder_of_orderIso e.symm⟩

/-- The integers `ℤ` form a discrete linear order. -/
theorem int_isDiscreteLinearOrder : IsDiscreteLinearOrder ℤ :=
  isDiscreteLinearOrder_of_succPred

/-- The natural numbers `ℕ` form a discrete linear order. -/
theorem nat_isDiscreteLinearOrder : IsDiscreteLinearOrder ℕ :=
  isDiscreteLinearOrder_of_succPred

/-- The rational numbers `ℚ` do not form a discrete linear order. -/
theorem not_rat_isDiscreteLinearOrder : ¬ IsDiscreteLinearOrder ℚ := by
  intro h
  have h0 : ¬ IsMax (0 : ℚ) := not_isMax_of_lt zero_lt_one
  obtain ⟨b, hb⟩ := h.1 0 h0
  exact hb.2 (half_pos hb.lt) (half_lt_self hb.lt)

/-! ### 2. Exact Galois adjunction cover-splitting calculus -/

/-- Exact cover-splitting characterization of a Galois connection `(f, g)` via `Order.succ` on the
domain `α`. -/
theorem succPred_galoisConnection_coverSplit {α β : Type*} [LinearOrder α] [SuccOrder α]
    [LinearOrder β] {f : α → β} {g : β → α} :
    GaloisConnection f g ↔
      Monotone f ∧
        ∀ b : β, f (g b) ≤ b ∧ (¬ IsMax (g b) → b < f (Order.succ (g b))) := by
  constructor
  · intro hc
    refine ⟨hc.monotone_l, fun b ↦ ⟨hc.l_u_le b, fun hmax ↦ ?_⟩⟩
    by_contra! hle
    exact hmax (Order.max_of_succ_le (hc.le_iff_le.mp hle))
  · rintro ⟨hf, hb⟩ a b
    constructor
    · intro hfab
      by_contra! hga
      have hmax : ¬ IsMax (g b) := not_isMax_of_lt hga
      have hsucc : f (Order.succ (g b)) ≤ b := (hf (Order.succ_le_of_lt hga)).trans hfab
      exact ((hb b).2 hmax).not_ge hsucc
    · intro hag
      exact (hf hag).trans (hb b).1

/-- Dual cover-splitting characterization of a Galois connection `(f, g)` via `Order.pred` on the
codomain `β`. -/
theorem succPred_galoisConnection_coverSplit_dual {α β : Type*} [LinearOrder α] [LinearOrder β]
    [PredOrder β] {f : α → β} {g : β → α} :
    GaloisConnection f g ↔
      Monotone g ∧
        ∀ a : α, a ≤ g (f a) ∧ (¬ IsMin (f a) → g (Order.pred (f a)) < a) := by
  constructor
  · intro hc
    refine ⟨hc.monotone_u, fun a ↦ ⟨hc.le_u_l a, fun hmin ↦ ?_⟩⟩
    by_contra! hle
    exact hmin (Order.min_of_le_pred (hc.le_iff_le.mpr hle))
  · rintro ⟨hg, ha⟩ a b
    constructor
    · intro hfab
      exact (ha a).1.trans (hg hfab)
    · intro hag
      by_contra! hbf
      have hmin : ¬ IsMin (f a) := not_isMin_of_lt hbf
      have hpred : a ≤ g (Order.pred (f a)) := hag.trans (hg (Order.le_pred_of_lt hbf))
      exact ((ha a).2 hmin).not_ge hpred

/-- Fiber/cover-split formula characterizing values `g b = a` of the upper adjoint. -/
theorem galoisConnection_upper_eq_iff_coverSplit {α β : Type*} [LinearOrder α] [SuccOrder α]
    [LinearOrder β] {f : α → β} {g : β → α} (hc : GaloisConnection f g) (b : β) (a : α) :
    g b = a ↔ f a ≤ b ∧ (¬ IsMax a → b < f (Order.succ a)) := by
  constructor
  · rintro rfl
    exact (succPred_galoisConnection_coverSplit.mp hc).2 b
  · rintro ⟨h1, h2⟩
    have ha : a ≤ g b := hc.le_iff_le.mp h1
    refine le_antisymm ?_ ha
    by_contra! hlt
    have hsucc : f (Order.succ a) ≤ b := hc.le_iff_le.mpr (Order.succ_le_of_lt hlt)
    exact (h2 (not_isMax_of_lt hlt)).not_ge hsucc

/-- Dual fiber/cover-split formula characterizing values `f a = b` of the lower adjoint. -/
theorem galoisConnection_lower_eq_iff_coverSplit {α β : Type*} [LinearOrder α] [LinearOrder β]
    [PredOrder β] {f : α → β} {g : β → α} (hc : GaloisConnection f g) (a : α) (b : β) :
    f a = b ↔ a ≤ g b ∧ (¬ IsMin b → g (Order.pred b) < a) := by
  constructor
  · rintro rfl
    exact (succPred_galoisConnection_coverSplit_dual.mp hc).2 a
  · rintro ⟨h1, h2⟩
    have hb : f a ≤ b := hc.le_iff_le.mpr h1
    refine le_antisymm hb ?_
    by_contra! hlt
    have hpred : a ≤ g (Order.pred b) := hc.le_iff_le.mp (Order.le_pred_of_lt hlt)
    exact (h2 (not_isMin_of_lt hlt)).not_ge hpred

private theorem galoisInsertion_tfae_aux {α β : Type*} [Preorder α] [LinearOrder β] [PredOrder β]
    {f : α → β} {g : β → α} (hc : GaloisConnection f g) :
    List.TFAE
      [ ∀ b : β, f (g b) = b,
        StrictMono g,
        ∀ b : β, ¬ IsMin b → g (Order.pred b) < g b ] := by
  tfae_have 1 → 2 := fun h ↦ (hc.toGaloisInsertion fun b ↦ (h b).ge).strictMono_u
  tfae_have 2 → 3 := fun hg b hb ↦ hg (Order.pred_lt_of_not_isMin hb)
  tfae_have 3 → 1 := by
    intro h b
    refine le_antisymm (hc.l_u_le b) ?_
    by_contra! hlt
    have hmin : ¬ IsMin b := not_isMin_of_lt hlt
    have hgb : g b ≤ g (Order.pred b) := hc.le_iff_le.mp (Order.le_pred_of_lt hlt)
    exact (h b hmin).not_ge hgb
  tfae_finish

/-- Equivalence between `∀ b, f (g b) = b` and `StrictMono g` for a Galois connection. -/
theorem galoisInsertion_left_right_eq_iff_strictMono {α β : Type*} [Preorder α] [LinearOrder β]
    {f : α → β} {g : β → α} (hc : GaloisConnection f g) :
    (∀ b : β, f (g b) = b) ↔ StrictMono g := by
  refine ⟨fun h ↦ (hc.toGaloisInsertion fun b ↦ (h b).ge).strictMono_u, fun hg b ↦ ?_⟩
  have hle : f (g b) ≤ b := hc.l_u_le b
  refine le_antisymm hle ?_
  by_contra! hlt
  have hgb : g b ≤ g (f (g b)) := hc.le_iff_le.mp le_rfl
  exact (hg hlt).not_ge hgb

/-- Strict monotonicity of the upper adjoint reduces to strict increase from predecessors. -/
theorem galoisInsertion_strictMono_iff_pred_lt {α β : Type*} [Preorder α] [LinearOrder β]
    [PredOrder β] {f : α → β} {g : β → α} (hc : GaloisConnection f g) :
    StrictMono g ↔ ∀ b : β, ¬ IsMin b → g (Order.pred b) < g b :=
  (galoisInsertion_tfae_aux hc).out 2 3

/-- For a Galois connection, `f ∘ g = id` iff `g` strictly increases from every non-minimal
predecessor. -/
theorem galoisInsertion_left_right_eq_iff_pred_lt {α β : Type*} [Preorder α] [LinearOrder β]
    [PredOrder β] {f : α → β} {g : β → α} (hc : GaloisConnection f g) :
    (∀ b : β, f (g b) = b) ↔ ∀ b : β, ¬ IsMin b → g (Order.pred b) < g b :=
  (galoisInsertion_tfae_aux hc).out 1 3

/-- Existence of a `GaloisInsertion` structure extending `hc` iff `g (pred b) < g b` for all
non-minimal `b`. -/
theorem nonempty_galoisInsertion_iff_pred_lt {α β : Type*} [Preorder α] [LinearOrder β]
    [PredOrder β] {f : α → β} {g : β → α} (hc : GaloisConnection f g) :
    Nonempty (GaloisInsertion f g) ↔ ∀ b : β, ¬ IsMin b → g (Order.pred b) < g b := by
  rw [← galoisInsertion_left_right_eq_iff_pred_lt hc]
  exact ⟨fun ⟨gi⟩ b ↦ gi.l_u_eq b, fun h ↦ ⟨hc.toGaloisInsertion fun b ↦ (h b).ge⟩⟩

private theorem galoisCoinsertion_tfae_aux {α β : Type*} [LinearOrder α] [SuccOrder α] [Preorder β]
    {f : α → β} {g : β → α} (hc : GaloisConnection f g) :
    List.TFAE
      [ ∀ a : α, g (f a) = a,
        StrictMono f,
        ∀ a : α, ¬ IsMax a → f a < f (Order.succ a) ] := by
  tfae_have 1 → 2 := by
    intro h a₁ a₂ ha
    refine (hc.monotone_l ha.le).lt_of_not_ge fun hge ↦ ?_
    have hle : a₂ ≤ a₁ := by
      calc a₂ = g (f a₂) := (h a₂).symm
        _ ≤ g (f a₁) := hc.monotone_u hge
        _ = a₁ := h a₁
    exact ha.not_ge hle
  tfae_have 2 → 3 := fun hf a ha ↦ hf (Order.lt_succ_of_not_isMax ha)
  tfae_have 3 → 1 := by
    intro h a
    refine le_antisymm ?_ (hc.le_u_l a)
    by_contra! hlt
    have hmax : ¬ IsMax a := not_isMax_of_lt hlt
    have hfa : f (Order.succ a) ≤ f a := hc.le_iff_le.mpr (Order.succ_le_of_lt hlt)
    exact (h a hmax).not_ge hfa
  tfae_finish

/-- Equivalence between `∀ a, g (f a) = a` and `StrictMono f` for a Galois connection. -/
theorem galoisCoinsertion_right_left_eq_iff_strictMono {α β : Type*} [LinearOrder α] [Preorder β]
    {f : α → β} {g : β → α} (hc : GaloisConnection f g) :
    (∀ a : α, g (f a) = a) ↔ StrictMono f := by
  constructor
  · intro h a₁ a₂ ha
    refine (hc.monotone_l ha.le).lt_of_not_ge fun hge ↦ ?_
    have hle : a₂ ≤ a₁ := by
      calc a₂ = g (f a₂) := (h a₂).symm
        _ ≤ g (f a₁) := hc.monotone_u hge
        _ = a₁ := h a₁
    exact ha.not_ge hle
  · intro hf a
    refine le_antisymm ?_ (hc.le_u_l a)
    by_contra! hlt
    have hfa : f (g (f a)) ≤ f a := hc.l_u_le (f a)
    exact (hf hlt).not_ge hfa

/-- Strict monotonicity of the lower adjoint reduces to strict increase to successors. -/
theorem galoisCoinsertion_strictMono_iff_lt_succ {α β : Type*} [LinearOrder α] [SuccOrder α]
    [Preorder β] {f : α → β} {g : β → α} (hc : GaloisConnection f g) :
    StrictMono f ↔ ∀ a : α, ¬ IsMax a → f a < f (Order.succ a) :=
  (galoisCoinsertion_tfae_aux hc).out 2 3

/-- For a Galois connection, `g ∘ f = id` iff `f` strictly increases on every non-maximal
successor step. -/
theorem galoisCoinsertion_right_left_eq_iff_lt_succ {α β : Type*} [LinearOrder α] [SuccOrder α]
    [Preorder β] {f : α → β} {g : β → α} (hc : GaloisConnection f g) :
    (∀ a : α, g (f a) = a) ↔ ∀ a : α, ¬ IsMax a → f a < f (Order.succ a) :=
  (galoisCoinsertion_tfae_aux hc).out 1 3

/-- Existence of a `GaloisCoinsertion` structure extending `hc` iff `f a < f (succ a)` for all
non-maximal `a`. -/
theorem nonempty_galoisCoinsertion_iff_lt_succ {α β : Type*} [LinearOrder α] [SuccOrder α]
    [Preorder β] {f : α → β} {g : β → α} (hc : GaloisConnection f g) :
    Nonempty (GaloisCoinsertion f g) ↔ ∀ a : α, ¬ IsMax a → f a < f (Order.succ a) := by
  rw [← galoisCoinsertion_right_left_eq_iff_lt_succ hc]
  refine ⟨fun ⟨gci⟩ a ↦ le_antisymm (gci.u_l_le a) (hc.le_u_l a), fun h ↦ ?_⟩
  exact ⟨hc.toGaloisCoinsertion fun a ↦ (h a).le⟩

/-- Floor Galois connection on `ℤ`: `(n ↦ k * n)` is left adjoint to `(m ↦ m / k)` for `0 < k`. -/
theorem int_mul_ediv_galoisConnection {k : ℤ} (hk : 0 < k) :
    GaloisConnection (fun n : ℤ ↦ k * n) (fun m : ℤ ↦ m / k) := by
  intro n m
  rw [Int.le_ediv_iff_mul_le hk, Int.mul_comm]

/-- Bundled `GaloisCoinsertion` for integer scaling and Euclidean floor division when `0 < k`. -/
def intMulEdivGaloisCoinsertion {k : ℤ} (hk : 0 < k) :
    GaloisCoinsertion (fun n : ℤ ↦ k * n) (fun m : ℤ ↦ m / k) :=
  (int_mul_ediv_galoisConnection hk).toGaloisCoinsertion fun n ↦
    (Int.mul_ediv_cancel_left n hk.ne').le

/-- Cover-split characterization of integer Euclidean division for `0 < k`. -/
theorem int_ediv_eq_iff_coverSplit {k : ℤ} (hk : 0 < k) (m n : ℤ) :
    m / k = n ↔ k * n ≤ m ∧ m < k * (n + 1) := by
  have h := galoisConnection_upper_eq_iff_coverSplit (int_mul_ediv_galoisConnection hk) m n
  simpa [Int.succ_eq_succ, not_isMax] using h

/-- Ceiling Galois connection on `ℤ`: `(m ↦ -((-m) / k))` is left adjoint to `(n ↦ k * n)` for
`0 < k`. -/
theorem int_ceilDiv_mul_galoisConnection {k : ℤ} (hk : 0 < k) :
    GaloisConnection (fun m : ℤ ↦ -((-m) / k)) (fun n : ℤ ↦ k * n) := by
  intro m n
  rw [neg_le, Int.le_ediv_iff_mul_le hk]
  have hmul : -n * k = -(k * n) := by rw [Int.mul_comm, Int.mul_neg]
  rw [hmul, neg_le_neg_iff]

/-- Bundled `GaloisInsertion` for integer ceiling division and scaling when `0 < k`. -/
def intCeilDivMulGaloisInsertion {k : ℤ} (hk : 0 < k) :
    GaloisInsertion (fun m : ℤ ↦ -((-m) / k)) (fun n : ℤ ↦ k * n) :=
  (int_ceilDiv_mul_galoisConnection hk).toGaloisInsertion fun n ↦ by
    have hneg : -(k * n) = k * (-n) := (Int.mul_neg k n).symm
    rw [hneg, Int.mul_ediv_cancel_left (-n) hk.ne', neg_neg]

/-- Cover-split characterization of integer ceiling division for `0 < k`. -/
theorem int_ceilDiv_eq_iff_coverSplit {k : ℤ} (hk : 0 < k) (m n : ℤ) :
    -((-m) / k) = n ↔ m ≤ k * n ∧ k * (n - 1) < m := by
  have h := galoisConnection_lower_eq_iff_coverSplit (int_ceilDiv_mul_galoisConnection hk) m n
  simpa [Int.pred_eq_pred, not_isMin] using h

/-! ### 3. Galaxy condensation and order-type classification -/

/-- Two elements `x` and `y` lie in the same finite-step galaxy if one is reachable from the other
by finitely many iterates of `Order.succ`. -/
@[expose]
def GalaxyRel {α : Type*} [LinearOrder α] [SuccOrder α] (x y : α) : Prop :=
  (∃ n : ℕ, Order.succ^[n] x = y) ∨ (∃ n : ℕ, Order.succ^[n] y = x)

/-- Definitional expansion of `GalaxyRel`. -/
theorem galaxyRel_def {α : Type*} [LinearOrder α] [SuccOrder α] (x y : α) :
    GalaxyRel x y ↔ (∃ n : ℕ, Order.succ^[n] x = y) ∨ (∃ n : ℕ, Order.succ^[n] y = x) := Iff.rfl

/-- Characterization of `GalaxyRel`. -/
theorem galaxyRel_iff {α : Type*} [LinearOrder α] [SuccOrder α] {x y : α} :
    GalaxyRel x y ↔ (∃ n : ℕ, Order.succ^[n] x = y) ∨ (∃ n : ℕ, Order.succ^[n] y = x) := Iff.rfl

private theorem exists_succ_iterate_le_of_le_of_le_succ_iterate {α : Type*} [LinearOrder α]
    [SuccOrder α] {x z : α} {m : ℕ} (hxz : x ≤ z) (hzm : z ≤ Order.succ^[m] x) :
    ∃ k ≤ m, Order.succ^[k] x = z := by
  induction m generalizing z with
  | zero =>
    exact ⟨0, le_rfl, le_antisymm hxz hzm⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at hzm
    rcases Order.le_succ_iff_eq_or_le.mp hzm with rfl | hle
    · exact ⟨m + 1, le_rfl, Function.iterate_succ_apply' Order.succ m x⟩
    · obtain ⟨k, hk, hkz⟩ := ih hxz hle
      exact ⟨k, hk.trans (Nat.le_succ m), hkz⟩

private theorem exists_succ_iterate_of_galaxyRel_le {α : Type*} [LinearOrder α] [SuccOrder α]
    {x y : α} (h : GalaxyRel x y) (hxy : x ≤ y) : ∃ n : ℕ, Order.succ^[n] x = y := by
  rcases h with h1 | ⟨n, hn⟩
  · exact h1
  · have hyx : y ≤ x := hn ▸ Order.le_succ_iterate n y
    exact ⟨0, le_antisymm hxy hyx⟩

/-- Reflexivity of `GalaxyRel`. -/
theorem galaxyRel_refl {α : Type*} [LinearOrder α] [SuccOrder α] (x : α) : GalaxyRel x x :=
  Or.inl ⟨0, rfl⟩

/-- Symmetry of `GalaxyRel`. -/
theorem galaxyRel_symm {α : Type*} [LinearOrder α] [SuccOrder α] {x y : α}
    (h : GalaxyRel x y) : GalaxyRel y x :=
  h.symm

/-- Symmetry of `GalaxyRel` as a biconditional. -/
theorem galaxyRel_comm {α : Type*} [LinearOrder α] [SuccOrder α] {x y : α} :
    GalaxyRel x y ↔ GalaxyRel y x :=
  ⟨galaxyRel_symm, galaxyRel_symm⟩

/-- Transitivity of `GalaxyRel`. -/
theorem galaxyRel_trans {α : Type*} [LinearOrder α] [SuccOrder α] {x y z : α}
    (hxy : GalaxyRel x y) (hyz : GalaxyRel y z) : GalaxyRel x z := by
  rcases hxy with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases hyz with ⟨n, rfl⟩ | ⟨n, hn⟩
    · exact Or.inl ⟨n + m, by rw [Function.iterate_add_apply]⟩
    · rcases le_total x z with hxz | hzx
      · obtain ⟨k, _, hk⟩ := exists_succ_iterate_le_of_le_of_le_succ_iterate hxz
          (hn ▸ Order.le_succ_iterate n z)
        exact Or.inl ⟨k, hk⟩
      · obtain ⟨k, _, hk⟩ := exists_succ_iterate_le_of_le_of_le_succ_iterate hzx
          (hn.symm ▸ Order.le_succ_iterate m x)
        exact Or.inr ⟨k, hk⟩
  · rcases hyz with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rcases le_total m n with hmn | hnm
      · refine Or.inl ⟨n - m, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn]
      · refine Or.inr ⟨m - n, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hnm]
    · exact Or.inr ⟨m + n, by rw [Function.iterate_add_apply]⟩

/-- Every element is galaxy-equivalent to its successor. -/
theorem galaxyRel_succ {α : Type*} [LinearOrder α] [SuccOrder α] (x : α) :
    GalaxyRel x (Order.succ x) :=
  Or.inl ⟨1, rfl⟩

/-- Every element is galaxy-equivalent to every iterate of `Order.succ`. -/
theorem galaxyRel_succ_iterate {α : Type*} [LinearOrder α] [SuccOrder α] (x : α) (n : ℕ) :
    GalaxyRel x (Order.succ^[n] x) :=
  Or.inl ⟨n, rfl⟩

private theorem exists_pred_iterate_of_succ_iterate {α : Type*} [LinearOrder α] [SuccOrder α]
    [PredOrder α] {x y : α} {n : ℕ} (h : Order.succ^[n] x = y) :
    ∃ k : ℕ, Order.pred^[k] y = x := by
  induction n generalizing y with
  | zero => exact ⟨0, h.symm⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    by_cases hm : IsMax (Order.succ^[n] x)
    · rw [hm.succ_eq] at h
      exact ih h
    · have hpred : Order.pred y = Order.succ^[n] x := by
        rw [← h, Order.pred_succ_of_not_isMax hm]
      obtain ⟨k, hk⟩ := ih hpred.symm
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩

private theorem exists_succ_iterate_of_pred_iterate {α : Type*} [LinearOrder α] [SuccOrder α]
    [PredOrder α] {x y : α} {n : ℕ} (h : Order.pred^[n] y = x) :
    ∃ k : ℕ, Order.succ^[k] x = y := by
  induction n generalizing x with
  | zero => exact ⟨0, h.symm⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    by_cases hm : IsMin (Order.pred^[n] y)
    · rw [hm.pred_eq] at h
      exact ih h
    · have hsucc : Order.succ x = Order.pred^[n] y := by
        rw [← h, Order.succ_pred_of_not_isMin hm]
      obtain ⟨k, hk⟩ := ih hsucc.symm
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩

/-- Every element is galaxy-equivalent to its predecessor. -/
theorem galaxyRel_pred {α : Type*} [LinearOrder α] [SuccOrder α] [PredOrder α] (x : α) :
    GalaxyRel x (Order.pred x) := by
  obtain ⟨k, hk⟩ := exists_succ_iterate_of_pred_iterate (n := 1) (x := Order.pred x) (y := x) rfl
  exact Or.inr ⟨k, hk⟩

/-- Every element is galaxy-equivalent to every iterate of `Order.pred`. -/
theorem galaxyRel_pred_iterate {α : Type*} [LinearOrder α] [SuccOrder α] [PredOrder α]
    (x : α) (n : ℕ) : GalaxyRel x (Order.pred^[n] x) := by
  obtain ⟨k, hk⟩ :=
    exists_succ_iterate_of_pred_iterate (n := n) (x := Order.pred^[n] x) (y := x) rfl
  exact Or.inr ⟨k, hk⟩

/-- Characterization of `GalaxyRel` via finite iterates of `Order.pred`. -/
theorem galaxyRel_iff_pred {α : Type*} [LinearOrder α] [SuccOrder α] [PredOrder α] {x y : α} :
    GalaxyRel x y ↔ (∃ n : ℕ, Order.pred^[n] x = y) ∨ (∃ n : ℕ, Order.pred^[n] y = x) := by
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact Or.inr (exists_pred_iterate_of_succ_iterate hn)
    · exact Or.inl (exists_pred_iterate_of_succ_iterate hn)
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact Or.inr (exists_succ_iterate_of_pred_iterate hn)
    · exact Or.inl (exists_succ_iterate_of_pred_iterate hn)

/-- Equivalence relation (`Setoid`) partitioning a `SuccOrder` linear order into finite-step
galaxies. -/
def galaxySetoid (α : Type*) [LinearOrder α] [SuccOrder α] : Setoid α where
  r := GalaxyRel
  iseqv := ⟨galaxyRel_refl, galaxyRel_symm, galaxyRel_trans⟩

/-- Definitional relation of `galaxySetoid α`. -/
theorem galaxySetoid_def (α : Type*) [LinearOrder α] [SuccOrder α] :
    (galaxySetoid α).r = GalaxyRel := by rfl

/-- Two elements are equivalent under `galaxySetoid α` iff they satisfy `GalaxyRel`. -/
@[simp, grind =]
theorem galaxySetoid_rel {α : Type*} [LinearOrder α] [SuccOrder α] {x y : α} :
    (galaxySetoid α).r x y ↔ GalaxyRel x y := by rfl

/-- Bundled `PaperLib.Order.Condensation` of a `SuccOrder` linear order by finite-step
galaxies. -/
def galaxyCondensation (α : Type*) [LinearOrder α] [SuccOrder α] :
    PaperLib.Order.Condensation α where
  toSetoid := galaxySetoid α
  ordConnected_class' x := by
    refine ⟨fun a ha b hb z hz ↦ ?_⟩
    have hab : GalaxyRel a b := galaxyRel_trans (galaxyRel_symm ha) hb
    obtain ⟨n, hn⟩ := exists_succ_iterate_of_galaxyRel_le hab (hz.1.trans hz.2)
    obtain ⟨k, _, hkz⟩ := exists_succ_iterate_le_of_le_of_le_succ_iterate hz.1 (hn ▸ hz.2)
    exact galaxyRel_trans ha (Or.inl ⟨k, hkz⟩)

/-- The underlying `Setoid` of `galaxyCondensation α` is `galaxySetoid α`. -/
@[simp]
theorem galaxyCondensation_toSetoid (α : Type*) [LinearOrder α] [SuccOrder α] :
    (galaxyCondensation α).toSetoid = galaxySetoid α := by rfl

/-- The relation of `galaxyCondensation α` is `GalaxyRel`. -/
@[simp]
theorem galaxyCondensation_rel_iff {α : Type*} [LinearOrder α] [SuccOrder α] {x y : α} :
    (galaxyCondensation α).r x y ↔ GalaxyRel x y := by rfl

/-- Quotient linear order of finite-step galaxies of `α`. -/
abbrev GalaxyQuotient (α : Type*) [LinearOrder α] [SuccOrder α] : Type _ :=
  (galaxyCondensation α).Quotient

/-- Canonical projection `α → GalaxyQuotient α` sending each element to its galaxy class. -/
def galaxyMk {α : Type*} [LinearOrder α] [SuccOrder α] (x : α) : GalaxyQuotient α :=
  (galaxyCondensation α).mk x

/-- Definitional expansion of `galaxyMk`. -/
theorem galaxyMk_def {α : Type*} [LinearOrder α] [SuccOrder α] (x : α) :
    galaxyMk x = (galaxyCondensation α).mk x := by rfl

/-- Two elements have the same galaxy class iff they satisfy `GalaxyRel`. -/
@[simp, grind =]
theorem galaxyMk_eq_iff {α : Type*} [LinearOrder α] [SuccOrder α] {x y : α} :
    galaxyMk x = galaxyMk y ↔ GalaxyRel x y :=
  (galaxyCondensation α).mk_eq_mk_iff

/-- Order comparison on `GalaxyQuotient α`. -/
theorem galaxyMk_le_iff {α : Type*} [LinearOrder α] [SuccOrder α] {x y : α} :
    galaxyMk x ≤ galaxyMk y ↔ x ≤ y ∨ GalaxyRel x y :=
  (galaxyCondensation α).mk_le_mk_iff

/-- Strict order comparison on `GalaxyQuotient α`. -/
theorem galaxyMk_lt_iff {α : Type*} [LinearOrder α] [SuccOrder α] {x y : α} :
    galaxyMk x < galaxyMk y ↔ x < y ∧ ¬ GalaxyRel x y :=
  (galaxyCondensation α).mk_lt_mk_iff

private theorem galaxyClass_coe_succ {α : Type*} [LinearOrder α] [SuccOrder α] (x : α)
    (y : ↥((galaxyCondensation α).classOf x)) :
    (Order.succ y : ↥((galaxyCondensation α).classOf x)).1 = Order.succ y.1 :=
  coe_succ_of_mem (galaxyRel_trans y.2 (galaxyRel_succ y.1))

private theorem galaxyClass_coe_succ_iterate {α : Type*} [LinearOrder α] [SuccOrder α] (x : α)
    (y : ↥((galaxyCondensation α).classOf x)) (n : ℕ) :
    ((Order.succ^[n] y : ↥((galaxyCondensation α).classOf x))).1 = Order.succ^[n] y.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', galaxyClass_coe_succ, ih]

private theorem galaxyClass_coe_pred {α : Type*} [LinearOrder α] [SuccOrder α] [PredOrder α]
    (x : α) (y : ↥((galaxyCondensation α).classOf x)) :
    (Order.pred y : ↥((galaxyCondensation α).classOf x)).1 = Order.pred y.1 :=
  coe_pred_of_mem (galaxyRel_trans y.2 (galaxyRel_pred y.1))

private theorem galaxyClass_isSuccArchimedean {α : Type*} [LinearOrder α] [SuccOrder α] (x : α) :
    IsSuccArchimedean ↥((galaxyCondensation α).classOf x) where
  exists_succ_iterate_of_le {a b} hab := by
    have hrel : GalaxyRel a.1 b.1 := galaxyRel_trans (galaxyRel_symm a.2) b.2
    obtain ⟨n, hn⟩ := exists_succ_iterate_of_galaxyRel_le hrel hab
    exact ⟨n, Subtype.ext ((galaxyClass_coe_succ_iterate x a n).trans hn)⟩

private theorem galaxyClass_isMax_iff {α : Type*} [LinearOrder α] [SuccOrder α] (x : α)
    (y : ↥((galaxyCondensation α).classOf x)) : IsMax y ↔ IsMax y.1 := by
  rw [← Order.succ_eq_iff_isMax, ← Order.succ_eq_iff_isMax, Subtype.ext_iff,
    galaxyClass_coe_succ]

private theorem galaxyClass_isMin_iff {α : Type*} [LinearOrder α] [SuccOrder α] [PredOrder α]
    (x : α) (y : ↥((galaxyCondensation α).classOf x)) : IsMin y ↔ IsMin y.1 := by
  rw [← Order.pred_eq_iff_isMin, ← Order.pred_eq_iff_isMin, Subtype.ext_iff,
    galaxyClass_coe_pred]

private def finsetRangeOrderIsoFin (n : ℕ) : ↥(Finset.range n) ≃o Fin n where
  toFun i := ⟨i.1, Finset.mem_range.mp i.2⟩
  invFun i := ⟨i.1, Finset.mem_range.mpr i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def orderIsoDualNatOfLinearSuccPredArch {ι : Type*} [LinearOrder ι] [SuccOrder ι]
    [PredOrder ι] [IsSuccArchimedean ι] [NoMinOrder ι] [OrderTop ι] : ι ≃o ℕᵒᵈ := by
  have : IsPredArchimedean ι := LinearOrder.isPredArchimedean_of_isSuccArchimedean
  have : IsSuccArchimedean ιᵒᵈ := ⟨fun {a b} hab ↦ exists_pred_iterate_of_le (α := ι) hab⟩
  exact (orderIsoNatOfLinearSuccPredArch (ι := ιᵒᵈ)).dual

/-- A galaxy class with neither minimal nor maximal elements is order-isomorphic to `ℤ`. -/
theorem galaxyClass_orderIso_int {α : Type*} [LinearOrder α] [SuccOrder α] [PredOrder α] (x : α)
    (hmin : ¬ ∃ m : ↥((galaxyCondensation α).classOf x), IsMin m)
    (hmax : ¬ ∃ M : ↥((galaxyCondensation α).classOf x), IsMax M) :
    Nonempty (↥((galaxyCondensation α).classOf x) ≃o ℤ) := by
  have : IsSuccArchimedean ↥((galaxyCondensation α).classOf x) := galaxyClass_isSuccArchimedean x
  have : Nonempty ↥((galaxyCondensation α).classOf x) := ⟨⟨x, galaxyRel_refl x⟩⟩
  have : NoMinOrder ↥((galaxyCondensation α).classOf x) :=
    ⟨fun a ↦ ⟨Order.pred a, Order.pred_lt_of_not_isMin fun h ↦ hmin ⟨a, h⟩⟩⟩
  have : NoMaxOrder ↥((galaxyCondensation α).classOf x) :=
    ⟨fun a ↦ ⟨Order.succ a, Order.lt_succ_of_not_isMax fun h ↦ hmax ⟨a, h⟩⟩⟩
  exact ⟨orderIsoIntOfLinearSuccPredArch⟩

/-- A galaxy class with a minimal element and no maximal element is order-isomorphic to `ℕ`. -/
theorem galaxyClass_orderIso_nat {α : Type*} [LinearOrder α] [SuccOrder α] [PredOrder α] (x : α)
    (hmin : ∃ m : ↥((galaxyCondensation α).classOf x), IsMin m)
    (hmax : ¬ ∃ M : ↥((galaxyCondensation α).classOf x), IsMax M) :
    Nonempty (↥((galaxyCondensation α).classOf x) ≃o ℕ) := by
  obtain ⟨m, hm⟩ := hmin
  have : IsSuccArchimedean ↥((galaxyCondensation α).classOf x) := galaxyClass_isSuccArchimedean x
  have : OrderBot ↥((galaxyCondensation α).classOf x) :=
    { bot := m, bot_le := fun a ↦ hm.isBot a }
  have : NoMaxOrder ↥((galaxyCondensation α).classOf x) :=
    ⟨fun a ↦ ⟨Order.succ a, Order.lt_succ_of_not_isMax fun h ↦ hmax ⟨a, h⟩⟩⟩
  exact ⟨orderIsoNatOfLinearSuccPredArch⟩

/-- A galaxy class with a maximal element and no minimal element is order-isomorphic to `ℕᵒᵈ`. -/
theorem galaxyClass_orderIso_natDual {α : Type*} [LinearOrder α] [SuccOrder α] [PredOrder α]
    (x : α) (hmin : ¬ ∃ m : ↥((galaxyCondensation α).classOf x), IsMin m)
    (hmax : ∃ M : ↥((galaxyCondensation α).classOf x), IsMax M) :
    Nonempty (↥((galaxyCondensation α).classOf x) ≃o ℕᵒᵈ) := by
  obtain ⟨M, hM⟩ := hmax
  have : IsSuccArchimedean ↥((galaxyCondensation α).classOf x) := galaxyClass_isSuccArchimedean x
  have : OrderTop ↥((galaxyCondensation α).classOf x) :=
    { top := M, le_top := fun a ↦ hM.isTop a }
  have : NoMinOrder ↥((galaxyCondensation α).classOf x) :=
    ⟨fun a ↦ ⟨Order.pred a, Order.pred_lt_of_not_isMin fun h ↦ hmin ⟨a, h⟩⟩⟩
  exact ⟨orderIsoDualNatOfLinearSuccPredArch⟩

/-- A galaxy class with both a minimal and a maximal element is order-isomorphic to `Fin n` for
some positive `n : ℕ`. -/
theorem galaxyClass_orderIso_fin {α : Type*} [LinearOrder α] [SuccOrder α] [PredOrder α] (x : α)
    (hmin : ∃ m : ↥((galaxyCondensation α).classOf x), IsMin m)
    (hmax : ∃ M : ↥((galaxyCondensation α).classOf x), IsMax M) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (↥((galaxyCondensation α).classOf x) ≃o Fin n) := by
  obtain ⟨m, hm⟩ := hmin
  obtain ⟨M, hM⟩ := hmax
  have : IsSuccArchimedean ↥((galaxyCondensation α).classOf x) := galaxyClass_isSuccArchimedean x
  have : OrderBot ↥((galaxyCondensation α).classOf x) :=
    { bot := m, bot_le := fun a ↦ hm.isBot a }
  have : OrderTop ↥((galaxyCondensation α).classOf x) :=
    { top := M, le_top := fun a ↦ hM.isTop a }
  let e := orderIsoRangeOfLinearSuccPredArch (ι := ↥((galaxyCondensation α).classOf x))
  exact ⟨(toZ (⊥ : ↥((galaxyCondensation α).classOf x)) ⊤).toNat + 1, Nat.succ_pos _,
    ⟨e.trans (finsetRangeOrderIsoFin _)⟩⟩

/-- Every galaxy class of a discrete linear order is order-isomorphic to `ℤ`, `ℕ`, `ℕᵒᵈ`, or
`Fin n` with `0 < n`. -/
theorem galaxyClass_orderIso_classification {α : Type*} [LinearOrder α] [SuccOrder α]
    [PredOrder α] (x : α) :
    Nonempty (↥((galaxyCondensation α).classOf x) ≃o ℤ) ∨
      Nonempty (↥((galaxyCondensation α).classOf x) ≃o ℕ) ∨
      Nonempty (↥((galaxyCondensation α).classOf x) ≃o ℕᵒᵈ) ∨
      ∃ n : ℕ, 0 < n ∧ Nonempty (↥((galaxyCondensation α).classOf x) ≃o Fin n) := by
  by_cases hmin : ∃ m : ↥((galaxyCondensation α).classOf x), IsMin m
  · by_cases hmax : ∃ M : ↥((galaxyCondensation α).classOf x), IsMax M
    · exact Or.inr (Or.inr (Or.inr (galaxyClass_orderIso_fin x hmin hmax)))
    · exact Or.inr (Or.inl (galaxyClass_orderIso_nat x hmin hmax))
  · by_cases hmax : ∃ M : ↥((galaxyCondensation α).classOf x), IsMax M
    · exact Or.inr (Or.inr (Or.inl (galaxyClass_orderIso_natDual x hmin hmax)))
    · exact Or.inl (galaxyClass_orderIso_int x hmin hmax)

/-- Global order-type classification without endpoints: every unbounded discrete linear order is
order-isomorphic to `GalaxyQuotient α ×ₗ ℤ`. -/
theorem orderIso_galaxyQuotient_prodLex_int {α : Type*} [LinearOrder α] [SuccOrder α]
    [PredOrder α] [NoMinOrder α] [NoMaxOrder α] :
    Nonempty (α ≃o GalaxyQuotient α ×ₗ ℤ) := by
  classical
  let c := galaxyCondensation α
  have hfiber : ∀ q : GalaxyQuotient α, Nonempty (c.quotientOrderHom.fiber q ≃o ℤ) := by
    intro q
    let x := c.outEmbedding q
    have hx : c.mk x = q := c.mk_outEmbedding q
    have hmin : ¬ ∃ m : ↥(c.classOf x), IsMin m := fun ⟨m, hm⟩ ↦
      not_isMin m.1 ((galaxyClass_isMin_iff x m).mp hm)
    have hmax : ¬ ∃ M : ↥(c.classOf x), IsMax M := fun ⟨M, hM⟩ ↦
      not_isMax M.1 ((galaxyClass_isMax_iff x M).mp hM)
    obtain ⟨e⟩ := galaxyClass_orderIso_int x hmin hmax
    have e0 : c.quotientOrderHom.fiber q ≃o c.quotientOrderHom.fiber (c.mk x) :=
      hx ▸ OrderIso.refl _
    exact ⟨e0.trans ((c.fiberOrderIsoClassOf x).trans e)⟩
  let eFib : ∀ q : GalaxyQuotient α, c.quotientOrderHom.fiber q ≃o ℤ :=
    fun q ↦ Classical.choice (hfiber q)
  exact ⟨(c.fiberSigmaOrderIso.trans
    (OrderIso.sigmaLexCongr (OrderIso.refl (GalaxyQuotient α)) eFib)).trans
    (OrderIso.sigmaLexProdLex (GalaxyQuotient α) ℤ)⟩

private theorem isLowerSet_galaxyClass_bot {α : Type*} [LinearOrder α] [SuccOrder α]
    [OrderBot α] : IsLowerSet ((galaxyCondensation α).classOf (⊥ : α)) := fun _ _ hzy hy ↦
  ((galaxyCondensation α).ordConnected_classOf ⊥).out
    ((galaxyCondensation α).mem_classOf_self ⊥) hy ⟨bot_le, hzy⟩

private theorem isUpperSet_galaxyClass_top {α : Type*} [LinearOrder α] [SuccOrder α]
    [OrderTop α] : IsUpperSet ((galaxyCondensation α).classOf (⊤ : α)) := fun _ _ hyz hy ↦
  ((galaxyCondensation α).ordConnected_classOf ⊤).out
    hy ((galaxyCondensation α).mem_classOf_self ⊤) ⟨hyz, le_top⟩

private theorem compl_galaxyClass_succ_mem {α : Type*} [LinearOrder α] [SuccOrder α]
    {x y : α} (hy : y ∈ ((galaxyCondensation α).classOf x)ᶜ) :
    Order.succ y ∈ ((galaxyCondensation α).classOf x)ᶜ := fun hmem ↦
  hy (galaxyRel_trans hmem (galaxyRel_symm (galaxyRel_succ y)))

private theorem compl_galaxyClass_pred_mem {α : Type*} [LinearOrder α] [SuccOrder α]
    [PredOrder α] {x y : α} (hy : y ∈ ((galaxyCondensation α).classOf x)ᶜ) :
    Order.pred y ∈ ((galaxyCondensation α).classOf x)ᶜ := fun hmem ↦
  hy (galaxyRel_trans hmem (galaxyRel_symm (galaxyRel_pred y)))

private def emptyProdLexSumLexOrderIso {α : Type*} [Preorder α] {E : Type*} [IsEmpty E]
    [Preorder E] : (E ×ₗ ℤ) ⊕ₗ α ≃o α where
  toFun p := match ofLex p with
    | Sum.inl e => isEmptyElim (ofLex e).1
    | Sum.inr a => a
  invFun a := toLex (Sum.inr a)
  left_inv p := by
    obtain ⟨s, rfl⟩ := toLex.surjective p
    rcases s with e | a
    · exact isEmptyElim (ofLex e).1
    · rfl
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    obtain ⟨s, rfl⟩ := toLex.surjective p
    obtain ⟨t, rfl⟩ := toLex.surjective q
    rcases s with e | a
    · exact isEmptyElim (ofLex e).1
    · rcases t with e' | b
      · exact isEmptyElim (ofLex e').1
      · exact Sum.Lex.inr_le_inr_iff.symm

/-- Global order-type classification with a bottom element and no maximum: `α` is either
order-isomorphic to `ℕ` or to `ℕ ⊕ₗ (L ×ₗ ℤ)` for a linear order `L`. -/
theorem orderIso_nat_or_nat_sumLex_prodLex_int {α : Type u} [LinearOrder α] [SuccOrder α]
    [PredOrder α] [OrderBot α] [NoMaxOrder α] :
    Nonempty (α ≃o ℕ) ∨
      ∃ (L : Type u) (_ : LinearOrder L), Nonempty (α ≃o ℕ ⊕ₗ (L ×ₗ ℤ)) := by
  let c := galaxyCondensation α
  let H : Set α := c.classOf (⊥ : α)
  have hH : IsLowerSet H := isLowerSet_galaxyClass_bot
  by_cases hall : ∀ x : α, x ∈ H
  · have : IsSuccArchimedean α :=
      ⟨fun {a b} hab ↦ exists_succ_iterate_of_galaxyRel_le
        (galaxyRel_trans (galaxyRel_symm (hall a)) (hall b)) hab⟩
    exact Or.inl ⟨orderIsoNatOfLinearSuccPredArch⟩
  · right
    obtain ⟨eH⟩ := galaxyClass_orderIso_nat (⊥ : α)
      ⟨⟨⊥, galaxyRel_refl ⊥⟩, fun a _ ↦ bot_le⟩
      (fun ⟨M, hM⟩ ↦ not_isMax M.1 ((galaxyClass_isMax_iff ⊥ M).mp hM))
    have : Set.OrdConnected Hᶜ := hH.compl.ordConnected
    have : NoMaxOrder ↥(Hᶜ) := ⟨fun a ↦ ⟨Order.succ a, Order.lt_succ_of_not_isMax fun hmax ↦ by
      have hcoe : (Order.succ a).1 = Order.succ a.1 :=
        coe_succ_of_mem (compl_galaxyClass_succ_mem a.2)
      exact not_isMax a.1 (Order.succ_eq_iff_isMax.mp
        (hcoe ▸ congrArg Subtype.val hmax.succ_eq))⟩⟩
    have : NoMinOrder ↥(Hᶜ) := ⟨fun a ↦ ⟨Order.pred a, Order.pred_lt_of_not_isMin fun hmin ↦ by
      have hcoe : (Order.pred a).1 = Order.pred a.1 :=
        coe_pred_of_mem (compl_galaxyClass_pred_mem a.2)
      have hbot : a.1 = ⊥ :=
        (Order.pred_eq_iff_isMin.mp (hcoe ▸ congrArg Subtype.val hmin.pred_eq)).eq_bot
      exact a.2 (hbot ▸ galaxyRel_refl ⊥)⟩⟩
    obtain ⟨eC⟩ := orderIso_galaxyQuotient_prodLex_int (α := ↥(Hᶜ))
    exact ⟨GalaxyQuotient ↥(Hᶜ), inferInstance,
      ⟨(PaperLib.IsLowerSet.sumLexComplOrderIso hH).trans (OrderIso.sumLexCongr eH eC)⟩⟩

/-- Global order-type classification with a top element and no minimum: `α` is either
order-isomorphic to `ℕᵒᵈ` or to `(L ×ₗ ℤ) ⊕ₗ ℕᵒᵈ` for a linear order `L`. -/
theorem orderIso_natDual_or_prodLex_int_sumLex_natDual {α : Type u} [LinearOrder α] [SuccOrder α]
    [PredOrder α] [NoMinOrder α] [OrderTop α] :
    Nonempty (α ≃o ℕᵒᵈ) ∨
      ∃ (L : Type u) (_ : LinearOrder L), Nonempty (α ≃o (L ×ₗ ℤ) ⊕ₗ ℕᵒᵈ) := by
  let c := galaxyCondensation α
  let T : Set α := c.classOf (⊤ : α)
  have hT : IsUpperSet T := isUpperSet_galaxyClass_top
  by_cases hall : ∀ x : α, x ∈ T
  · have : IsSuccArchimedean α :=
      ⟨fun {a b} hab ↦ exists_succ_iterate_of_galaxyRel_le
        (galaxyRel_trans (galaxyRel_symm (hall a)) (hall b)) hab⟩
    exact Or.inl ⟨orderIsoDualNatOfLinearSuccPredArch⟩
  · right
    obtain ⟨eT⟩ := galaxyClass_orderIso_natDual (⊤ : α)
      (fun ⟨m, hm⟩ ↦ not_isMin m.1 ((galaxyClass_isMin_iff ⊤ m).mp hm))
      ⟨⟨⊤, galaxyRel_refl ⊤⟩, fun a _ ↦ le_top⟩
    have : Set.OrdConnected Tᶜ := hT.compl.ordConnected
    have : NoMaxOrder ↥(Tᶜ) := ⟨fun a ↦ ⟨Order.succ a, Order.lt_succ_of_not_isMax fun hmax ↦ by
      have hcoe : (Order.succ a).1 = Order.succ a.1 :=
        coe_succ_of_mem (compl_galaxyClass_succ_mem a.2)
      have htop : a.1 = ⊤ :=
        (Order.succ_eq_iff_isMax.mp (hcoe ▸ congrArg Subtype.val hmax.succ_eq)).eq_top
      exact a.2 (htop ▸ galaxyRel_refl ⊤)⟩⟩
    have : NoMinOrder ↥(Tᶜ) := ⟨fun a ↦ ⟨Order.pred a, Order.pred_lt_of_not_isMin fun hmin ↦ by
      have hcoe : (Order.pred a).1 = Order.pred a.1 :=
        coe_pred_of_mem (compl_galaxyClass_pred_mem a.2)
      exact not_isMin a.1 (Order.pred_eq_iff_isMin.mp
        (hcoe ▸ congrArg Subtype.val hmin.pred_eq))⟩⟩
    obtain ⟨eC⟩ := orderIso_galaxyQuotient_prodLex_int (α := ↥(Tᶜ))
    exact ⟨GalaxyQuotient ↥(Tᶜ), inferInstance,
      ⟨(PaperLib.IsUpperSet.complSumLexOrderIso hT).trans (OrderIso.sumLexCongr eC eT)⟩⟩

/-- Global order-type classification of bounded discrete linear orders: every bounded `SuccOrder`
and `PredOrder` linear order is either finite (`≃o Fin n`) or order-isomorphic to
`ℕ ⊕ₗ (L ×ₗ ℤ) ⊕ₗ ℕᵒᵈ` for some linear order `L` (possibly empty). -/
theorem orderIso_fin_or_nat_sumLex_prodLex_int_sumLex_natDual {α : Type u} [LinearOrder α]
    [SuccOrder α] [PredOrder α] [BoundedOrder α] :
    (∃ n : ℕ, Nonempty (α ≃o Fin n)) ∨
      ∃ (L : Type u) (_ : LinearOrder L), Nonempty (α ≃o ℕ ⊕ₗ (L ×ₗ ℤ) ⊕ₗ ℕᵒᵈ) := by
  let c := galaxyCondensation α
  by_cases hbt : GalaxyRel (⊥ : α) ⊤
  · left
    have hall : ∀ x : α, GalaxyRel (⊥ : α) x := fun x ↦
      (c.ordConnected_classOf ⊥).out (galaxyRel_refl ⊥) hbt ⟨bot_le, le_top⟩
    have : IsSuccArchimedean α :=
      ⟨fun {a b} hab ↦ exists_succ_iterate_of_galaxyRel_le
        (galaxyRel_trans (galaxyRel_symm (hall a)) (hall b)) hab⟩
    let e := orderIsoRangeOfLinearSuccPredArch (ι := α)
    exact ⟨(toZ (⊥ : α) ⊤).toNat + 1, ⟨e.trans (finsetRangeOrderIsoFin _)⟩⟩
  · right
    let H : Set α := c.classOf (⊥ : α)
    have hH : IsLowerSet H := isLowerSet_galaxyClass_bot
    obtain ⟨eH⟩ := galaxyClass_orderIso_nat (⊥ : α)
      ⟨⟨⊥, galaxyRel_refl ⊥⟩, fun a _ ↦ bot_le⟩
      (fun ⟨M, hM⟩ ↦ hbt (((galaxyClass_isMax_iff ⊥ M).mp hM).eq_top ▸ M.2))
    have : Set.OrdConnected Hᶜ := hH.compl.ordConnected
    have : OrderTop ↥(Hᶜ) := { top := ⟨⊤, hbt⟩, le_top := fun _ ↦ le_top }
    have : NoMinOrder ↥(Hᶜ) := ⟨fun a ↦ ⟨Order.pred a, Order.pred_lt_of_not_isMin fun hmin ↦ by
      have hcoe : (Order.pred a).1 = Order.pred a.1 :=
        coe_pred_of_mem (compl_galaxyClass_pred_mem a.2)
      have hbot : a.1 = ⊥ :=
        (Order.pred_eq_iff_isMin.mp (hcoe ▸ congrArg Subtype.val hmin.pred_eq)).eq_bot
      exact a.2 (hbot ▸ galaxyRel_refl ⊥)⟩⟩
    rcases orderIso_natDual_or_prodLex_int_sumLex_natDual (α := ↥(Hᶜ)) with
      hTop | ⟨L, hL, ⟨eTop⟩⟩
    · obtain ⟨eTop⟩ := hTop
      refine ⟨PEmpty.{u + 1}, inferInstance, ⟨?_⟩⟩
      exact (PaperLib.IsLowerSet.sumLexComplOrderIso hH).trans
        (OrderIso.sumLexCongr eH
          (eTop.trans (emptyProdLexSumLexOrderIso (E := PEmpty.{u + 1})).symm))
    · exact ⟨L, hL, ⟨(PaperLib.IsLowerSet.sumLexComplOrderIso hH).trans
        (OrderIso.sumLexCongr eH eTop)⟩⟩

/-! ### 4. Signed step distance cocycles and functoriality -/

private noncomputable def stepCount {α : Type*} [LinearOrder α] [SuccOrder α]
    {a b : α} (h : GalaxyRel a b) (hab : a ≤ b) : ℕ := by
  classical
  exact Nat.find (exists_succ_iterate_of_galaxyRel_le h hab)

private theorem succ_iterate_stepCount {α : Type*} [LinearOrder α] [SuccOrder α]
    {a b : α} (h : GalaxyRel a b) (hab : a ≤ b) :
    Order.succ^[stepCount h hab] a = b := by
  classical
  exact Nat.find_spec (exists_succ_iterate_of_galaxyRel_le h hab)

private theorem stepCount_le_of_eq {α : Type*} [LinearOrder α] [SuccOrder α]
    {a b : α} (h : GalaxyRel a b) (hab : a ≤ b) {n : ℕ} (hn : Order.succ^[n] a = b) :
    stepCount h hab ≤ n := by
  classical
  exact Nat.find_min' (exists_succ_iterate_of_galaxyRel_le h hab) hn

private theorem succ_iterate_lt_of_lt_stepCount {α : Type*} [LinearOrder α] [SuccOrder α]
    {a b : α} (h : GalaxyRel a b) (hab : a ≤ b) {k : ℕ} (hk : k < stepCount h hab) :
    Order.succ^[k] a < b := by
  classical
  by_contra! hle
  obtain ⟨j, hjk, hj⟩ := exists_succ_iterate_le_of_le_of_le_succ_iterate hab hle
  exact (Nat.find_min (exists_succ_iterate_of_galaxyRel_le h hab) (hjk.trans_lt hk)) hj

private theorem stepCount_self {α : Type*} [LinearOrder α] [SuccOrder α] (a : α) :
    stepCount (galaxyRel_refl a) le_rfl = 0 :=
  Nat.eq_zero_of_le_zero (stepCount_le_of_eq (galaxyRel_refl a) le_rfl (n := 0) rfl)

private theorem stepCount_eq_zero_iff {α : Type*} [LinearOrder α] [SuccOrder α]
    {a b : α} (h : GalaxyRel a b) (hab : a ≤ b) : stepCount h hab = 0 ↔ a = b := by
  refine ⟨fun hz ↦ ?_, fun hEq ↦ hEq ▸ stepCount_self a⟩
  have hs := succ_iterate_stepCount h hab
  rw [hz] at hs
  exact hs

private theorem stepCount_add {α : Type*} [LinearOrder α] [SuccOrder α]
    {a b c : α} (h1 : GalaxyRel a b) (h2 : GalaxyRel b c) (hab : a ≤ b) (hbc : b ≤ c) :
    stepCount (galaxyRel_trans h1 h2) (hab.trans hbc) =
      stepCount h1 hab + stepCount h2 hbc := by
  set m := stepCount h1 hab
  set n := stepCount h2 hbc
  have hmn : Order.succ^[m + n] a = c := by
    rw [Nat.add_comm, Function.iterate_add_apply, succ_iterate_stepCount h1 hab,
      succ_iterate_stepCount h2 hbc]
  refine le_antisymm (stepCount_le_of_eq _ _ hmn) ?_
  by_contra! hlt
  set k := stepCount (galaxyRel_trans h1 h2) (hab.trans hbc)
  have hk_eq : Order.succ^[k] a = c := succ_iterate_stepCount _ _
  rcases lt_or_ge k m with hkm | hmk
  · exact ((succ_iterate_lt_of_lt_stepCount h1 hab hkm).trans_le hbc).ne hk_eq
  · have hstep : Order.succ^[k - m] b = c := by
      rw [← succ_iterate_stepCount h1 hab, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hmk, hk_eq]
    exact (succ_iterate_lt_of_lt_stepCount h2 hbc (by omega)).ne hstep

/-- Signed `ℤ`-valued step distance between two elements `a` and `b` in the same galaxy. -/
noncomputable def galaxyDist {α : Type*} [LinearOrder α] [SuccOrder α]
    {a b : α} (h : GalaxyRel a b) : ℤ := by
  classical
  exact if hab : a ≤ b then (stepCount h hab : ℤ)
    else -(stepCount (galaxyRel_symm h) (le_of_not_ge hab) : ℤ)

/-- Partial signed step distance `Option ℤ`, returning `some (galaxyDist h)` when `GalaxyRel a b`
and `none` across distinct galaxies. -/
noncomputable def galaxyDist? {α : Type*} [LinearOrder α] [SuccOrder α] (a b : α) : Option ℤ := by
  classical
  exact if h : GalaxyRel a b then some (galaxyDist h) else none

/-- Evaluation of `galaxyDist?` on galaxy-equivalent elements. -/
@[simp]
theorem galaxyDist?_of_rel {α : Type*} [LinearOrder α] [SuccOrder α] {a b : α}
    (h : GalaxyRel a b) : galaxyDist? a b = some (galaxyDist h) := by
  classical
  simp only [galaxyDist?, h, ↓reduceDIte]

/-- Evaluation of `galaxyDist?` across distinct galaxies. -/
@[simp]
theorem galaxyDist?_of_not_rel {α : Type*} [LinearOrder α] [SuccOrder α] {a b : α}
    (h : ¬ GalaxyRel a b) : galaxyDist? a b = none := by
  classical
  simp only [galaxyDist?, h, ↓reduceDIte]

/-- `galaxyDist? a b` is `some` if and only if `GalaxyRel a b`. -/
@[simp]
theorem galaxyDist?_isSome_iff {α : Type*} [LinearOrder α] [SuccOrder α] {a b : α} :
    (galaxyDist? a b).isSome ↔ GalaxyRel a b := by
  by_cases h : GalaxyRel a b
  · simp only [galaxyDist?_of_rel h, Option.isSome_some, h]
  · simp only [galaxyDist?_of_not_rel h, Option.isSome_none, Bool.false_eq_true, h]

private theorem galaxyDist_of_le {α : Type*} [LinearOrder α] [SuccOrder α]
    {a b : α} (h : GalaxyRel a b) (hab : a ≤ b) :
    galaxyDist h = (stepCount h hab : ℤ) := by
  classical
  simp only [galaxyDist, hab, ↓reduceDIte]

private theorem galaxyDist_of_lt {α : Type*} [LinearOrder α] [SuccOrder α]
    {a b : α} (h : GalaxyRel a b) (hba : b < a) :
    galaxyDist h = -(stepCount (galaxyRel_symm h) hba.le : ℤ) := by
  classical
  simp only [galaxyDist, hba.not_ge, ↓reduceDIte]

/-- The signed step distance from an element to itself is zero. -/
@[simp]
theorem galaxyDist_self {α : Type*} [LinearOrder α] [SuccOrder α] (a : α) :
    galaxyDist (galaxyRel_refl a) = 0 := by
  rw [galaxyDist_of_le _ le_rfl, stepCount_self]
  rfl

/-- Antisymmetry of the signed step distance cocycle. -/
theorem galaxyDist_symm {α : Type*} [LinearOrder α] [SuccOrder α] {a b : α}
    (h : GalaxyRel a b) : galaxyDist (galaxyRel_symm h) = -galaxyDist h := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [galaxyDist_of_le h hab.le, galaxyDist_of_lt (galaxyRel_symm h) hab]
  · simp
  · rw [galaxyDist_of_lt h hba, galaxyDist_of_le (galaxyRel_symm h) hba.le, neg_neg]

/-- `galaxyDist h = 0` iff the two endpoints coincide. -/
theorem galaxyDist_eq_zero_iff {α : Type*} [LinearOrder α] [SuccOrder α] {a b : α}
    (h : GalaxyRel a b) : galaxyDist h = 0 ↔ a = b := by
  rcases le_or_gt a b with hab | hba
  · rw [galaxyDist_of_le h hab, Int.natCast_eq_zero, stepCount_eq_zero_iff h hab]
  · rw [galaxyDist_of_lt h hba, neg_eq_zero, Int.natCast_eq_zero,
      stepCount_eq_zero_iff (galaxyRel_symm h) hba.le]
    exact eq_comm

/-- Nonnegativity of `galaxyDist h` is equivalent to `a ≤ b`. -/
theorem galaxyDist_nonneg_iff {α : Type*} [LinearOrder α] [SuccOrder α] {a b : α}
    (h : GalaxyRel a b) : 0 ≤ galaxyDist h ↔ a ≤ b := by
  rcases le_or_gt a b with hab | hba
  · simp [galaxyDist_of_le h hab, hab]
  · rw [galaxyDist_of_lt h hba]
    have hpos : 0 < stepCount (galaxyRel_symm h) hba.le :=
      Nat.pos_of_ne_zero fun hz ↦ hba.ne ((stepCount_eq_zero_iff _ _).mp hz)
    refine ⟨fun h0 ↦ ?_, fun hab ↦ (hba.not_ge hab).elim⟩
    omega

/-- Strict positivity of `galaxyDist h` is equivalent to `a < b`. -/
theorem galaxyDist_pos_iff {α : Type*} [LinearOrder α] [SuccOrder α] {a b : α}
    (h : GalaxyRel a b) : 0 < galaxyDist h ↔ a < b := by
  simp only [lt_iff_le_and_ne, galaxyDist_nonneg_iff h, ne_comm (a := (0 : ℤ)), ne_eq,
    galaxyDist_eq_zero_iff h]

/-- Stepping to the successor of a non-maximal element increases signed step distance by `1`. -/
theorem galaxyDist_succ {α : Type*} [LinearOrder α] [SuccOrder α] {a : α} (ha : ¬ IsMax a) :
    galaxyDist (galaxyRel_succ a) = 1 := by
  rw [galaxyDist_of_le (galaxyRel_succ a) (Order.le_succ a)]
  have hle : stepCount (galaxyRel_succ a) (Order.le_succ a) ≤ 1 :=
    stepCount_le_of_eq (galaxyRel_succ a) (Order.le_succ a) (n := 1) rfl
  have hne : stepCount (galaxyRel_succ a) (Order.le_succ a) ≠ 0 := fun hz ↦
    (Order.lt_succ_of_not_isMax ha).ne ((stepCount_eq_zero_iff _ _).mp hz)
  have heq : stepCount (galaxyRel_succ a) (Order.le_succ a) = 1 := by omega
  simp [heq]

/-- Stepping to the predecessor of a non-minimal element changes signed step distance by `-1`. -/
theorem galaxyDist_pred {α : Type*} [LinearOrder α] [SuccOrder α] [PredOrder α]
    {a : α} (ha : ¬ IsMin a) : galaxyDist (galaxyRel_pred a) = -1 := by
  have hlt : Order.pred a < a := Order.pred_lt_of_not_isMin ha
  rw [galaxyDist_of_lt (galaxyRel_pred a) hlt]
  have hle : stepCount (galaxyRel_symm (galaxyRel_pred a)) hlt.le ≤ 1 :=
    stepCount_le_of_eq _ _ (n := 1) (Order.succ_pred_of_not_isMin ha)
  have hne : stepCount (galaxyRel_symm (galaxyRel_pred a)) hlt.le ≠ 0 := fun hz ↦
    hlt.ne ((stepCount_eq_zero_iff _ _).mp hz)
  have heq : stepCount (galaxyRel_symm (galaxyRel_pred a)) hlt.le = 1 := by omega
  simp [heq]

/-- Cocycle additivity of signed step distance within a galaxy. -/
theorem galaxyDist_add {α : Type*} [LinearOrder α] [SuccOrder α] {a b c : α}
    (h1 : GalaxyRel a b) (h2 : GalaxyRel b c) :
    galaxyDist (galaxyRel_trans h1 h2) = galaxyDist h1 + galaxyDist h2 := by
  have hord : ∀ {x y z : α} (hx : GalaxyRel x y) (hy : GalaxyRel y z),
      x ≤ y → y ≤ z → galaxyDist (galaxyRel_trans hx hy) = galaxyDist hx + galaxyDist hy := by
    intro x y z hx hy hxy hyz
    rw [galaxyDist_of_le _ (hxy.trans hyz), galaxyDist_of_le _ hxy, galaxyDist_of_le _ hyz,
      stepCount_add hx hy hxy hyz, Nat.cast_add]
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact hord h1 h2 hab hbc
    · rcases le_total a c with hac | hca
      · have h := hord (galaxyRel_trans h1 h2) (galaxyRel_symm h2) hac hcb
        rw [galaxyDist_symm h2] at h
        have _heq : galaxyDist (galaxyRel_trans (galaxyRel_trans h1 h2) (galaxyRel_symm h2)) =
            galaxyDist h1 := rfl
        omega
      · have h := hord (galaxyRel_symm (galaxyRel_trans h1 h2)) h1 hca hab
        rw [galaxyDist_symm (galaxyRel_trans h1 h2)] at h
        have heq : galaxyDist (galaxyRel_trans (galaxyRel_symm (galaxyRel_trans h1 h2)) h1) =
            galaxyDist (galaxyRel_symm h2) := rfl
        rw [heq, galaxyDist_symm h2] at h
        omega
  · rcases le_total b c with hbc | hcb
    · rcases le_total a c with hac | hca
      · have h := hord (galaxyRel_symm h1) (galaxyRel_trans h1 h2) hba hac
        rw [galaxyDist_symm h1] at h
        have _heq : galaxyDist (galaxyRel_trans (galaxyRel_symm h1) (galaxyRel_trans h1 h2)) =
            galaxyDist h2 := rfl
        omega
      · have h := hord h2 (galaxyRel_symm (galaxyRel_trans h1 h2)) hbc hca
        rw [galaxyDist_symm (galaxyRel_trans h1 h2)] at h
        have heq : galaxyDist (galaxyRel_trans h2 (galaxyRel_symm (galaxyRel_trans h1 h2))) =
            galaxyDist (galaxyRel_symm h1) := rfl
        rw [heq, galaxyDist_symm h1] at h
        omega
    · have h := hord (galaxyRel_symm h2) (galaxyRel_symm h1) hcb hba
      rw [galaxyDist_symm h1, galaxyDist_symm h2] at h
      have heq : galaxyDist (galaxyRel_trans (galaxyRel_symm h2) (galaxyRel_symm h1)) =
          galaxyDist (galaxyRel_symm (galaxyRel_trans h1 h2)) := rfl
      rw [heq, galaxyDist_symm (galaxyRel_trans h1 h2)] at h
      omega

private theorem orderIso_map_succ_iterate {α β : Type*} [LinearOrder α] [SuccOrder α]
    [LinearOrder β] [SuccOrder β] (e : α ≃o β) (a : α) (n : ℕ) :
    e (Order.succ^[n] a) = Order.succ^[n] (e a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e.map_succ, ih]

/-- Every order isomorphism preserves and reflects the finite-step galaxy relation. -/
theorem succPred_orderIso_preservesGalaxyRel {α β : Type*} [LinearOrder α] [SuccOrder α]
    [LinearOrder β] [SuccOrder β] (e : α ≃o β) {a b : α} :
    GalaxyRel (e a) (e b) ↔ GalaxyRel a b := by
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact Or.inl ⟨n, e.injective (by rw [orderIso_map_succ_iterate, hn])⟩
    · exact Or.inr ⟨n, e.injective (by rw [orderIso_map_succ_iterate, hn])⟩
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact Or.inl ⟨n, by rw [← orderIso_map_succ_iterate, hn]⟩
    · exact Or.inr ⟨n, by rw [← orderIso_map_succ_iterate, hn]⟩

private theorem orderIso_stepCount_eq {α β : Type*} [LinearOrder α] [SuccOrder α]
    [LinearOrder β] [SuccOrder β] (e : α ≃o β) {a b : α}
    (h : GalaxyRel a b) (hab : a ≤ b) :
    stepCount ((succPred_orderIso_preservesGalaxyRel e).mpr h) (e.monotone hab) =
      stepCount h hab := by
  refine le_antisymm ?_ ?_
  · exact stepCount_le_of_eq _ _ (by rw [← orderIso_map_succ_iterate, succ_iterate_stepCount h hab])
  · exact stepCount_le_of_eq _ _ (e.injective (by
      rw [orderIso_map_succ_iterate, succ_iterate_stepCount]))

/-- Every order isomorphism preserves the signed step distance cocycle `galaxyDist`. -/
theorem succPred_orderIso_preservesGalaxyDist {α β : Type*} [LinearOrder α] [SuccOrder α]
    [LinearOrder β] [SuccOrder β] (e : α ≃o β) {a b : α} (h : GalaxyRel a b) :
    galaxyDist ((succPred_orderIso_preservesGalaxyRel e).mpr h) = galaxyDist h := by
  rcases le_or_gt a b with hab | hba
  · rw [galaxyDist_of_le _ (e.monotone hab), galaxyDist_of_le h hab,
      orderIso_stepCount_eq e h hab]
  · rw [galaxyDist_of_lt _ (e.strictMono hba), galaxyDist_of_lt h hba]
    exact congrArg (fun k : ℕ ↦ -(k : ℤ)) (orderIso_stepCount_eq e (galaxyRel_symm h) hba.le)

/-- Every order isomorphism preserves the `Option ℤ`-valued partial distance `galaxyDist?`. -/
theorem succPred_orderIso_preservesGalaxyDist? {α β : Type*} [LinearOrder α] [SuccOrder α]
    [LinearOrder β] [SuccOrder β] (e : α ≃o β) (a b : α) :
    galaxyDist? (e a) (e b) = galaxyDist? a b := by
  by_cases h : GalaxyRel a b
  · have he : GalaxyRel (e a) (e b) := (succPred_orderIso_preservesGalaxyRel e).mpr h
    rw [galaxyDist?_of_rel he, galaxyDist?_of_rel h, succPred_orderIso_preservesGalaxyDist e h]
  · have he : ¬ GalaxyRel (e a) (e b) := fun h' ↦
      h ((succPred_orderIso_preservesGalaxyRel e).mp h')
    rw [galaxyDist?_of_not_rel he, galaxyDist?_of_not_rel h]

/-- Functorial order isomorphism `GalaxyQuotient α ≃o GalaxyQuotient β` induced by `e : α ≃o β`. -/
noncomputable def orderIsoGalaxyQuotientCongr {α β : Type*} [LinearOrder α] [SuccOrder α]
    [LinearOrder β] [SuccOrder β] (e : α ≃o β) : GalaxyQuotient α ≃o GalaxyQuotient β :=
  (galaxyCondensation α).quotientOrderIsoOfSurjective
    ((galaxyCondensation β).quotientOrderHom.comp e.toOrderEmbedding.toOrderHom)
    (fun q ↦ by
      obtain ⟨y, rfl⟩ := (galaxyCondensation β).surjective_mk q
      exact ⟨e.symm y, by simp⟩)
    (fun x y ↦ by
      change GalaxyRel x y ↔ (galaxyCondensation β).mk (e x) = (galaxyCondensation β).mk (e y)
      rw [(galaxyCondensation β).mk_eq_mk_iff, galaxyCondensation_rel_iff,
        succPred_orderIso_preservesGalaxyRel e])

/-- Action of `orderIsoGalaxyQuotientCongr` on galaxy classes. -/
@[simp]
theorem orderIsoGalaxyQuotientCongr_apply {α β : Type*} [LinearOrder α] [SuccOrder α]
    [LinearOrder β] [SuccOrder β] (e : α ≃o β) (x : α) :
    orderIsoGalaxyQuotientCongr e (galaxyMk x) = galaxyMk (e x) := by rfl

/-- `orderIsoGalaxyQuotientCongr` commutes with `OrderIso.symm`. -/
theorem orderIsoGalaxyQuotientCongr_symm {α β : Type*} [LinearOrder α] [SuccOrder α]
    [LinearOrder β] [SuccOrder β] (e : α ≃o β) :
    (orderIsoGalaxyQuotientCongr e).symm = orderIsoGalaxyQuotientCongr e.symm := by
  ext q
  induction q using (galaxyCondensation β).ind with
  | h y =>
    apply (orderIsoGalaxyQuotientCongr e).injective
    rw [OrderIso.apply_symm_apply]
    change galaxyMk y = orderIsoGalaxyQuotientCongr e (orderIsoGalaxyQuotientCongr e.symm
      (galaxyMk y))
    simp

/-- `orderIsoGalaxyQuotientCongr` sends the identity to the identity. -/
theorem orderIsoGalaxyQuotientCongr_refl {α : Type*} [LinearOrder α] [SuccOrder α] :
    orderIsoGalaxyQuotientCongr (OrderIso.refl α) = OrderIso.refl (GalaxyQuotient α) := by
  ext q
  induction q using (galaxyCondensation α).ind with
  | h x => rfl

/-- `orderIsoGalaxyQuotientCongr` preserves composition of order isomorphisms. -/
theorem orderIsoGalaxyQuotientCongr_trans {α β γ : Type*} [LinearOrder α] [SuccOrder α]
    [LinearOrder β] [SuccOrder β] [LinearOrder γ] [SuccOrder γ]
    (e₁ : α ≃o β) (e₂ : β ≃o γ) :
    orderIsoGalaxyQuotientCongr (e₁.trans e₂) =
      (orderIsoGalaxyQuotientCongr e₁).trans (orderIsoGalaxyQuotientCongr e₂) := by
  ext q
  induction q using (galaxyCondensation α).ind with
  | h x => rfl

/-! ### 5. Discrete intermediate-value, fixed-point, and crossing theorems -/

/-- Discrete intermediate-value theorem on a finite-step interval `[a, b]` within a single galaxy:
any map `f : α → β` with upward step bound `f (succ x) ≤ succ (f x)` on `[a, b)` attains every
value `y` between `f a` and `f b`. -/
theorem discreteIVT_of_le_succ {α β : Type*} [LinearOrder α] [SuccOrder α]
    [LinearOrder β] [SuccOrder β] {a b : α} (hab : a ≤ b) (hrel : GalaxyRel a b)
    {f : α → β} {y : β}
    (hstep : ∀ x ∈ Set.Ico a b, f (Order.succ x) ≤ Order.succ (f x))
    (ha : f a ≤ y) (hb : y ≤ f b) :
    ∃ c ∈ Set.Icc a b, f c = y := by
  let n := stepCount hrel hab
  have hnb : Order.succ^[n] a = b := succ_iterate_stepCount hrel hab
  have hnat : ∃ i ∈ Set.Icc 0 n, f (Order.succ^[i] a) = y := by
    refine Nat.exists_mem_Icc_eq_of_le_succ (f := fun k ↦ f (Order.succ^[k] a)) (Nat.zero_le n)
      ?_ ha (hnb.symm ▸ hb)
    intro i _ hi
    rw [Function.iterate_succ_apply']
    exact hstep (Order.succ^[i] a)
      ⟨Order.le_succ_iterate i a, succ_iterate_lt_of_lt_stepCount hrel hab hi⟩
  obtain ⟨i, hi, hfi⟩ := hnat
  refine ⟨Order.succ^[i] a, ⟨Order.le_succ_iterate i a, ?_⟩, hfi⟩
  have hmono : Order.succ^[i] a ≤ Order.succ^[n] a := by
    have : Order.succ^[n - i] (Order.succ^[i] a) = Order.succ^[n] a := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.2]
    exact this ▸ Order.le_succ_iterate (n - i) (Order.succ^[i] a)
  exact hnb ▸ hmono

/-- Discrete crossing theorem on a finite-step interval `[a, b]` in a single galaxy: if `f`
satisfies the upward 1-Lipschitz step bound `f (succ x) ≤ succ (f x)` on `[a, b)`, `g` is
step-nondecreasing (`g x ≤ g (succ x)`) on `[a, b)`, and `f a ≤ g a` while `g b ≤ f b`, then `f`
and `g` meet at some `c ∈ Set.Icc a b`. -/
theorem discreteCrossing_of_le_succ {α β : Type*} [LinearOrder α] [SuccOrder α]
    [LinearOrder β] [SuccOrder β] {a b : α} (hab : a ≤ b) (hrel : GalaxyRel a b)
    {f g : α → β}
    (hf : ∀ x ∈ Set.Ico a b, f (Order.succ x) ≤ Order.succ (f x))
    (hg : ∀ x ∈ Set.Ico a b, g x ≤ g (Order.succ x))
    (ha : f a ≤ g a) (hb : g b ≤ f b) :
    ∃ c ∈ Set.Icc a b, f c = g c := by
  classical
  let n := stepCount hrel hab
  have hnb : Order.succ^[n] a = b := succ_iterate_stepCount hrel hab
  have hex : ∃ k : ℕ, k ≤ n ∧ g (Order.succ^[k] a) ≤ f (Order.succ^[k] a) :=
    ⟨n, le_rfl, hnb.symm ▸ hb⟩
  set k := Nat.find hex
  obtain ⟨hkn, hgk⟩ : k ≤ n ∧ g (Order.succ^[k] a) ≤ f (Order.succ^[k] a) := Nat.find_spec hex
  have hmem : Order.succ^[k] a ∈ Set.Icc a b := by
    refine ⟨Order.le_succ_iterate k a, ?_⟩
    have : Order.succ^[n - k] (Order.succ^[k] a) = b := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkn, hnb]
    exact this ▸ Order.le_succ_iterate (n - k) (Order.succ^[k] a)
  refine ⟨Order.succ^[k] a, hmem, ?_⟩
  cases hk : k with
  | zero =>
    rw [hk] at hgk
    exact le_antisymm ha hgk
  | succ j =>
    have hjn : j < n := by omega
    have hj_not : ¬ (j ≤ n ∧ g (Order.succ^[j] a) ≤ f (Order.succ^[j] a)) :=
      Nat.find_min hex (by omega)
    have hlt : f (Order.succ^[j] a) < g (Order.succ^[j] a) :=
      not_le.mp fun hle ↦ hj_not ⟨hjn.le, hle⟩
    have hjIco : Order.succ^[j] a ∈ Set.Ico a b :=
      ⟨Order.le_succ_iterate j a, succ_iterate_lt_of_lt_stepCount hrel hab hjn⟩
    have hsucc_le : f (Order.succ (Order.succ^[j] a)) ≤ g (Order.succ (Order.succ^[j] a)) :=
      (hf _ hjIco).trans ((Order.succ_le_of_lt hlt).trans (hg _ hjIco))
    rw [hk] at hgk
    rw [Function.iterate_succ_apply'] at hgk ⊢
    exact le_antisymm hsucc_le hgk

/-- Discrete fixed-point theorem on a finite-step interval `[a, b]` in a single galaxy for any
step-nondecreasing map `f : α → α` satisfying `a ≤ f a` and `f b ≤ b`. -/
theorem discreteFixedPoint_of_le_succ {α : Type*} [LinearOrder α] [SuccOrder α]
    {a b : α} (hab : a ≤ b) (hrel : GalaxyRel a b) {f : α → α}
    (hf : ∀ x ∈ Set.Ico a b, f x ≤ f (Order.succ x))
    (ha : a ≤ f a) (hb : f b ≤ b) :
    ∃ c ∈ Set.Icc a b, f c = c := by
  obtain ⟨c, hc, hEq⟩ := discreteCrossing_of_le_succ (f := id) (g := f) hab hrel
    (fun _ _ ↦ le_rfl) hf ha hb
  exact ⟨c, hc, hEq.symm⟩

/-- Discrete Knaster-Tarski fixed-point theorem on a finite-step interval `[a, b]` in a single
galaxy for a globally monotone map `f : α → α` with `a ≤ f a` and `f b ≤ b`. -/
theorem discreteFixedPoint_of_monotone {α : Type*} [LinearOrder α] [SuccOrder α]
    {a b : α} (hab : a ≤ b) (hrel : GalaxyRel a b) {f : α → α}
    (hf : Monotone f) (ha : a ≤ f a) (hb : f b ≤ b) :
    ∃ c ∈ Set.Icc a b, f c = c :=
  discreteFixedPoint_of_le_succ hab hrel (fun x _ ↦ hf (Order.le_succ x)) ha hb

/-- Concrete non-vacuity witness on `Fin 2` exercising `discreteCrossing_of_le_succ` and
`discreteFixedPoint_of_monotone`. -/
private theorem finTwo_discreteCrossing_witness :
    ∃ c ∈ Set.Icc (0 : Fin 2) 1, (id : Fin 2 → Fin 2) c = (fun _ ↦ (1 : Fin 2)) c :=
  discreteCrossing_of_le_succ (a := (0 : Fin 2)) (b := (1 : Fin 2))
    (by decide) (Or.inl ⟨1, by decide⟩)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (by decide) (by decide)

/-- Concrete strict sign-flip crossing witness on `ℤ`: `f x = x` and `g x = 1` strictly cross on
`[0, 2]` with `f 0 < g 0`, `g 2 < f 2`, and unique crossing point `c = 1`. -/
private theorem int_discreteCrossing_witness :
    (0 : ℤ) < 1 ∧ (1 : ℤ) < 2 ∧
      ∃ c ∈ Set.Icc (0 : ℤ) 2, (id : ℤ → ℤ) c = (fun _ ↦ (1 : ℤ)) c :=
  ⟨by decide, by decide,
    discreteCrossing_of_le_succ (a := (0 : ℤ)) (b := (2 : ℤ))
      (by decide) (Or.inl ⟨2, by decide⟩)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (by decide) (by decide)⟩

/-- Sharpness witness on `Fin 2`: an antitone involution `0 ↦ 1, 1 ↦ 0` satisfies `0 ≤ f 0` and
`f 1 ≤ 1` yet admits no fixed point, demonstrating that monotonicity cannot be relaxed. -/
theorem exists_antitone_no_fixedPoint_finTwo :
    ∃ f : Fin 2 → Fin 2, Antitone f ∧ (0 : Fin 2) ≤ f 0 ∧ f 1 ≤ 1 ∧ ∀ x : Fin 2, f x ≠ x :=
  ⟨fun x ↦ if x = 0 then 1 else 0, by decide, by decide, by decide, by decide⟩

end PaperLib.Order.FerrersEtaAlphaSucc
