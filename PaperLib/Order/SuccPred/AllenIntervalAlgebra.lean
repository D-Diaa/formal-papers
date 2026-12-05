module

public import PaperLib.Algebra.Universal.RelationAlgebra.Basic
public import PaperLib.Order.SuccPred.OrbitalDecomposition

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.SuccPred.Limit
import Mathlib.Order.SuccPred.LinearLocallyFinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Order

/-!
# Orbital `ℤ`-Galaxy Condensation, Dedekind Completeness, and Allen's Interval Relation Algebra

Formalizes three connected pillars for linear `SuccPred` orders and interval relation algebras,
verified in Lean with standard Lean axioms:

1. **Orbital `ℤ`-Galaxy Decomposition**: `SuccOrder`/`PredOrder` and Archimedean properties on
   `Orbit L c`, `succPredLinearOrder_orbitalGalaxy_zIso`, and `IsSuccArchimedean L` criteria.
2. **Dedekind Completeness**: `IsDedekindComplete`, `discreteOrder_dedekindComplete_iff_finite`,
   `discreteOrder_noEndpoints_dedekindComplete_iff`, and witnesses `ℤ`, `Fin 2 ×ₗ ℤ`, `ℕ ⊕ₗ ℕᵒᵈ`.
3. **Allen's 13-Atom Algebra & Endpoint-Convex Closure**: `StrictInterval`, `AllenAtom`,
   `AllenRelation` (`RelationAlgebra`/`IsIntegral`), dense representation, `ℤ` counterexample,
   `allenThirteenRelations_compositionTable_assoc`, and `IsEndpointConvex` subalgebra closure.
-/

public section
namespace PaperLib.Order.SimplificationHausdorffAllen

/-! ### Section 1: Orbital `ℤ`-Galaxy Decomposition (`SuccOrder` + `PredOrder`) -/
section OrbitalGalaxy
open PaperLib.Order.CantorSuccMacNeille

/-- Explicit `SuccOrder` structure on an orbital fiber `Orbit L c`. -/
@[expose, instance_reducible] def orbitSuccOrder (L : Type*) [LinearOrder L] [SuccOrder L]
    (c : Quotient (finiteOrbitEquiv L)) : SuccOrder (Orbit L c) where
  succ x := ⟨Order.succ x.1, by rw [finiteOrbitMk_succ, x.2]⟩
  le_succ x := Order.le_succ x.1
  max_of_succ_le {x} hx y hy := Order.max_of_succ_le hx hy
  succ_le_of_lt {x y} hxy := Order.succ_le_of_lt hxy

/-- Explicit `PredOrder` structure on an orbital fiber `Orbit L c`. -/
@[expose, instance_reducible] def orbitPredOrder (L : Type*) [LinearOrder L] [SuccOrder L]
    [PredOrder L] (c : Quotient (finiteOrbitEquiv L)) : PredOrder (Orbit L c) where
  pred x := ⟨Order.pred x.1, by rw [finiteOrbitMk_pred, x.2]⟩
  pred_le x := Order.pred_le x.1
  min_of_le_pred {x} hx y hy := Order.min_of_le_pred hx hy
  le_pred_of_lt {x y} hxy := Order.le_pred_of_lt hxy

@[simp] theorem orbitSuccOrder_succ_coe {L : Type*} [LinearOrder L] [SuccOrder L]
    (c : Quotient (finiteOrbitEquiv L)) (x : Orbit L c) :
    ((orbitSuccOrder L c).succ x).1 = Order.succ x.1 := rfl

@[simp] theorem orbitPredOrder_pred_coe {L : Type*} [LinearOrder L] [SuccOrder L] [PredOrder L]
    (c : Quotient (finiteOrbitEquiv L)) (x : Orbit L c) :
    ((orbitPredOrder L c).pred x).1 = Order.pred x.1 := rfl

private theorem le_succ_iterate_self_local {L : Type*} [Preorder L] [SuccOrder L]
    (n : ℕ) (x : L) : x ≤ Order.succ^[n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (Order.le_succ _)

private theorem pred_iterate_le_self_local {L : Type*} [Preorder L] [PredOrder L]
    (n : ℕ) (x : L) : Order.pred^[n] x ≤ x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (Order.pred_le _).trans ih

/-- Every orbital fiber `Orbit L c` is `IsSuccArchimedean` with respect to `orbitSuccOrder`. -/
theorem isSuccArchimedean_orbit (L : Type*) [LinearOrder L] [SuccOrder L]
    (c : Quotient (finiteOrbitEquiv L)) :
    @IsSuccArchimedean (Orbit L c) inferInstance (orbitSuccOrder L c) := by
  let _ : SuccOrder (Orbit L c) := orbitSuccOrder L c
  have hiter : ∀ (k : ℕ) (x : Orbit L c), (Order.succ^[k] x).1 = Order.succ^[k] x.1 := fun k x ↦ by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl
  refine ⟨fun {a b} hab ↦ ?_⟩
  obtain ⟨n, hEq | hEq⟩ :=
    finiteOrbitEquiv_iff_exists_succ_iterate.mp (Quotient.exact (a.2.trans b.2.symm))
  · exact ⟨n, Subtype.ext (by rw [hiter]; exact hEq.symm)⟩
  · exact ⟨0, Subtype.ext (le_antisymm hab (hEq ▸ le_succ_iterate_self_local n b.1))⟩

/-- Every orbital fiber `Orbit L c` is `IsPredArchimedean` with respect to `orbitPredOrder`. -/
theorem isPredArchimedean_orbit (L : Type*) [LinearOrder L] [SuccOrder L] [PredOrder L]
    (c : Quotient (finiteOrbitEquiv L)) :
    @IsPredArchimedean (Orbit L c) inferInstance (orbitPredOrder L c) := by
  let _ : PredOrder (Orbit L c) := orbitPredOrder L c
  have hiter : ∀ (k : ℕ) (x : Orbit L c), (Order.pred^[k] x).1 = Order.pred^[k] x.1 := fun k x ↦ by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl
  refine ⟨fun {a b} hab ↦ ?_⟩
  obtain ⟨n, hEq | hEq⟩ :=
    finiteOrbitEquiv_iff_exists_pred_iterate.mp (Quotient.exact (a.2.trans b.2.symm))
  · exact ⟨0, Subtype.ext (le_antisymm (hEq ▸ pred_iterate_le_self_local n a.1) hab)⟩
  · exact ⟨n, Subtype.ext (by rw [hiter]; exact hEq.symm)⟩

/-- Every endless linear successor-predecessor order decomposes lexicographically as
`Quotient (finiteOrbitEquiv L) ×ₗ ℤ`, with every orbital galaxy order-isomorphic to `ℤ`. -/
theorem succPredLinearOrder_orbitalGalaxy_zIso
    (L : Type*) [LinearOrder L] [SuccOrder L] [PredOrder L] [NoMinOrder L] [NoMaxOrder L] :
    Nonempty (L ≃o (Quotient (PaperLib.Order.CantorSuccMacNeille.finiteOrbitEquiv L) ×ₗ ℤ)) ∧
      ∀ c : Quotient (PaperLib.Order.CantorSuccMacNeille.finiteOrbitEquiv L),
        Nonempty (PaperLib.Order.CantorSuccMacNeille.Orbit L c ≃o ℤ) :=
  ⟨discreteNoEndpoints_equiv_lexWithInt L, fun c ↦ orbit_orderIso_int_of_noEndpoints c⟩

/-- A linear `SuccOrder` is `IsSuccArchimedean` iff its orbital quotient is a subsingleton. -/
theorem isSuccArchimedean_iff_subsingleton_finiteOrbitQuotient
    (L : Type*) [LinearOrder L] [SuccOrder L] :
    IsSuccArchimedean L ↔
      Subsingleton (Quotient (PaperLib.Order.CantorSuccMacNeille.finiteOrbitEquiv L)) := by
  constructor
  · intro hArch; refine ⟨fun c₁ c₂ ↦ Quotient.inductionOn₂ c₁ c₂ fun a b ↦ Quotient.sound ?_⟩
    refine finiteOrbitEquiv_iff_exists_succ_iterate.mpr ?_
    rcases le_total a b with hab | hba
    · obtain ⟨n, hn⟩ := @exists_succ_iterate_of_le _ _ _ hArch _ _ hab; exact ⟨n, Or.inl hn.symm⟩
    · obtain ⟨n, hn⟩ := @exists_succ_iterate_of_le _ _ _ hArch _ _ hba; exact ⟨n, Or.inr hn.symm⟩
  · intro hSub; refine ⟨fun {a b} hab ↦ ?_⟩
    obtain ⟨n, hEq | hEq⟩ := finiteOrbitEquiv_iff_exists_succ_iterate.mp
      (Quotient.exact (hSub.elim (Quotient.mk _ a) (Quotient.mk _ b)))
    · exact ⟨n, hEq.symm⟩
    · exact ⟨0, le_antisymm hab (hEq ▸ le_succ_iterate_self_local n b)⟩

/-- A nonempty endless `IsSuccArchimedean` linear `SuccPred` order is order-isomorphic to `ℤ`. -/
theorem isSuccArchimedean_noEndpoints_orderIso_int
    (L : Type*) [LinearOrder L] [SuccOrder L] [PredOrder L] [NoMinOrder L] [NoMaxOrder L]
    [Nonempty L] [IsSuccArchimedean L] : Nonempty (L ≃o ℤ) := ⟨orderIsoIntOfLinearSuccPredArch⟩

/-- A nonempty endless linear `SuccPred` order is `IsSuccArchimedean` iff isomorphic to `ℤ`. -/
theorem isSuccArchimedean_noEndpoints_iff_nonempty_orderIso_int
    (L : Type*) [LinearOrder L] [SuccOrder L] [PredOrder L] [NoMinOrder L] [NoMaxOrder L]
    [Nonempty L] : IsSuccArchimedean L ↔ Nonempty (L ≃o ℤ) :=
  ⟨fun _ ↦ isSuccArchimedean_noEndpoints_orderIso_int L,
    fun ⟨e⟩ ↦ IsSuccArchimedean.of_orderIso e.symm⟩

end OrbitalGalaxy

/-! ### Section 2: Dedekind Conditional Completeness of `SuccPred` Orders -/
section DedekindCompleteness
open PaperLib.Order.CantorSuccMacNeille

/-- Dedekind conditional completeness: every nonempty subset bounded above has an `IsLUB`. -/
def IsDedekindComplete (L : Type*) [LinearOrder L] : Prop :=
  ∀ S : Set L, S.Nonempty → BddAbove S → ∃ u : L, IsLUB S u

theorem isDedekindComplete_def (L : Type*) [LinearOrder L] :
    IsDedekindComplete L ↔ ∀ S : Set L, S.Nonempty → BddAbove S → ∃ u : L, IsLUB S u := Iff.rfl

/-- Equivalence between supremum and infimum formulations of Dedekind conditional completeness. -/
theorem isDedekindComplete_iff_forall_isGLB (L : Type*) [LinearOrder L] :
    IsDedekindComplete L ↔ ∀ S : Set L, S.Nonempty → BddBelow S → ∃ l : L, IsGLB S l := by
  constructor
  · intro hDC S ⟨s₀, hs₀⟩ ⟨b, hb⟩
    obtain ⟨l, hl⟩ := hDC (lowerBounds S) ⟨b, hb⟩ ⟨s₀, fun x hx ↦ hx hs₀⟩
    exact ⟨l, ⟨fun s hs ↦ hl.2 (fun x hx ↦ hx hs), fun x hx ↦ hl.1 hx⟩⟩
  · intro hGLB S ⟨s₀, hs₀⟩ ⟨b, hb⟩
    obtain ⟨u, hu⟩ := hGLB (upperBounds S) ⟨b, hb⟩ ⟨s₀, fun x hx ↦ hx hs₀⟩
    exact ⟨u, ⟨fun s hs ↦ hu.2 (fun x hx ↦ hx hs), fun x hx ↦ hu.1 hx⟩⟩

/-- Symmetric formulation of Dedekind conditional completeness via both `IsLUB` and `IsGLB`. -/
theorem isDedekindComplete_iff_both (L : Type*) [LinearOrder L] :
    IsDedekindComplete L ↔
      (∀ S : Set L, S.Nonempty → BddAbove S → ∃ u : L, IsLUB S u) ∧
      (∀ S : Set L, S.Nonempty → BddBelow S → ∃ l : L, IsGLB S l) :=
  ⟨fun h ↦ ⟨h, (isDedekindComplete_iff_forall_isGLB L).mp h⟩, fun h ↦ h.1⟩

private theorem not_isDedekindComplete_of_lt_galaxy
    (L : Type*) [LinearOrder L] [SuccOrder L] [PredOrder L] (hDC : IsDedekindComplete L)
    (c₁ c₂ : Quotient (finiteOrbitEquiv L)) (hlt : c₁ < c₂) : False := by
  let S : Set L := {x : L | Quotient.mk (finiteOrbitEquiv L) x ≤ c₁}
  obtain ⟨a, ha⟩ := Quotient.exists_rep c₁; obtain ⟨b, hb⟩ := Quotient.exists_rep c₂
  have hSbdd : BddAbove S := ⟨b, fun x hx ↦ by
    by_contra hbx; have hm := (finiteOrbitMkHom L).monotone (not_le.mp hbx).le
    rw [finiteOrbitMkHom_apply, hb] at hm; exact hlt.not_ge (hm.trans hx)⟩
  obtain ⟨u, hu⟩ := hDC S ⟨a, ha.le⟩ hSbdd
  by_cases huS : u ∈ S
  · have hNotMax : ¬ IsMax u := fun hmax ↦ by
      have hm := (finiteOrbitMkHom L).monotone ((le_total b u).elim id (fun hub ↦ hmax hub))
      rw [finiteOrbitMkHom_apply, hb] at hm; exact hlt.not_ge (hm.trans huS)
    exact (Order.lt_succ_of_not_isMax hNotMax).not_ge (hu.1 (by
      change Quotient.mk (finiteOrbitEquiv L) (Order.succ u) ≤ c₁; rwa [finiteOrbitMk_succ]))
  · have hc₁u : c₁ < Quotient.mk (finiteOrbitEquiv L) u := not_le.mp huS
    have hNotMin : ¬ IsMin u := fun hmin ↦ hc₁u.not_ge (((finiteOrbitMkHom L).monotone
      ((le_total u a).elim id (fun hau ↦ hmin hau))).trans ha.le)
    exact (Order.pred_lt_of_not_isMin hNotMin).not_ge (hu.2 fun x hx ↦ by
      by_contra hxpred; exact hc₁u.not_ge (by
        rw [← finiteOrbitMk_pred u]
        exact ((finiteOrbitMkHom L).monotone (not_le.mp hxpred).le).trans hx))

/-- A linear `SuccOrder`/`PredOrder` is Dedekind complete iff its orbital quotient is
a subsingleton. -/
theorem discreteOrder_dedekindComplete_iff_subsingleton_galaxy
    (L : Type*) [LinearOrder L] [SuccOrder L] [PredOrder L] :
    IsDedekindComplete L ↔
      Subsingleton (Quotient (PaperLib.Order.CantorSuccMacNeille.finiteOrbitEquiv L)) := by
  constructor
  · intro hDC; by_contra hNotSub; rw [not_subsingleton_iff_nontrivial] at hNotSub
    rcases exists_pair_ne (Quotient (finiteOrbitEquiv L)) with ⟨c₁, c₂, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt <;>
      exact not_isDedekindComplete_of_lt_galaxy L hDC _ _ hlt
  · intro hSub S hSne hSbdd
    have _ : IsSuccArchimedean L :=
      (isSuccArchimedean_iff_subsingleton_finiteOrbitQuotient L).mpr hSub
    obtain ⟨u, hu⟩ := hSbdd.exists_isGreatest_of_nonempty hSne; exact ⟨u, hu.isLUB⟩

/-- A linear `SuccOrder`/`PredOrder` is Dedekind complete iff it is `IsSuccArchimedean`. -/
theorem discreteOrder_dedekindComplete_iff_isSuccArchimedean
    (L : Type*) [LinearOrder L] [SuccOrder L] [PredOrder L] :
    IsDedekindComplete L ↔ IsSuccArchimedean L :=
  (discreteOrder_dedekindComplete_iff_subsingleton_galaxy L).trans
    (isSuccArchimedean_iff_subsingleton_finiteOrbitQuotient L).symm

/-- A bounded linear `SuccOrder`/`PredOrder` is Dedekind complete iff it is finite. -/
theorem discreteOrder_dedekindComplete_iff_finite
    (L : Type*) [LinearOrder L] [SuccOrder L] [PredOrder L] [OrderBot L] [OrderTop L] :
    IsDedekindComplete L ↔ Finite L := by
  constructor
  · intro hDC
    have _ : IsSuccArchimedean L := (discreteOrder_dedekindComplete_iff_isSuccArchimedean L).mp hDC
    exact Finite.of_equiv _ (orderIsoRangeOfLinearSuccPredArch (ι := L)).symm.toEquiv
  · intro hFin; let _ : Fintype L := Fintype.ofFinite L
    intro S ⟨x, hx⟩ _; classical
    let F : Finset L := S.toFinite.toFinset
    have hFne : F.Nonempty := ⟨x, S.toFinite.mem_toFinset.mpr hx⟩
    exact ⟨F.max' hFne, ⟨fun y hy ↦ F.le_max' y (S.toFinite.mem_toFinset.mpr hy),
      fun u hu ↦ hu (S.toFinite.mem_toFinset.mp (F.max'_mem hFne))⟩⟩

/-- Bounded companion: a linear `SuccOrder`/`PredOrder` with minimal and maximal elements is
Dedekind complete iff finite. -/
theorem discreteOrder_dedekindComplete_iff_finite_of_isMin_isMax
    (L : Type*) [LinearOrder L] [SuccOrder L] [PredOrder L]
    (hmin : ∃ m : L, IsMin m) (hmax : ∃ M : L, IsMax M) : IsDedekindComplete L ↔ Finite L := by
  rcases hmin with ⟨m, hm⟩; rcases hmax with ⟨M, hM⟩
  let _ : OrderBot L := { bot := m, bot_le := fun x ↦ (le_total m x).elim id (fun hx ↦ hm hx) }
  let _ : OrderTop L := { top := M, le_top := fun x ↦ (le_total x M).elim id (fun hx ↦ hM hx) }
  exact discreteOrder_dedekindComplete_iff_finite L

/-- An endless linear `SuccOrder`/`PredOrder` is Dedekind complete iff empty or isomorphic to
`ℤ`. -/
theorem discreteOrder_noEndpoints_dedekindComplete_iff
    (L : Type*) [LinearOrder L] [SuccOrder L] [PredOrder L] [NoMinOrder L] [NoMaxOrder L] :
    IsDedekindComplete L ↔ IsEmpty L ∨ Nonempty (L ≃o ℤ) := by
  rcases isEmpty_or_nonempty L with hEmp | hNe
  · exact ⟨fun _ ↦ Or.inl hEmp, fun _ S ⟨x, _⟩ _ ↦ (hEmp.false x).elim⟩
  · refine ⟨fun hDC ↦ ?_, ?_⟩
    · have _ : IsSuccArchimedean L :=
        (discreteOrder_dedekindComplete_iff_isSuccArchimedean L).mp hDC
      exact Or.inr (isSuccArchimedean_noEndpoints_orderIso_int L)
    · rintro (hEmp | hIso)
      · exact (hEmp.false hNe.some).elim
      · obtain ⟨e⟩ := hIso
        have _ : IsSuccArchimedean L := IsSuccArchimedean.of_orderIso e.symm
        exact (discreteOrder_dedekindComplete_iff_isSuccArchimedean L).mpr inferInstance

/-- Positive witness: `ℤ` is Dedekind conditionally complete. -/
theorem isDedekindComplete_int : IsDedekindComplete ℤ :=
  (discreteOrder_dedekindComplete_iff_isSuccArchimedean ℤ).mpr inferInstance

/-- Negative witness: `Fin 2 ×ₗ ℤ` has two orbital galaxies and is not Dedekind complete. -/
theorem not_isDedekindComplete_finTwoLexInt : ¬ IsDedekindComplete (Fin 2 ×ₗ ℤ) := by
  let _ := prodLexIntSuccOrder (Fin 2); let _ := prodLexIntPredOrder (Fin 2); intro hDC
  have hSub := (discreteOrder_dedekindComplete_iff_subsingleton_galaxy (Fin 2 ×ₗ ℤ)).mp hDC
  have hEq : Quotient.mk (finiteOrbitEquiv (Fin 2 ×ₗ ℤ)) (toLex ((0 : Fin 2), (0 : ℤ))) =
      Quotient.mk (finiteOrbitEquiv (Fin 2 ×ₗ ℤ)) (toLex ((1 : Fin 2), (0 : ℤ))) := hSub.elim _ _
  exact Fin.zero_ne_one
    ((finiteOrbitEquiv_prodLexInt_iff (0 : Fin 2) (1 : Fin 2) 0 0).mp (Quotient.exact hEq))

/-- Negative witness: `ℕ ⊕ₗ ℕᵒᵈ` is a bounded `SuccPred` order that is not Dedekind complete. -/
theorem not_isDedekindComplete_natSumNatDual : ¬ IsDedekindComplete (ℕ ⊕ₗ ℕᵒᵈ) := by
  intro hDC
  let _ : OrderBot (ℕ ⊕ₗ ℕᵒᵈ) :=
    { bot := toLex (Sum.inl 0)
      bot_le := fun x ↦ by rcases x with n | d <;>
        [exact Sum.Lex.inl_le_inl_iff.mpr (Nat.zero_le n); exact Sum.Lex.inl_le_inr 0 d] }
  let _ : OrderTop (ℕ ⊕ₗ ℕᵒᵈ) :=
    { top := toLex (Sum.inr (OrderDual.toDual 0))
      le_top := fun x ↦ by rcases x with n | d <;>
        [exact Sum.Lex.inl_le_inr n _; exact Sum.Lex.inr_le_inr_iff.mpr (Nat.zero_le _)] }
  have _ : Finite (ℕ ⊕ₗ ℕᵒᵈ) := (discreteOrder_dedekindComplete_iff_finite (ℕ ⊕ₗ ℕᵒᵈ)).mp hDC
  have _ : Finite ℕ := Finite.of_injective (fun n : ℕ ↦ (toLex (Sum.inl n) : ℕ ⊕ₗ ℕᵒᵈ))
    fun _ _ h ↦ Sum.inl.inj (congrArg ofLex h)
  exact not_finite ℕ

end DedekindCompleteness

/-! ### Section 3: Allen's 13-Atom Interval Relation Algebra -/

section AllenAlgebra
open scoped PaperLib

universe u v

/-- A strict closed-endpoint interval `[lo, hi]` with `lo < hi` in a preorder `L`. -/
@[ext]
structure StrictInterval (L : Type u) [Preorder L] : Type u where
  /-- Left endpoint of the interval. -/ lo : L
  /-- Right endpoint of the interval. -/ hi : L
  /-- Strict non-degeneracy condition `lo < hi`. -/ lt : lo < hi

/-- Functorial transport of a `StrictInterval` along an order embedding `L₁ ↪o L₂`. -/
@[expose] def StrictInterval.map {L₁ : Type u} {L₂ : Type v} [Preorder L₁] [Preorder L₂]
    (e : L₁ ↪o L₂) (I : StrictInterval L₁) : StrictInterval L₂ where
  lo := e I.lo; hi := e I.hi; lt := e.lt_iff_lt.mpr I.lt

@[simp] theorem StrictInterval.map_lo {L₁ : Type u} {L₂ : Type v} [Preorder L₁] [Preorder L₂]
    (e : L₁ ↪o L₂) (I : StrictInterval L₁) : (I.map e).lo = e I.lo := rfl

@[simp] theorem StrictInterval.map_hi {L₁ : Type u} {L₂ : Type v} [Preorder L₁] [Preorder L₂]
    (e : L₁ ↪o L₂) (I : StrictInterval L₁) : (I.map e).hi = e I.hi := rfl

/-- Mapping strict intervals along an order embedding is injective. -/
theorem StrictInterval.map_injective {L₁ : Type u} {L₂ : Type v} [Preorder L₁] [Preorder L₂]
    (e : L₁ ↪o L₂) : Function.Injective (StrictInterval.map e) := fun _ _ h ↦ by
  ext <;> [exact e.injective (congrArg StrictInterval.lo h);
    exact e.injective (congrArg StrictInterval.hi h)]

/-- The 13 basic Allen interval relations between strict intervals. -/
inductive AllenAtom : Type
  | before | after | meets | metBy | overlaps | overlappedBy
  | starts | startedBy | during | contains | finishes | finishedBy | eq
  deriving DecidableEq

/-- Explicit list of all 13 Allen interval atoms. -/
@[expose] def AllenAtom.allAtoms : List AllenAtom :=
  [.before, .after, .meets, .metBy, .overlaps, .overlappedBy, .starts, .startedBy,
    .during, .contains, .finishes, .finishedBy, .eq]

@[simp] theorem AllenAtom.mem_allAtoms (a : AllenAtom) : a ∈ AllenAtom.allAtoms := by
  cases a <;> decide

theorem AllenAtom.allAtoms_nodup : AllenAtom.allAtoms.Nodup := by decide

/-- Canonical `Fintype` instance on `AllenAtom` of cardinality 13. -/
instance AllenAtom.instFintype : Fintype AllenAtom where
  elems := ⟨AllenAtom.allAtoms, AllenAtom.allAtoms_nodup⟩; complete := AllenAtom.mem_allAtoms

@[simp] theorem AllenAtom.card_eq_thirteen : Fintype.card AllenAtom = 13 := by decide

/-- Relational converse on the 13 Allen atoms. -/
@[expose] def AllenAtom.converse : AllenAtom → AllenAtom
  | .before => .after | .after => .before | .meets => .metBy | .metBy => .meets
  | .overlaps => .overlappedBy | .overlappedBy => .overlaps | .starts => .startedBy
  | .startedBy => .starts | .during => .contains | .contains => .during
  | .finishes => .finishedBy | .finishedBy => .finishes | .eq => .eq

@[simp] theorem AllenAtom.converse_converse (a : AllenAtom) : a.converse.converse = a := by
  cases a <;> rfl

/-- Four-coordinate endpoint-comparison profile `(cmp a₁ a₂, cmp a₁ b₂, cmp b₁ a₂, cmp b₁ b₂)`. -/
@[expose] def AllenAtom.endpointProfile : AllenAtom → Ordering × Ordering × Ordering × Ordering
  | .before => (.lt, .lt, .lt, .lt) | .after => (.gt, .gt, .gt, .gt)
  | .meets => (.lt, .lt, .eq, .lt) | .metBy => (.gt, .eq, .gt, .gt)
  | .overlaps => (.lt, .lt, .gt, .lt) | .overlappedBy => (.gt, .lt, .gt, .gt)
  | .starts => (.eq, .lt, .gt, .lt) | .startedBy => (.eq, .lt, .gt, .gt)
  | .during => (.gt, .lt, .gt, .lt) | .contains => (.lt, .lt, .gt, .gt)
  | .finishes => (.gt, .lt, .gt, .eq) | .finishedBy => (.lt, .lt, .gt, .eq)
  | .eq => (.eq, .lt, .gt, .eq)

theorem AllenAtom.endpointProfile_injective : Function.Injective AllenAtom.endpointProfile := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

/-- An element of Allen's 13-atom Boolean algebra of interval relations. -/
@[ext]
structure AllenRelation : Type where
  /-- Characteristic predicate selecting the constituent Allen atoms. -/ toFun : AllenAtom → Bool
  deriving DecidableEq

/-- Extensionality characterization of `AllenRelation`. -/
theorem AllenRelation.ext_iff_toFun {R S : AllenRelation} :
    R = S ↔ ∀ a : AllenAtom, R.toFun a = S.toFun a :=
  ⟨fun h a ↦ by rw [h], fun h ↦ AllenRelation.ext (funext h)⟩

/-- Singleton Allen relation supported on a single atom `a`. -/
@[expose] def AllenRelation.singleton (a : AllenAtom) : AllenRelation := ⟨fun x ↦ decide (x = a)⟩

@[simp] theorem AllenRelation.singleton_toFun (a x : AllenAtom) :
    (AllenRelation.singleton a).toFun x = decide (x = a) := rfl

/-- Boolean algebra instance on `AllenRelation`, defined pointwise on `AllenAtom → Bool`. -/
instance AllenRelation.instBooleanAlgebra : BooleanAlgebra AllenRelation where
  le R S := ∀ a : AllenAtom, R.toFun a = true → S.toFun a = true
  lt R S := (∀ a, R.toFun a = true → S.toFun a = true) ∧ ¬ (∀ a, S.toFun a = true →
    R.toFun a = true)
  le_refl _ _ h := h; le_trans _ _ _ h₁ h₂ a ha := h₂ a (h₁ a ha); lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := AllenRelation.ext (funext fun a ↦ Bool.eq_iff_iff.mpr ⟨h₁ a, h₂ a⟩)
  sup R S := ⟨fun a ↦ R.toFun a || S.toFun a⟩
  le_sup_left _ _ _ ha := Bool.or_eq_true _ _ |>.mpr (Or.inl ha)
  le_sup_right _ _ _ ha := Bool.or_eq_true _ _ |>.mpr (Or.inr ha)
  sup_le _ _ _ h₁ h₂ a ha := (Bool.or_eq_true _ _ |>.mp ha).elim (h₁ a) (h₂ a)
  inf R S := ⟨fun a ↦ R.toFun a && S.toFun a⟩
  inf_le_left _ _ _ ha := (Bool.and_eq_true _ _ |>.mp ha).1
  inf_le_right _ _ _ ha := (Bool.and_eq_true _ _ |>.mp ha).2
  le_inf _ _ _ h₁ h₂ a ha := Bool.and_eq_true _ _ |>.mpr ⟨h₁ a ha, h₂ a ha⟩
  le_sup_inf _ _ _ a ha := by
    rcases Bool.and_eq_true _ _ |>.mp ha with ⟨h₁, h₂⟩
    rcases Bool.or_eq_true _ _ |>.mp h₁ with hR | hS
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inl hR)
    · exact (Bool.or_eq_true _ _ |>.mp h₂).elim
        (fun hR ↦ Bool.or_eq_true _ _ |>.mpr (Or.inl hR))
        fun hT ↦ Bool.or_eq_true _ _ |>.mpr (Or.inr (Bool.and_eq_true _ _ |>.mpr ⟨hS, hT⟩))
  compl R := ⟨fun a ↦ !(R.toFun a)⟩; sdiff R S := ⟨fun a ↦ R.toFun a && !(S.toFun a)⟩
  himp R S := ⟨fun a ↦ !(R.toFun a) || S.toFun a⟩; top := ⟨fun _ ↦ true⟩; bot := ⟨fun _ ↦ false⟩
  le_top _ _ _ := rfl; bot_le _ _ h := by cases h
  inf_compl_le_bot R a ha := by
    change (R.toFun a && !(R.toFun a)) = true at ha; cases R.toFun a <;> simp at ha
  top_le_sup_compl R a _ := by
    change (R.toFun a || !(R.toFun a)) = true; cases R.toFun a <;> rfl
  sdiff_eq _ _ := rfl; himp_eq _ _ := AllenRelation.ext (funext fun _ ↦ Bool.or_comm _ _)

@[simp] theorem AllenRelation.bot_toFun (a : AllenAtom) : (⊥ : AllenRelation).toFun a = false := rfl

@[simp] theorem AllenRelation.top_toFun (a : AllenAtom) : (⊤ : AllenRelation).toFun a = true := rfl

@[simp] theorem AllenRelation.sup_toFun (R S : AllenRelation) (a : AllenAtom) :
    (R ⊔ S).toFun a = (R.toFun a || S.toFun a) := rfl

@[simp] theorem AllenRelation.inf_toFun (R S : AllenRelation) (a : AllenAtom) :
    (R ⊓ S).toFun a = (R.toFun a && S.toFun a) := rfl

@[simp] theorem AllenRelation.compl_toFun (R : AllenRelation) (a : AllenAtom) :
    Rᶜ.toFun a = !(R.toFun a) := rfl

@[simp] theorem AllenRelation.sdiff_toFun (R S : AllenRelation) (a : AllenAtom) :
    (R \ S).toFun a = (R.toFun a && !(S.toFun a)) := rfl

theorem AllenRelation.le_iff {R S : AllenRelation} :
    R ≤ S ↔ ∀ a : AllenAtom, R.toFun a = true → S.toFun a = true := Iff.rfl

instance AllenRelation.instOne : One AllenRelation where one := AllenRelation.singleton .eq

instance AllenRelation.instStar : Star AllenRelation where star R := ⟨fun a ↦ R.toFun a.converse⟩

@[simp] theorem AllenRelation.one_toFun (a : AllenAtom) :
    (1 : AllenRelation).toFun a = decide (a = .eq) := rfl

@[simp] theorem AllenRelation.star_toFun (R : AllenRelation) (a : AllenAtom) :
    (star R).toFun a = R.toFun a.converse := rfl

/-- Construct an `AllenRelation` from a finite list of atoms. -/
@[expose] def AllenRelation.ofAtomList (xs : List AllenAtom) : AllenRelation := ⟨fun a ↦ xs.elem a⟩

@[simp] theorem AllenRelation.ofAtomList_toFun (xs : List AllenAtom) (a : AllenAtom) :
    (AllenRelation.ofAtomList xs).toFun a = xs.elem a := rfl

open AllenRelation (singleton ofAtomList) in
/-- Exact 13×13 Allen composition table on pairs of basic Allen atoms. -/
@[expose] def AllenAtom.atomMul : AllenAtom → AllenAtom → AllenRelation
  | .eq, b => singleton b | a, .eq => singleton a
  | .before, .after | .after, .before | .during, .contains => ⊤
  | .before, .before | .before, .meets | .before, .overlaps | .before, .starts
  | .before, .startedBy | .before, .contains | .before, .finishedBy | .meets, .before
  | .meets, .meets | .meets, .overlaps | .meets, .contains | .meets, .finishedBy
  | .overlaps, .before | .overlaps, .meets | .starts, .before | .starts, .meets
  | .during, .before | .during, .meets | .finishes, .before | .finishedBy, .before =>
      singleton .before
  | .after, .after | .after, .metBy | .after, .overlappedBy | .after, .startedBy
  | .after, .contains | .after, .finishes | .after, .finishedBy | .metBy, .after
  | .metBy, .metBy | .metBy, .overlappedBy | .metBy, .startedBy | .metBy, .contains
  | .overlappedBy, .after | .overlappedBy, .metBy | .starts, .after | .startedBy, .after
  | .during, .after | .during, .metBy | .finishes, .after | .finishes, .metBy => singleton .after
  | .meets, .starts | .meets, .startedBy | .finishes, .meets | .finishedBy, .meets =>
      singleton .meets
  | .metBy, .finishes | .metBy, .finishedBy | .starts, .metBy | .startedBy, .metBy =>
      singleton .metBy
  | .overlaps, .starts | .finishedBy, .overlaps | .finishedBy, .starts => singleton .overlaps
  | .overlappedBy, .finishes | .startedBy, .overlappedBy | .startedBy, .finishes =>
      singleton .overlappedBy
  | .starts, .starts => singleton .starts | .startedBy, .startedBy => singleton .startedBy
  | .finishes, .finishes => singleton .finishes | .finishedBy, .finishedBy => singleton .finishedBy
  | .starts, .during | .starts, .finishes | .during, .starts | .during, .during
  | .during, .finishes | .finishes, .starts | .finishes, .during => singleton .during
  | .startedBy, .contains | .startedBy, .finishedBy | .contains, .startedBy | .contains, .contains
  | .contains, .finishedBy | .finishedBy, .startedBy | .finishedBy, .contains =>
      singleton .contains
  | .before, .metBy | .before, .overlappedBy | .before, .during | .before, .finishes
  | .during, .overlaps | .during, .finishedBy =>
      ofAtomList [.before, .meets, .overlaps, .starts, .during]
  | .after, .meets | .after, .overlaps | .after, .starts | .after, .during
  | .during, .overlappedBy | .during, .startedBy =>
      ofAtomList [.after, .metBy, .overlappedBy, .finishes, .during]
  | .meets, .after | .overlaps, .after | .contains, .after | .finishedBy, .after
  | .overlappedBy, .contains | .finishes, .contains =>
      ofAtomList [.after, .metBy, .overlappedBy, .startedBy, .contains]
  | .metBy, .before | .overlappedBy, .before | .startedBy, .before | .contains, .before
  | .overlaps, .contains | .starts, .contains =>
      ofAtomList [.before, .meets, .overlaps, .finishedBy, .contains]
  | .meets, .metBy | .finishes, .finishedBy | .finishedBy, .finishes =>
      ofAtomList [.finishes, .finishedBy, .eq]
  | .metBy, .meets | .starts, .startedBy | .startedBy, .starts =>
      ofAtomList [.starts, .startedBy, .eq]
  | .meets, .overlappedBy | .meets, .during | .meets, .finishes | .overlaps, .during
  | .overlaps, .finishes | .finishes, .overlaps | .finishedBy, .during =>
      ofAtomList [.overlaps, .starts, .during]
  | .metBy, .overlaps | .metBy, .starts | .metBy, .during | .overlappedBy, .starts
  | .overlappedBy, .during | .starts, .overlappedBy | .startedBy, .during =>
      ofAtomList [.overlappedBy, .finishes, .during]
  | .overlaps, .overlaps | .overlaps, .finishedBy | .starts, .overlaps | .starts, .finishedBy =>
      ofAtomList [.before, .meets, .overlaps]
  | .overlappedBy, .overlappedBy | .overlappedBy, .startedBy | .finishes, .overlappedBy
  | .finishes, .startedBy => ofAtomList [.after, .metBy, .overlappedBy]
  | .overlaps, .overlappedBy | .overlappedBy, .overlaps | .contains, .during =>
      ofAtomList [.overlaps, .overlappedBy, .starts, .startedBy, .during, .contains, .finishes,
        .finishedBy, .eq]
  | .overlaps, .startedBy | .overlappedBy, .meets | .startedBy, .meets | .startedBy, .overlaps
  | .contains, .meets | .contains, .overlaps | .contains, .starts =>
      ofAtomList [.overlaps, .finishedBy, .contains]
  | .overlaps, .metBy | .overlappedBy, .finishedBy | .contains, .metBy | .contains, .overlappedBy
  | .contains, .finishes | .finishedBy, .metBy | .finishedBy, .overlappedBy =>
      ofAtomList [.overlappedBy, .startedBy, .contains]

/-- Composition multiplication on `AllenRelation`. -/
instance AllenRelation.instMul : Mul AllenRelation where
  mul R S := ⟨fun c ↦ AllenAtom.allAtoms.any fun a ↦
    R.toFun a && AllenAtom.allAtoms.any fun b ↦ S.toFun b && (AllenAtom.atomMul a b).toFun c⟩

theorem AllenRelation.mul_toFun_eq_true_iff (R S : AllenRelation) (c : AllenAtom) :
    (R * S).toFun c = true ↔ ∃ a b : AllenAtom,
      R.toFun a = true ∧ S.toFun b = true ∧ (AllenAtom.atomMul a b).toFun c = true := by
  change (AllenAtom.allAtoms.any fun a ↦ R.toFun a && AllenAtom.allAtoms.any fun b ↦
    S.toFun b && (AllenAtom.atomMul a b).toFun c) = true ↔ _
  simp only [List.any_eq_true, Bool.and_eq_true]
  exact ⟨fun ⟨a, _, ha, b, _, hb, hab⟩ ↦ ⟨a, b, ha, hb, hab⟩,
    fun ⟨a, b, ha, hb, hab⟩ ↦ ⟨a, AllenAtom.mem_allAtoms a, ha, b, AllenAtom.mem_allAtoms b, hb,
      hab⟩⟩

@[simp] theorem AllenRelation.singleton_mul_singleton (a b : AllenAtom) :
    AllenRelation.singleton a * AllenRelation.singleton b = AllenAtom.atomMul a b := by
  refine AllenRelation.ext (funext fun c ↦ Bool.eq_iff_iff.mpr ?_)
  rw [AllenRelation.mul_toFun_eq_true_iff]; simp [AllenRelation.singleton_toFun]

/-- Canonical Allen classification of a pair of strict intervals `(I, J)` in any linear order. -/
@[expose] def allenClassify {L : Type u} [LinearOrder L] (I J : StrictInterval L) : AllenAtom :=
  if I.hi < J.lo then .before else if I.hi = J.lo then .meets
  else if J.hi < I.lo then .after else if J.hi = I.lo then .metBy
  else if I.lo < J.lo then
    if I.hi < J.hi then .overlaps else if I.hi = J.hi then .finishedBy else .contains
  else if I.lo = J.lo then
    if I.hi < J.hi then .starts else if I.hi = J.hi then .eq else .startedBy
  else if I.hi < J.hi then .during else if I.hi = J.hi then .finishes else .overlappedBy

section ClassifyLemmas

variable {L : Type u} [LinearOrder L] (I J : StrictInterval L)

/-- Exact endpoint comparison profile of `allenClassify I J` in any linear order. -/
theorem allenClassify_endpointProfile :
    (allenClassify I J).endpointProfile =
      (compare I.lo J.lo, compare I.lo J.hi, compare I.hi J.lo, compare I.hi J.hi) := by
  have hI := I.lt; have hJ := J.lt; unfold allenClassify
  split_ifs <;> simp only [AllenAtom.endpointProfile, Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    (first
      | exact (compare_lt_iff_lt.mpr (by order)).symm
      | exact (compare_eq_iff_eq.mpr (by order)).symm
      | exact (compare_gt_iff_gt.mpr (by order)).symm)

private theorem allenClassify_eq_iff_profile (a : AllenAtom) :
    allenClassify I J = a ↔ (compare I.lo J.lo, compare I.lo J.hi,
      compare I.hi J.lo, compare I.hi J.hi) = a.endpointProfile := by
  rw [← allenClassify_endpointProfile, AllenAtom.endpointProfile_injective.eq_iff]

@[simp] theorem allenClassify_eq_before_iff : allenClassify I J = .before ↔ I.hi < J.lo := by
  have hI := I.lt; have hJ := J.lt; rw [allenClassify_eq_iff_profile, AllenAtom.endpointProfile]
  simp only [Prod.mk.injEq, compare_lt_iff_lt]
  exact ⟨fun h ↦ h.2.2.1, fun h ↦ ⟨by order, by order, h, by order⟩⟩

@[simp] theorem allenClassify_eq_after_iff : allenClassify I J = .after ↔ J.hi < I.lo := by
  have hI := I.lt; have hJ := J.lt; rw [allenClassify_eq_iff_profile, AllenAtom.endpointProfile]
  simp only [Prod.mk.injEq, compare_gt_iff_gt]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨by order, h, by order, by order⟩⟩

@[simp] theorem allenClassify_eq_meets_iff : allenClassify I J = .meets ↔ I.hi = J.lo := by
  have hI := I.lt; have hJ := J.lt; rw [allenClassify_eq_iff_profile, AllenAtom.endpointProfile]
  simp only [Prod.mk.injEq, compare_lt_iff_lt, compare_eq_iff_eq]
  exact ⟨fun h ↦ h.2.2.1, fun h ↦ ⟨by order, by order, h, by order⟩⟩

@[simp] theorem allenClassify_eq_metBy_iff : allenClassify I J = .metBy ↔ J.hi = I.lo := by
  have hI := I.lt; have hJ := J.lt; rw [allenClassify_eq_iff_profile, AllenAtom.endpointProfile]
  simp only [Prod.mk.injEq, compare_eq_iff_eq, compare_gt_iff_gt]
  exact ⟨fun h ↦ h.2.1.symm, fun h ↦ ⟨by order, h.symm, by order, by order⟩⟩

theorem allenClassify_eq_overlaps_iff :
    allenClassify I J = .overlaps ↔ I.lo < J.lo ∧ J.lo < I.hi ∧ I.hi < J.hi := by
  have hI := I.lt; have _hJ := J.lt; rw [allenClassify_eq_iff_profile, AllenAtom.endpointProfile]
  simp only [Prod.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt]
  exact ⟨fun h ↦ ⟨h.1, h.2.2.1, h.2.2.2⟩, fun ⟨a, b, c⟩ ↦ ⟨a, by order, b, c⟩⟩

theorem allenClassify_eq_overlappedBy_iff :
    allenClassify I J = .overlappedBy ↔ J.lo < I.lo ∧ I.lo < J.hi ∧ J.hi < I.hi := by
  have hI := I.lt; have _hJ := J.lt; rw [allenClassify_eq_iff_profile, AllenAtom.endpointProfile]
  simp only [Prod.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt]
  exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.2⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, by order, c⟩⟩

@[simp] theorem allenClassify_eq_starts_iff :
    allenClassify I J = .starts ↔ I.lo = J.lo ∧ I.hi < J.hi := by
  have hI := I.lt; have _hJ := J.lt; rw [allenClassify_eq_iff_profile, AllenAtom.endpointProfile]
  simp only [Prod.mk.injEq, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt]
  exact ⟨fun h ↦ ⟨h.1, h.2.2.2⟩, fun ⟨a, b⟩ ↦ ⟨a, by order, by order, b⟩⟩

@[simp] theorem allenClassify_eq_startedBy_iff :
    allenClassify I J = .startedBy ↔ I.lo = J.lo ∧ J.hi < I.hi := by
  have hI := I.lt; have hJ := J.lt; rw [allenClassify_eq_iff_profile, AllenAtom.endpointProfile]
  simp only [Prod.mk.injEq, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt]
  exact ⟨fun h ↦ ⟨h.1, h.2.2.2⟩, fun ⟨a, b⟩ ↦ ⟨a, by order, by order, b⟩⟩

@[simp] theorem allenClassify_eq_during_iff :
    allenClassify I J = .during ↔ J.lo < I.lo ∧ I.hi < J.hi := by
  have hI := I.lt; have _hJ := J.lt; rw [allenClassify_eq_iff_profile, AllenAtom.endpointProfile]
  simp only [Prod.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt]
  exact ⟨fun h ↦ ⟨h.1, h.2.2.2⟩, fun ⟨a, b⟩ ↦ ⟨a, by order, by order, b⟩⟩

@[simp] theorem allenClassify_eq_contains_iff :
    allenClassify I J = .contains ↔ I.lo < J.lo ∧ J.hi < I.hi := by
  have _hI := I.lt; have hJ := J.lt; rw [allenClassify_eq_iff_profile, AllenAtom.endpointProfile]
  simp only [Prod.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt]
  exact ⟨fun h ↦ ⟨h.1, h.2.2.2⟩, fun ⟨a, b⟩ ↦ ⟨a, by order, by order, b⟩⟩

@[simp] theorem allenClassify_eq_finishes_iff :
    allenClassify I J = .finishes ↔ J.lo < I.lo ∧ I.hi = J.hi := by
  have hI := I.lt; have _hJ := J.lt; rw [allenClassify_eq_iff_profile, AllenAtom.endpointProfile]
  simp only [Prod.mk.injEq, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt]
  exact ⟨fun h ↦ ⟨h.1, h.2.2.2⟩, fun ⟨a, b⟩ ↦ ⟨a, by order, by order, b⟩⟩

@[simp] theorem allenClassify_eq_finishedBy_iff :
    allenClassify I J = .finishedBy ↔ I.lo < J.lo ∧ I.hi = J.hi := by
  have hI := I.lt; have hJ := J.lt; rw [allenClassify_eq_iff_profile, AllenAtom.endpointProfile]
  simp only [Prod.mk.injEq, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt]
  exact ⟨fun h ↦ ⟨h.1, h.2.2.2⟩, fun ⟨a, b⟩ ↦ ⟨a, by order, by order, b⟩⟩

@[simp] theorem allenClassify_eq_eq_iff : allenClassify I J = .eq ↔ I.lo = J.lo ∧ I.hi = J.hi := by
  have hI := I.lt; have _hJ := J.lt; rw [allenClassify_eq_iff_profile, AllenAtom.endpointProfile]
  simp only [Prod.mk.injEq, compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt]
  exact ⟨fun h ↦ ⟨h.1, h.2.2.2⟩, fun ⟨a, b⟩ ↦ ⟨a, by order, by order, b⟩⟩

theorem allenClassify_eq_eq_iff_strictInterval : allenClassify I J = .eq ↔ I = J := by
  rw [allenClassify_eq_eq_iff, StrictInterval.ext_iff]

/-- JEPD partition theorem: every pair of strict intervals falls into a unique Allen atom. -/
theorem allenClassify_jebd :
    (I.hi < J.lo ∨ I.hi = J.lo ∨ J.hi < I.lo ∨ J.hi = I.lo ∨
      (I.lo < J.lo ∧ J.lo < I.hi ∧ I.hi < J.hi) ∨
      (J.lo < I.lo ∧ I.lo < J.hi ∧ J.hi < I.hi) ∨
      (I.lo = J.lo ∧ I.hi < J.hi) ∨ (I.lo = J.lo ∧ J.hi < I.hi) ∨
      (J.lo < I.lo ∧ I.hi < J.hi) ∨ (I.lo < J.lo ∧ J.hi < I.hi) ∨
      (J.lo < I.lo ∧ I.hi = J.hi) ∨ (I.lo < J.lo ∧ I.hi = J.hi) ∨
      (I.lo = J.lo ∧ I.hi = J.hi)) ∧
      (∀ a b : AllenAtom, allenClassify I J = a → allenClassify I J = b → a = b) := by
  refine ⟨?_, fun a b ha hb ↦ ha.symm.trans hb⟩
  cases h : allenClassify I J <;>
    simp_all [allenClassify_eq_overlaps_iff, allenClassify_eq_overlappedBy_iff]

private theorem allenAtom_endpointProfile_converse (a : AllenAtom) :
    a.converse.endpointProfile = (a.endpointProfile.1.swap, a.endpointProfile.2.2.1.swap,
      a.endpointProfile.2.1.swap, a.endpointProfile.2.2.2.swap) := by cases a <;> rfl

private theorem compare_swap_local {α : Type*} [LinearOrder α] (x y : α) :
    compare y x = (compare x y).swap := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [compare_gt_iff_gt.mpr h, compare_lt_iff_lt.mpr h]; rfl
  · rw [compare_eq_iff_eq.mpr rfl]; rfl
  · rw [compare_lt_iff_lt.mpr h, compare_gt_iff_gt.mpr h]; rfl

private theorem compare_map_local {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ↪o β) (x y : α) : compare (e x) (e y) = compare x y := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [compare_lt_iff_lt.mpr (e.lt_iff_lt.mpr h), compare_lt_iff_lt.mpr h]
  · rw [compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]
  · rw [compare_gt_iff_gt.mpr (e.lt_iff_lt.mpr h), compare_gt_iff_gt.mpr h]

/-- Converse symmetry of `allenClassify`. -/
theorem allenClassify_symm : allenClassify J I = (allenClassify I J).converse := by
  apply AllenAtom.endpointProfile_injective
  rw [allenClassify_endpointProfile, allenAtom_endpointProfile_converse,
    allenClassify_endpointProfile, compare_swap_local I.lo J.lo, compare_swap_local I.hi J.lo,
    compare_swap_local I.lo J.hi, compare_swap_local I.hi J.hi]

/-- Order embeddings preserve `allenClassify`. -/
@[simp] theorem allenClassify_map {L₁ : Type u} {L₂ : Type v} [LinearOrder L₁] [LinearOrder L₂]
    (e : L₁ ↪o L₂) (I J : StrictInterval L₁) :
    allenClassify (I.map e) (J.map e) = allenClassify I J := by
  apply AllenAtom.endpointProfile_injective
  rw [allenClassify_endpointProfile, allenClassify_endpointProfile]
  simp only [StrictInterval.map_lo, StrictInterval.map_hi, compare_map_local]

end ClassifyLemmas

/-- Canonical interval-relation semantics into `FullRelAlgebra (StrictInterval L)`. -/
def allenSem (L : Type u) [LinearOrder L] (R : AllenRelation) :
    FullRelAlgebra (StrictInterval L) :=
  FullRelAlgebra.ofSetRel
    {p : StrictInterval L × StrictInterval L | R.toFun (allenClassify p.1 p.2) = true}

@[simp] theorem mem_allenSem_iff {L : Type u} [LinearOrder L] {R : AllenRelation}
    {p : StrictInterval L × StrictInterval L} :
    p ∈ allenSem L R ↔ R.toFun (allenClassify p.1 p.2) = true := Iff.rfl

@[simp] theorem allenSem_bot (L : Type u) [LinearOrder L] : allenSem L ⊥ = ⊥ :=
  FullRelAlgebra.ext_mem fun _ ↦ by simp

@[simp] theorem allenSem_top (L : Type u) [LinearOrder L] : allenSem L ⊤ = ⊤ :=
  FullRelAlgebra.ext_mem fun _ ↦ by simp

@[simp] theorem allenSem_sup (L : Type u) [LinearOrder L] (R S : AllenRelation) :
    allenSem L (R ⊔ S) = allenSem L R ⊔ allenSem L S :=
  FullRelAlgebra.ext_mem fun _ ↦ by simp [Bool.or_eq_true]

@[simp] theorem allenSem_inf (L : Type u) [LinearOrder L] (R S : AllenRelation) :
    allenSem L (R ⊓ S) = allenSem L R ⊓ allenSem L S :=
  FullRelAlgebra.ext_mem fun _ ↦ by simp [Bool.and_eq_true]

@[simp] theorem allenSem_compl (L : Type u) [LinearOrder L] (R : AllenRelation) :
    allenSem L Rᶜ = (allenSem L R)ᶜ :=
  FullRelAlgebra.ext_mem fun ⟨I, J⟩ ↦ by cases h : R.toFun (allenClassify I J) <;> simp [h]

@[simp] theorem allenSem_sdiff (L : Type u) [LinearOrder L] (R S : AllenRelation) :
    allenSem L (R \ S) = allenSem L R \ allenSem L S := by
  rw [sdiff_eq, sdiff_eq, allenSem_inf, allenSem_compl]

@[simp] theorem allenSem_one (L : Type u) [LinearOrder L] : allenSem L 1 = 1 :=
  FullRelAlgebra.ext_mem fun ⟨I, J⟩ ↦ by
    simp only [mem_allenSem_iff, AllenRelation.one_toFun, decide_eq_true_eq,
      allenClassify_eq_eq_iff_strictInterval, FullRelAlgebra.mem_one]

@[simp] theorem allenSem_star (L : Type u) [LinearOrder L] (R : AllenRelation) :
    allenSem L (star R) = star (allenSem L R) :=
  FullRelAlgebra.ext_mem fun ⟨I, J⟩ ↦ by
    simp only [mem_allenSem_iff, AllenRelation.star_toFun, FullRelAlgebra.mem_star]
    rw [allenClassify_symm, AllenAtom.converse_converse]

theorem allenSem_mono (L : Type u) [LinearOrder L] : Monotone (allenSem L) :=
  fun _ _ hRS _ hp ↦ hRS _ hp

private def allIntervals (n : ℕ) : List (StrictInterval (Fin n)) :=
  (List.finRange n).flatMap fun a ↦
    (List.finRange n).filterMap fun b ↦ if h : a < b then some ⟨a, b, h⟩ else none

private theorem mem_allIntervals {n : ℕ} (I : StrictInterval (Fin n)) : I ∈ allIntervals n := by
  rcases I with ⟨a, b, h⟩
  exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
    List.mem_filterMap.mpr ⟨b, List.mem_finRange b, by simp [h]⟩⟩

private def finClassify {n : ℕ} (I J : StrictInterval (Fin n)) : AllenAtom :=
  if I.hi.1 < J.lo.1 then .before else if I.hi.1 = J.lo.1 then .meets
  else if J.hi.1 < I.lo.1 then .after else if J.hi.1 = I.lo.1 then .metBy
  else if I.lo.1 < J.lo.1 then
    if I.hi.1 < J.hi.1 then .overlaps else if I.hi.1 = J.hi.1 then .finishedBy else .contains
  else if I.lo.1 = J.lo.1 then
    if I.hi.1 < J.hi.1 then .starts else if I.hi.1 = J.hi.1 then .eq else .startedBy
  else if I.hi.1 < J.hi.1 then .during else if I.hi.1 = J.hi.1 then .finishes else .overlappedBy

private theorem finClassify_eq_allenClassify {n : ℕ} (I J : StrictInterval (Fin n)) :
    finClassify I J = allenClassify I J := by
  unfold finClassify allenClassify
  have h1 : ∀ x y : Fin n, (x.1 < y.1) ↔ (x < y) := fun _ _ ↦ Fin.lt_def.symm
  have h2 : ∀ x y : Fin n, (x.1 = y.1) ↔ (x = y) := fun _ _ ↦ Fin.ext_iff.symm
  simp only [h1, h2]

private theorem atomMul_sound_fin6_aux :
    (allIntervals 6).all (fun I ↦ (allIntervals 6).all fun J ↦
      let a := finClassify I J
      (allIntervals 6).all fun K ↦
        (AllenAtom.atomMul a (finClassify J K)).toFun (finClassify I K)) = true := by decide

private theorem atomMul_sound_fin6 (I J K : StrictInterval (Fin 6)) :
    (AllenAtom.atomMul (allenClassify I J) (allenClassify J K)).toFun (allenClassify I K) =
      true := by
  have h := atomMul_sound_fin6_aux; simp only [List.all_eq_true] at h
  simpa [finClassify_eq_allenClassify] using
    h I (mem_allIntervals I) J (mem_allIntervals J) K (mem_allIntervals K)

private def iv14 (a b : Fin 14) (h : a < b := by decide) : StrictInterval (Fin 14) := ⟨a, b, h⟩

private def canonicalPair14 : AllenAtom → StrictInterval (Fin 14) × StrictInterval (Fin 14)
  | .before => (iv14 2 5, iv14 8 11) | .after => (iv14 8 11, iv14 2 5)
  | .meets => (iv14 2 5, iv14 5 8) | .metBy => (iv14 5 8, iv14 2 5)
  | .overlaps => (iv14 2 8, iv14 5 11) | .overlappedBy => (iv14 5 11, iv14 2 8)
  | .starts => (iv14 2 5, iv14 2 8) | .startedBy => (iv14 2 8, iv14 2 5)
  | .during => (iv14 5 8, iv14 2 11) | .contains => (iv14 2 11, iv14 5 8)
  | .finishes => (iv14 5 8, iv14 2 8) | .finishedBy => (iv14 2 8, iv14 5 8)
  | .eq => (iv14 2 5, iv14 2 5)

private theorem canonicalPair14_classify (a : AllenAtom) :
    finClassify (canonicalPair14 a).1 (canonicalPair14 a).2 = a := by cases a <;> decide

private def findK14 (I J : StrictInterval (Fin 14)) (b c : AllenAtom) :
    Option (StrictInterval (Fin 14)) :=
  (allIntervals 14).find? fun K ↦ finClassify J K == b && finClassify I K == c

private theorem atomMul_complete_fin14_aux :
    AllenAtom.allAtoms.all (fun a ↦ let p := canonicalPair14 a
      AllenAtom.allAtoms.all fun b ↦ AllenAtom.allAtoms.all fun c ↦
        !(AllenAtom.atomMul a b).toFun c || (findK14 p.1 p.2 b c).isSome) = true := by decide

private theorem atomMul_complete_fin14 (a b c : AllenAtom)
    (h : (AllenAtom.atomMul a b).toFun c = true) :
    ∃ I J K : StrictInterval (Fin 14), allenClassify I J = a ∧ allenClassify J K = b ∧
      allenClassify I K = c := by
  have hall := atomMul_complete_fin14_aux
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at hall
  obtain ⟨K, hK⟩ := (hall a (AllenAtom.mem_allAtoms a) b (AllenAtom.mem_allAtoms b) c
    (AllenAtom.mem_allAtoms c)).resolve_left (by simp [h])
  have hp := List.find?_some hK; simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨(canonicalPair14 a).1, (canonicalPair14 a).2, K,
    finClassify_eq_allenClassify _ _ ▸ canonicalPair14_classify a,
    finClassify_eq_allenClassify _ _ ▸ hp.1, finClassify_eq_allenClassify _ _ ▸ hp.2⟩

private theorem allenClassify_eq_of_compare {L₁ : Type u} {L₂ : Type v}
    [LinearOrder L₁] [LinearOrder L₂] (I₁ J₁ : StrictInterval L₁) (I₂ J₂ : StrictInterval L₂)
    (h1 : compare I₁.lo J₁.lo = compare I₂.lo J₂.lo)
    (h2 : compare I₁.lo J₁.hi = compare I₂.lo J₂.hi)
    (h3 : compare I₁.hi J₁.lo = compare I₂.hi J₂.lo)
    (h4 : compare I₁.hi J₁.hi = compare I₂.hi J₂.hi) :
    allenClassify I₁ J₁ = allenClassify I₂ J₂ := by
  apply AllenAtom.endpointProfile_injective
  rw [allenClassify_endpointProfile, allenClassify_endpointProfile, h1, h2, h3, h4]

private theorem compare_eq_of_lt_iff {L₁ : Type u} {L₂ : Type v}
    [LinearOrder L₁] [LinearOrder L₂] {x₁ y₁ : L₁} {x₂ y₂ : L₂}
    (hlt : x₁ < y₁ ↔ x₂ < y₂) (hgt : y₁ < x₁ ↔ y₂ < x₂) : compare x₁ y₁ = compare x₂ y₂ := by
  rcases lt_trichotomy x₁ y₁ with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (hlt.mp h)]
  · rw [compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr (le_antisymm
      (not_lt.mp fun hh ↦ lt_irrefl _ (hgt.mpr hh)) (not_lt.mp fun hh ↦ lt_irrefl _ (hlt.mpr hh)))]
  · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (hgt.mp h)]

/-- Lax composition preservation: on any linear order `L`, semantic composition is contained in
`allenSem L (R * S)`. -/
theorem allenSem_mul_le (L : Type u) [LinearOrder L] (R S : AllenRelation) :
    allenSem L R * allenSem L S ≤ allenSem L (R * S) := by
  classical
  rintro ⟨I, K⟩ hmem; rcases FullRelAlgebra.mem_mul.mp hmem with ⟨J, hIJ, hJK⟩
  simp only [mem_allenSem_iff] at hIJ hJK ⊢
  let pts : Fin 6 → L := fun i ↦ match i.1 with
    | 0 => I.lo | 1 => I.hi | 2 => J.lo | 3 => J.hi | 4 => K.lo | _ => K.hi
  let flt (i : Fin 6) : Finset (Fin 6) := Finset.univ.filter fun j ↦ pts j < pts i
  let r : Fin 6 → Fin 6 := fun i ↦ ⟨(flt i).card, by
    have hcard := Finset.card_le_card (show flt i ⊆ Finset.univ.erase i from fun j hj ↦
      Finset.mem_erase.mpr
        ⟨fun hjeq ↦ lt_irrefl (pts i) (hjeq ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ j⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at hcard; omega⟩
  have hss : ∀ i j : Fin 6, pts i < pts j → flt i ⊂ flt j := fun i j hij ↦ Finset.ssubset_def.mpr
    ⟨fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans hij⟩,
     fun hnot ↦ lt_irrefl _ (Finset.mem_filter.mp
       (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))).2⟩
  have hr_lt : ∀ i j : Fin 6, r i < r j ↔ pts i < pts j := fun i j ↦
    ⟨fun hlt ↦ by
      by_contra hge
      exact (lt_or_eq_of_le (not_lt.mp hge)).elim
        (fun hji ↦ hlt.not_ge (Finset.card_lt_card (hss j i hji)).le)
        (fun hij ↦ hlt.ne (Fin.ext (congrArg Finset.card
          (show flt i = flt j from
            congrArg (fun x ↦ Finset.univ.filter fun k ↦ pts k < x) hij.symm)))),
     fun hij ↦ Finset.card_lt_card (hss i j hij)⟩
  let I' : StrictInterval (Fin 6) := ⟨r 0, r 1, (hr_lt 0 1).mpr I.lt⟩
  let J' : StrictInterval (Fin 6) := ⟨r 2, r 3, (hr_lt 2 3).mpr J.lt⟩
  let K' : StrictInterval (Fin 6) := ⟨r 4, r 5, (hr_lt 4 5).mpr K.lt⟩
  let mkC (i j : Fin 6) := compare_eq_of_lt_iff (hr_lt i j) (hr_lt j i)
  have hIJ' := allenClassify_eq_of_compare I' J' I J (mkC 0 2) (mkC 0 3) (mkC 1 2) (mkC 1 3)
  have hJK' := allenClassify_eq_of_compare J' K' J K (mkC 2 4) (mkC 2 5) (mkC 3 4) (mkC 3 5)
  have hIK' := allenClassify_eq_of_compare I' K' I K (mkC 0 4) (mkC 0 5) (mkC 1 4) (mkC 1 5)
  have hcomp := atomMul_sound_fin6 I' J' K'; rw [hIJ', hJK', hIK'] at hcomp
  exact (AllenRelation.mul_toFun_eq_true_iff R S (allenClassify I K)).mpr
    ⟨allenClassify I J, allenClassify J K, hIJ, hJK, hcomp⟩

/-- Every nonempty linear order without a maximum element realizes all 13 basic Allen interval
atoms. -/
theorem exists_strictInterval_allenClassify (L : Type u) [LinearOrder L]
    [NoMaxOrder L] [Nonempty L] (a : AllenAtom) :
    ∃ I J : StrictInterval L, allenClassify I J = a := by
  obtain ⟨x₀⟩ := ‹Nonempty L›; obtain ⟨x₁, h01⟩ := exists_gt x₀
  obtain ⟨x₂, h12⟩ := exists_gt x₁; obtain ⟨x₃, h23⟩ := exists_gt x₂
  have h02 := h01.trans h12; have h13 := h12.trans h23; have h03 := h02.trans h23
  cases a
  · exact ⟨⟨x₀, x₁, h01⟩, ⟨x₂, x₃, h23⟩, (allenClassify_eq_before_iff _ _).mpr h12⟩
  · exact ⟨⟨x₂, x₃, h23⟩, ⟨x₀, x₁, h01⟩, (allenClassify_eq_after_iff _ _).mpr h12⟩
  · exact ⟨⟨x₀, x₁, h01⟩, ⟨x₁, x₂, h12⟩, (allenClassify_eq_meets_iff _ _).mpr rfl⟩
  · exact ⟨⟨x₁, x₂, h12⟩, ⟨x₀, x₁, h01⟩, (allenClassify_eq_metBy_iff _ _).mpr rfl⟩
  · exact ⟨⟨x₀, x₂, h02⟩, ⟨x₁, x₃, h13⟩, (allenClassify_eq_overlaps_iff _ _).mpr ⟨h01, h12, h23⟩⟩
  · exact ⟨⟨x₁, x₃, h13⟩, ⟨x₀, x₂, h02⟩,
      (allenClassify_eq_overlappedBy_iff _ _).mpr ⟨h01, h12, h23⟩⟩
  · exact ⟨⟨x₀, x₁, h01⟩, ⟨x₀, x₂, h02⟩, (allenClassify_eq_starts_iff _ _).mpr ⟨rfl, h12⟩⟩
  · exact ⟨⟨x₀, x₂, h02⟩, ⟨x₀, x₁, h01⟩, (allenClassify_eq_startedBy_iff _ _).mpr ⟨rfl, h12⟩⟩
  · exact ⟨⟨x₁, x₂, h12⟩, ⟨x₀, x₃, h03⟩, (allenClassify_eq_during_iff _ _).mpr ⟨h01, h23⟩⟩
  · exact ⟨⟨x₀, x₃, h03⟩, ⟨x₁, x₂, h12⟩, (allenClassify_eq_contains_iff _ _).mpr ⟨h01, h23⟩⟩
  · exact ⟨⟨x₁, x₂, h12⟩, ⟨x₀, x₂, h02⟩, (allenClassify_eq_finishes_iff _ _).mpr ⟨h01, rfl⟩⟩
  · exact ⟨⟨x₀, x₂, h02⟩, ⟨x₁, x₂, h12⟩, (allenClassify_eq_finishedBy_iff _ _).mpr ⟨h01, rfl⟩⟩
  · exact ⟨⟨x₀, x₁, h01⟩, ⟨x₀, x₁, h01⟩, (allenClassify_eq_eq_iff _ _).mpr ⟨rfl, rfl⟩⟩

/-- On every nonempty linear order without a maximum element, `allenSem L` is injective. -/
theorem allenSem_injective (L : Type u) [LinearOrder L] [NoMaxOrder L]
    [Nonempty L] : Function.Injective (allenSem L) := by
  intro R S hRS; refine AllenRelation.ext_iff_toFun.mpr fun a ↦ Bool.eq_iff_iff.mpr ?_
  obtain ⟨I, J, hij⟩ := exists_strictInterval_allenClassify L a
  simpa [hij] using show (I, J) ∈ allenSem L R ↔ (I, J) ∈ allenSem L S by rw [hRS]

/-- Order embedding of `AllenRelation` into `FullRelAlgebra (StrictInterval L)` for any nonempty
linear order `L` without a maximum element. -/
@[expose] def allenSemOrderEmbedding (L : Type u) [LinearOrder L]
    [NoMaxOrder L] [Nonempty L] :
    AllenRelation ↪o FullRelAlgebra (StrictInterval L) where
  toFun := allenSem L; inj' := allenSem_injective L
  map_rel_iff' {R S} := by
    refine ⟨fun h a ha ↦ ?_, fun h ↦ allenSem_mono L h⟩
    obtain ⟨I, J, hij⟩ := exists_strictInterval_allenClassify L a
    simpa [hij] using h (show (I, J) ∈ allenSem L R by simpa [hij] using ha)

private theorem exists_strictMono_extend_fin14 (L : Type u) [LinearOrder L]
    [DenselyOrdered L] [NoMinOrder L] [NoMaxOrder L] [Nonempty L]
    (S : Finset (Fin 14)) (f : Fin 14 → L) (hf : ∀ u ∈ S, ∀ v ∈ S, u < v → f u < f v) (t : Fin 14) :
    ∃ f' : Fin 14 → L,
      (∀ u ∈ S, f' u = f u) ∧ (∀ u ∈ insert t S, ∀ v ∈ insert t S, u < v → f' u < f' v) := by
  classical
  by_cases ht : t ∈ S
  · exact ⟨f, fun _ _ ↦ rfl, by rw [Finset.insert_eq_of_mem ht]; exact hf⟩
  · let loSet := S.filter (fun u ↦ u < t); let hiSet := S.filter (fun u ↦ t < u)
    have hlo_ub : ∀ (h1 : loSet.Nonempty) y, f (loSet.max' h1) < y → ∀ u ∈ loSet, f u < y :=
      fun h1 y hy u hu ↦ (Finset.le_max' loSet u hu).eq_or_lt.elim (fun h ↦ h ▸ hy) fun h ↦
        (hf u (Finset.mem_filter.mp hu).1 _
          (Finset.mem_filter.mp (Finset.max'_mem loSet h1)).1 h).trans hy
    have hhi_lb : ∀ (h2 : hiSet.Nonempty) y, y < f (hiSet.min' h2) → ∀ v ∈ hiSet, y < f v :=
      fun h2 y hy v hv ↦ (Finset.min'_le hiSet v hv).eq_or_lt.elim (fun h ↦ h ▸ hy) fun h ↦
        hy.trans (hf _ (Finset.mem_filter.mp (Finset.min'_mem hiSet h2)).1
          v (Finset.mem_filter.mp hv).1 h)
    have hlo : ∃ y : L, (∀ u ∈ loSet, f u < y) ∧ (∀ v ∈ hiSet, y < f v) := by
      by_cases h1 : loSet.Nonempty <;> by_cases h2 : hiSet.Nonempty
      · have hu₀ := Finset.mem_filter.mp (Finset.max'_mem loSet h1)
        have hv₀ := Finset.mem_filter.mp (Finset.min'_mem hiSet h2)
        obtain ⟨y, hy₁, hy₂⟩ := exists_between (hf _ hu₀.1 _ hv₀.1 (hu₀.2.trans hv₀.2))
        exact ⟨y, hlo_ub h1 y hy₁, hhi_lb h2 y hy₂⟩
      · obtain ⟨y, hy⟩ := exists_gt (f (loSet.max' h1))
        exact ⟨y, hlo_ub h1 y hy, fun v hv ↦ (h2 ⟨v, hv⟩).elim⟩
      · obtain ⟨y, hy⟩ := exists_lt (f (hiSet.min' h2))
        exact ⟨y, fun u hu ↦ (h1 ⟨u, hu⟩).elim, hhi_lb h2 y hy⟩
      · obtain ⟨y⟩ := ‹Nonempty L›
        exact ⟨y, fun u hu ↦ (h1 ⟨u, hu⟩).elim, fun v hv ↦ (h2 ⟨v, hv⟩).elim⟩
    rcases hlo with ⟨y, hy_lo, hy_hi⟩
    refine ⟨fun x ↦ if x = t then y else f x,
      fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hu) ht, fun u hu v hv huv ↦ ?_⟩
    dsimp only
    rcases Finset.mem_insert.mp hu with hu_eq | huS <;>
      rcases Finset.mem_insert.mp hv with hv_eq | hvS
    · exact absurd (hu_eq.trans hv_eq.symm) (ne_of_lt huv)
    · have hne : v ≠ t := fun h ↦ ht (h ▸ hvS); simp only [hu_eq, hne, ite_true, ite_false]
      exact hy_hi v (Finset.mem_filter.mpr ⟨hvS, hu_eq ▸ huv⟩)
    · have hne : u ≠ t := fun h ↦ ht (h ▸ huS); simp only [hne, hv_eq, ite_false, ite_true]
      exact hy_lo u (Finset.mem_filter.mpr ⟨huS, hv_eq ▸ huv⟩)
    · have hu1 : u ≠ t := fun h ↦ ht (h ▸ huS); have hv1 : v ≠ t := fun h ↦ ht (h ▸ hvS)
      simp only [hu1, hv1, ite_false]; exact hf u huS v hvS huv

/-- On every nonempty endless dense linear order `L`, `allenSem L` preserves relational composition
exactly. -/
theorem allenSem_mul_eq_dense (L : Type u) [LinearOrder L] [DenselyOrdered L]
    [NoMinOrder L] [NoMaxOrder L] [Nonempty L] (R S : AllenRelation) :
    allenSem L R * allenSem L S = allenSem L (R * S) := by
  classical
  refine le_antisymm (allenSem_mul_le L R S) ?_
  rintro ⟨I, K⟩ hmem; simp only [mem_allenSem_iff] at hmem
  obtain ⟨a, b, ha, hb, hab⟩ := (AllenRelation.mul_toFun_eq_true_iff R S _).mp hmem
  obtain ⟨I', J', K', hIJ', hJK', hIK'⟩ := atomMul_complete_fin14 a b _ hab
  have hprof : (allenClassify I' K').endpointProfile = (allenClassify I K).endpointProfile :=
    congrArg AllenAtom.endpointProfile hIK'
  rw [allenClassify_endpointProfile, allenClassify_endpointProfile] at hprof
  have hc1 := congrArg Prod.fst hprof; have hc2 := congrArg (fun p ↦ p.2.1) hprof
  have hc3 := congrArg (fun p ↦ p.2.2.1) hprof; have hc4 := congrArg (fun p ↦ p.2.2.2) hprof
  let S₀ : Finset (Fin 14) := {I'.lo, I'.hi, K'.lo, K'.hi}
  let f₀ : Fin 14 → L := fun x ↦
    if x = I'.lo then I.lo else if x = I'.hi then I.hi else if x = K'.lo then K.lo else K.hi
  have hf₀_Ilo : f₀ I'.lo = I.lo := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hf₀_Ihi : f₀ I'.hi = I.hi := by
    dsimp only [f₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt I'.lt)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hf₀_Klo : f₀ K'.lo = K.lo := by
    dsimp only [f₀]; split_ifs with h1 h2 h3
    · exact compare_eq_iff_eq.mp (hc1.symm.trans (compare_eq_iff_eq.mpr h1.symm))
    · exact compare_eq_iff_eq.mp (hc3.symm.trans (compare_eq_iff_eq.mpr h2.symm))
    · rfl
    · exact absurd rfl h3
  have hf₀_Khi : f₀ K'.hi = K.hi := by
    dsimp only [f₀]; split_ifs with h1 h2 h3
    · exact compare_eq_iff_eq.mp (hc2.symm.trans (compare_eq_iff_eq.mpr h1.symm))
    · exact compare_eq_iff_eq.mp (hc4.symm.trans (compare_eq_iff_eq.mpr h2.symm))
    · exact absurd h3 (ne_of_gt K'.lt)
    · rfl
  have hltC : ∀ {x₁ y₁ : Fin 14} {x₂ y₂ : L}, compare x₁ y₁ = compare x₂ y₂ → x₁ < y₁ → x₂ < y₂ :=
    fun h hx ↦ compare_lt_iff_lt.mp (h.symm.trans (compare_lt_iff_lt.mpr hx))
  have hgtC : ∀ {x₁ y₁ : Fin 14} {x₂ y₂ : L}, compare x₁ y₁ = compare x₂ y₂ → y₁ < x₁ → y₂ < x₂ :=
    fun h hx ↦ compare_gt_iff_gt.mp (h.symm.trans (compare_gt_iff_gt.mpr hx))
  have hf₀_mono : ∀ u ∈ S₀, ∀ v ∈ S₀, u < v → f₀ u < f₀ v := fun u hu v hv huv ↦ by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first
        | exact absurd huv (lt_irrefl _) | exact absurd huv (not_lt.mpr I'.lt.le)
        | exact absurd huv (not_lt.mpr K'.lt.le) | exact hf₀_Ilo ▸ hf₀_Ihi ▸ I.lt
        | exact hf₀_Klo ▸ hf₀_Khi ▸ K.lt | exact hf₀_Ilo ▸ hf₀_Klo ▸ hltC hc1 huv
        | exact hf₀_Ilo ▸ hf₀_Khi ▸ hltC hc2 huv | exact hf₀_Ihi ▸ hf₀_Klo ▸ hltC hc3 huv
        | exact hf₀_Ihi ▸ hf₀_Khi ▸ hltC hc4 huv | exact hf₀_Klo ▸ hf₀_Ilo ▸ hgtC hc1 huv
        | exact hf₀_Klo ▸ hf₀_Ihi ▸ hgtC hc3 huv | exact hf₀_Khi ▸ hf₀_Ilo ▸ hgtC hc2 huv
        | exact hf₀_Khi ▸ hf₀_Ihi ▸ hgtC hc4 huv
  obtain ⟨f₁, hf₁_eq, hf₁_mono⟩ := exists_strictMono_extend_fin14 L S₀ f₀ hf₀_mono J'.lo
  obtain ⟨f₂, hf₂_eq, hf₂_mono⟩ := exists_strictMono_extend_fin14 L _ f₁ hf₁_mono J'.hi
  let S₂ := insert J'.hi (insert J'.lo S₀)
  have hf₂_S₀ : ∀ u ∈ S₀, f₂ u = f₀ u :=
    fun u hu ↦ (hf₂_eq u (Finset.mem_insert_of_mem hu)).trans (hf₁_eq u hu)
  have h_inv : ∀ u ∈ S₂, ∀ v ∈ S₂, f₂ u < f₂ v → u < v := fun u hu v hv hlt ↦
    (lt_trichotomy u v).elim id fun h ↦ h.elim (fun heq ↦ absurd (heq ▸ hlt) (lt_irrefl _))
      fun hgt ↦ absurd hlt (lt_asymm (hf₂_mono v hv u hu hgt))
  have hcmp : ∀ u ∈ S₂, ∀ v ∈ S₂, compare (f₂ u) (f₂ v) = compare u v := fun u hu v hv ↦
    compare_eq_of_lt_iff ⟨h_inv u hu v hv, hf₂_mono u hu v hv⟩ ⟨h_inv v hv u hu, hf₂_mono v hv u hu⟩
  have hS₂ : I'.lo ∈ S₂ ∧ I'.hi ∈ S₂ ∧ K'.lo ∈ S₂ ∧ K'.hi ∈ S₂ ∧ J'.lo ∈ S₂ ∧ J'.hi ∈ S₂ := by
    simp [S₂, S₀]
  have eIlo : f₂ I'.lo = I.lo := (hf₂_S₀ _ (by simp [S₀])).trans hf₀_Ilo
  have eIhi : f₂ I'.hi = I.hi := (hf₂_S₀ _ (by simp [S₀])).trans hf₀_Ihi
  have eKlo : f₂ K'.lo = K.lo := (hf₂_S₀ _ (by simp [S₀])).trans hf₀_Klo
  have eKhi : f₂ K'.hi = K.hi := (hf₂_S₀ _ (by simp [S₀])).trans hf₀_Khi
  let J : StrictInterval L := ⟨f₂ J'.lo, f₂ J'.hi, hf₂_mono _ hS₂.2.2.2.2.1 _ hS₂.2.2.2.2.2 J'.lt⟩
  have hIJ : allenClassify I J = a := hIJ' ▸ allenClassify_eq_of_compare _ _ _ _
    (eIlo ▸ hcmp _ hS₂.1 _ hS₂.2.2.2.2.1) (eIlo ▸ hcmp _ hS₂.1 _ hS₂.2.2.2.2.2)
    (eIhi ▸ hcmp _ hS₂.2.1 _ hS₂.2.2.2.2.1) (eIhi ▸ hcmp _ hS₂.2.1 _ hS₂.2.2.2.2.2)
  have hJK : allenClassify J K = b := hJK' ▸ allenClassify_eq_of_compare _ _ _ _
    (eKlo ▸ hcmp _ hS₂.2.2.2.2.1 _ hS₂.2.2.1) (eKhi ▸ hcmp _ hS₂.2.2.2.2.1 _ hS₂.2.2.2.1)
    (eKlo ▸ hcmp _ hS₂.2.2.2.2.2 _ hS₂.2.2.1) (eKhi ▸ hcmp _ hS₂.2.2.2.2.2 _ hS₂.2.2.2.1)
  exact FullRelAlgebra.mem_mul.mpr ⟨J, by simpa [mem_allenSem_iff, hIJ] using ha,
    by simpa [mem_allenSem_iff, hJK] using hb⟩

/-- Discrete non-homomorphism contrast: over `ℤ`, semantic composition fails to preserve
`singleton .during * singleton .overlaps` at `([0, 2], [1, 3])`. -/
theorem not_allenSem_mul_eq_int :
    allenSem ℤ (AllenRelation.singleton .during) *
      allenSem ℤ (AllenRelation.singleton .overlaps) ≠
      allenSem ℤ (AllenRelation.singleton .during * AllenRelation.singleton .overlaps) := by
  intro heq
  let I : StrictInterval ℤ := ⟨0, 2, by decide⟩; let K : StrictInterval ℤ := ⟨1, 3, by decide⟩
  have hIK := (allenClassify_eq_overlaps_iff I K).mpr ⟨by decide, by decide, by decide⟩
  have hmem : (I, K) ∈
      allenSem ℤ (AllenRelation.singleton .during * AllenRelation.singleton .overlaps) := by
    simp only [mem_allenSem_iff, hIK, AllenRelation.singleton_mul_singleton]; decide
  rw [← heq, FullRelAlgebra.mem_mul] at hmem; rcases hmem with ⟨J, hIJ, hJK⟩
  simp only [mem_allenSem_iff, AllenRelation.singleton_toFun, decide_eq_true_eq] at hIJ hJK
  have h1 : (2 : ℤ) < J.hi := ((allenClassify_eq_during_iff I J).mp hIJ).2
  have h2 : J.hi < (3 : ℤ) := ((allenClassify_eq_overlaps_iff J K).mp hJK).2.2; omega

/-- Monoid instance on `AllenRelation`, pulled back along `allenSem ℚ`. -/
instance AllenRelation.instMonoid : Monoid AllenRelation where
  mul_assoc x y z := by
    apply allenSem_injective ℚ; simp only [← allenSem_mul_eq_dense]; exact mul_assoc _ _ _
  one_mul x := by
    apply allenSem_injective ℚ; simp only [← allenSem_mul_eq_dense, allenSem_one, one_mul]
  mul_one x := by
    apply allenSem_injective ℚ; simp only [← allenSem_mul_eq_dense, allenSem_one, mul_one]

/-- Tarski `RelationAlgebra` instance on `AllenRelation`, pulled back along `allenSem ℚ`. -/
instance AllenRelation.instRelationAlgebra : RelationAlgebra AllenRelation where
  toBooleanAlgebra := AllenRelation.instBooleanAlgebra
  toMonoid := AllenRelation.instMonoid
  toStar := AllenRelation.instStar
  star_involutive x := by apply allenSem_injective ℚ; simp only [allenSem_star, star_star]
  star_mul x y := by
    apply allenSem_injective ℚ; simp only [allenSem_star, ← allenSem_mul_eq_dense, star_mul]
  sup_mul x y z := by
    apply allenSem_injective ℚ
    simp only [allenSem_sup, ← allenSem_mul_eq_dense, RelationAlgebra.sup_mul]
  star_sup x y := by
    apply allenSem_injective ℚ; simp only [allenSem_star, allenSem_sup, RelationAlgebra.star_sup]
  inf_mul_eq_bot_iff x y z := by
    rw [← (allenSem_injective ℚ).eq_iff (a := x ⊓ y * z) (b := ⊥),
      ← (allenSem_injective ℚ).eq_iff (a := y ⊓ x * star z) (b := ⊥), allenSem_inf, allenSem_inf,
      ← allenSem_mul_eq_dense, ← allenSem_mul_eq_dense, allenSem_bot, allenSem_star,
      RelationAlgebra.inf_mul_eq_bot_iff]

/-- `AllenRelation` is an integral relation algebra (`1 = singleton .eq` is an atom). -/
instance AllenRelation.instIsIntegral : RelationAlgebra.IsIntegral AllenRelation where
  isAtom_one := by
    refine ⟨fun h ↦ ?_, fun R hR ↦ AllenRelation.ext (funext fun a ↦ ?_)⟩
    · have h1 := congrArg (fun x : AllenRelation ↦ x.toFun .eq) h
      rw [AllenRelation.one_toFun, AllenRelation.bot_toFun] at h1
      exact Bool.false_ne_true (h1.symm.trans rfl)
    · rcases lt_iff_le_not_ge.mp hR with ⟨hRle, hnot⟩
      by_cases ha : a = .eq
      · by_contra htrue
        have hRt : R.toFun .eq = true := Bool.eq_true_of_not_eq_false (ha ▸ htrue)
        exact hnot fun b hb ↦ by
          rw [AllenRelation.one_toFun, decide_eq_true_eq] at hb; exact hb ▸ hRt
      · cases hRa : R.toFun a
        · rfl
        · have h1a := hRle a hRa
          rw [AllenRelation.one_toFun, decide_eq_true_eq] at h1a; exact absurd h1a ha

/-- Associativity of Allen's 13-atom composition table across all 8,192 relations. -/
theorem allenThirteenRelations_compositionTable_assoc :
    ∀ x y z : AllenRelation, (x * y) * z = x * (y * z) := fun x y z ↦ mul_assoc x y z

end AllenAlgebra

/-! ### Section 4: Endpoint-Convex Tractable Subalgebra Closure -/

section EndpointConvex

/-- Order comparison constraint allowed on a pair of interval endpoints. -/
inductive EndpointOp : Type | lt | le | eq | ge | gt | any deriving DecidableEq

/-- Evaluate an `EndpointOp` against a concrete `Ordering`. -/
@[expose] def EndpointOp.eval : EndpointOp → Ordering → Bool
  | .lt, .lt => true | .lt, _ => false | .le, .lt => true | .le, .eq => true
  | .le, .gt => false | .eq, .eq => true | .eq, _ => false | .ge, .gt => true
  | .ge, .eq => true | .ge, .lt => false | .gt, .gt => true | .gt, _ => false | .any, _ => true

/-- Reverse an `EndpointOp` under swapping the compared arguments. -/
@[expose] def EndpointOp.flip : EndpointOp → EndpointOp
  | .lt => .gt | .le => .ge | .eq => .eq | .ge => .le | .gt => .lt | .any => .any

/-- Meet of two `EndpointOp` constraints, returning `none` when inconsistent. -/
@[expose] def EndpointOp.inter : EndpointOp → EndpointOp → Option EndpointOp
  | .any, op => some op | op, .any => some op
  | .lt, .lt => some .lt | .lt, .le => some .lt | .le, .lt => some .lt | .le, .le => some .le
  | .le, .eq => some .eq | .eq, .le => some .eq | .eq, .eq => some .eq | .eq, .ge => some .eq
  | .ge, .eq => some .eq | .ge, .ge => some .ge | .ge, .gt => some .gt | .gt, .ge => some .gt
  | .gt, .gt => some .gt | .le, .ge => some .eq | .ge, .le => some .eq | _, _ => none

/-- Four-coordinate endpoint-comparison constraint on `(a₁, a₂, b₁, b₂)`. -/
@[ext]
structure EndpointConstraint : Type where
  /-- Constraint on `(a₁, a₂)`. -/ loLo : EndpointOp
  /-- Constraint on `(a₁, b₂)`. -/ loHi : EndpointOp
  /-- Constraint on `(b₁, a₂)`. -/ hiLo : EndpointOp
  /-- Constraint on `(b₁, b₂)`. -/ hiHi : EndpointOp
  deriving DecidableEq

/-- The `AllenRelation` cut out by an `EndpointConstraint`. -/
@[expose] def ofEndpointConstraint (c : EndpointConstraint) : AllenRelation :=
  ⟨fun a ↦ let p := a.endpointProfile
    c.loLo.eval p.1 && c.loHi.eval p.2.1 && c.hiLo.eval p.2.2.1 && c.hiHi.eval p.2.2.2⟩

/-- Predicate asserting that an `AllenRelation` belongs to the endpoint-convex subalgebra. -/
def IsEndpointConvex (R : AllenRelation) : Prop :=
  ∃ c : EndpointConstraint, R = ofEndpointConstraint c

theorem isEndpointConvex_def (R : AllenRelation) :
    IsEndpointConvex R ↔ ∃ c : EndpointConstraint, R = ofEndpointConstraint c := Iff.rfl

/-- Converse of an `EndpointConstraint`, swapping intervals `1 ↔ 2`. -/
@[expose] def EndpointConstraint.converse (c : EndpointConstraint) : EndpointConstraint where
  loLo := c.loLo.flip; loHi := c.hiLo.flip; hiLo := c.loHi.flip; hiHi := c.hiHi.flip

/-- Meet of two `EndpointConstraint`s, collapsing to an unsatisfiable constraint if inconsistent. -/
@[expose] def EndpointConstraint.inter (c₁ c₂ : EndpointConstraint) : EndpointConstraint :=
  match EndpointOp.inter c₁.loLo c₂.loLo, EndpointOp.inter c₁.loHi c₂.loHi,
    EndpointOp.inter c₁.hiLo c₂.hiLo, EndpointOp.inter c₁.hiHi c₂.hiHi with
  | some o1, some o2, some o3, some o4 => ⟨o1, o2, o3, o4⟩ | _, _, _, _ => ⟨.lt, .gt, .lt, .lt⟩

theorem isEndpointConvex_bot : IsEndpointConvex ⊥ :=
  ⟨⟨.lt, .gt, .lt, .lt⟩, AllenRelation.ext (funext fun a ↦ by cases a <;> rfl)⟩

theorem isEndpointConvex_top : IsEndpointConvex ⊤ :=
  ⟨⟨.any, .any, .any, .any⟩, AllenRelation.ext (funext fun a ↦ by cases a <;> rfl)⟩

theorem isEndpointConvex_one : IsEndpointConvex 1 :=
  ⟨⟨.eq, .any, .any, .eq⟩, AllenRelation.ext (funext fun a ↦ by cases a <;> rfl)⟩

private def atomConstraint : AllenAtom → EndpointConstraint
  | .before => ⟨.lt, .lt, .lt, .lt⟩ | .after => ⟨.gt, .gt, .gt, .gt⟩
  | .meets => ⟨.lt, .lt, .eq, .lt⟩ | .metBy => ⟨.gt, .eq, .gt, .gt⟩
  | .overlaps => ⟨.lt, .lt, .gt, .lt⟩ | .overlappedBy => ⟨.gt, .lt, .gt, .gt⟩
  | .starts => ⟨.eq, .lt, .gt, .lt⟩ | .startedBy => ⟨.eq, .lt, .gt, .gt⟩
  | .during => ⟨.gt, .lt, .gt, .lt⟩ | .contains => ⟨.lt, .lt, .gt, .gt⟩
  | .finishes => ⟨.gt, .lt, .gt, .eq⟩ | .finishedBy => ⟨.lt, .lt, .gt, .eq⟩
  | .eq => ⟨.eq, .lt, .gt, .eq⟩

theorem isEndpointConvex_singleton (a : AllenAtom) : IsEndpointConvex (AllenRelation.singleton a) :=
  ⟨atomConstraint a, AllenRelation.ext (funext fun x ↦ by cases a <;> cases x <;> rfl)⟩

private theorem endpointOp_inter_eval (op₁ op₂ : EndpointOp) (r : Ordering) :
    (match EndpointOp.inter op₁ op₂ with
      | some op₃ => op₃.eval r | none => false) = (op₁.eval r && op₂.eval r) := by
  cases op₁ <;> cases op₂ <;> cases r <;> rfl

private theorem bool_and4_inter (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Bool) :
    ((a₁ && b₁) && (a₂ && b₂) && (a₃ && b₃) && (a₄ && b₄)) =
      ((a₁ && a₂ && a₃ && a₄) && (b₁ && b₂ && b₃ && b₄)) := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases a₄ <;>
    cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> rfl

private theorem ofEndpointConstraint_inter (c₁ c₂ : EndpointConstraint) :
    ofEndpointConstraint c₁ ⊓ ofEndpointConstraint c₂ = ofEndpointConstraint (c₁.inter c₂) := by
  refine AllenRelation.ext (funext fun a ↦ ?_)
  have hbot : (ofEndpointConstraint ⟨.lt, .gt, .lt, .lt⟩).toFun a = false := by cases a <;> rfl
  have e1 := endpointOp_inter_eval c₁.loLo c₂.loLo a.endpointProfile.1
  have e2 := endpointOp_inter_eval c₁.loHi c₂.loHi a.endpointProfile.2.1
  have e3 := endpointOp_inter_eval c₁.hiLo c₂.hiLo a.endpointProfile.2.2.1
  have e4 := endpointOp_inter_eval c₁.hiHi c₂.hiHi a.endpointProfile.2.2.2
  simp only [AllenRelation.inf_toFun, EndpointConstraint.inter, ofEndpointConstraint] at hbot ⊢
  rw [← bool_and4_inter]
  cases h1 : EndpointOp.inter c₁.loLo c₂.loLo <;>
    cases h2 : EndpointOp.inter c₁.loHi c₂.loHi <;>
    cases h3 : EndpointOp.inter c₁.hiLo c₂.hiLo <;>
    cases h4 : EndpointOp.inter c₁.hiHi c₂.hiHi <;>
    simp only [h1, h2, h3, h4] at e1 e2 e3 e4 <;> dsimp only
  all_goals
    (first
      | rw [e1, e2, e3, e4]
      | (rw [hbot]; simp only [← e1, ← e2, ← e3, ← e4, Bool.false_and, Bool.and_false]))

/-- `IsEndpointConvex` is closed under meet `⊓`. -/
theorem isEndpointConvex_inf {R S : AllenRelation}
    (hR : IsEndpointConvex R) (hS : IsEndpointConvex S) : IsEndpointConvex (R ⊓ S) := by
  rcases hR with ⟨c₁, rfl⟩; rcases hS with ⟨c₂, rfl⟩
  exact ⟨c₁.inter c₂, ofEndpointConstraint_inter c₁ c₂⟩

private theorem endpointOp_flip_eval (op : EndpointOp) (r : Ordering) :
    op.flip.eval r = op.eval r.swap := by cases op <;> cases r <;> rfl

private theorem bool_and4_swap (a b c d : Bool) : (a && c && b && d) = (a && b && c && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- `IsEndpointConvex` is closed under relational converse `star`. -/
theorem isEndpointConvex_star {R : AllenRelation} (hR : IsEndpointConvex R) :
    IsEndpointConvex (star R) := by
  rcases hR with ⟨c, rfl⟩; refine ⟨c.converse, AllenRelation.ext (funext fun a ↦ ?_)⟩
  simp only [AllenRelation.star_toFun, ofEndpointConstraint, EndpointConstraint.converse,
    allenAtom_endpointProfile_converse, endpointOp_flip_eval]
  exact bool_and4_swap _ _ _ _

private def allEndpointOps : List EndpointOp := [.lt, .le, .eq, .ge, .gt, .any]

private theorem mem_allEndpointOps (op : EndpointOp) : op ∈ allEndpointOps := by
  cases op <;> simp [allEndpointOps]

private def atomToBit : AllenAtom → Nat
  | .before => 0 | .after => 1 | .meets => 2 | .metBy => 3 | .overlaps => 4
  | .overlappedBy => 5 | .starts => 6 | .startedBy => 7 | .during => 8 | .contains => 9
  | .finishes => 10 | .finishedBy => 11 | .eq => 12

private def bitToAtom : Nat → AllenAtom
  | 0 => .before | 1 => .after | 2 => .meets | 3 => .metBy | 4 => .overlaps
  | 5 => .overlappedBy | 6 => .starts | 7 => .startedBy | 8 => .during | 9 => .contains
  | 10 => .finishes | 11 => .finishedBy | _ => .eq

private theorem bitToAtom_atomToBit (a : AllenAtom) : bitToAtom (atomToBit a) = a := by
  cases a <;> rfl

private theorem atomToBit_bitToAtom {k : Nat} (hk : k < 13) : atomToBit (bitToAtom k) = k := by
  match k with | 0|1|2|3|4|5|6|7|8|9|10|11|12 => rfl | _ + 13 => omega

private def bitVal (b : Bool) : Nat := if b then 1 else 0

private theorem bitVal_le_one (b : Bool) : bitVal b ≤ 1 := by cases b <;> decide

private def relToMask (R : AllenRelation) : Nat :=
  AllenAtom.allAtoms.foldr (fun a acc ↦ bitVal (R.toFun a) + 2 * acc) 0

private def maskToRel (m : Nat) : AllenRelation := ⟨fun a ↦ ((m / 2 ^ atomToBit a) % 2) == 1⟩

private theorem foldr_bit_div_mod (xs : List AllenAtom) (R : AllenRelation) (k : Nat) :
    ((xs.foldr (fun a acc ↦ bitVal (R.toFun a) + 2 * acc) 0) / 2 ^ k) % 2 =
      match xs[k]? with | some a => bitVal (R.toFun a) | none => 0 := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    have hx := bitVal_le_one (R.toFun x)
    cases k with
    | zero => simp only [List.foldr_cons, Nat.pow_zero, Nat.div_one, List.getElem?_cons_zero]; omega
    | succ k =>
      simp only [List.foldr_cons, List.getElem?_cons_succ, Nat.pow_succ, Nat.mul_comm _ 2,
        ← Nat.div_div_eq_div_mul]
      have hdiv : (bitVal (R.toFun x) + 2 * xs.foldr
          (fun a acc ↦ bitVal (R.toFun a) + 2 * acc) 0) / 2 =
          xs.foldr (fun a acc ↦ bitVal (R.toFun a) + 2 * acc) 0 := by omega
      rw [hdiv]; exact ih k

private theorem maskToRel_relToMask (R : AllenRelation) : maskToRel (relToMask R) = R := by
  refine AllenRelation.ext (funext fun a ↦ ?_); simp only [maskToRel, relToMask, foldr_bit_div_mod]
  have hidx : AllenAtom.allAtoms[atomToBit a]? = some a := by cases a <;> decide
  rw [hidx]; dsimp only; cases R.toFun a <;> rfl

private inductive ConvexBST : Type
  | leaf | node (key : Nat) (c : EndpointConstraint) (l r : ConvexBST)

private def bstOfSorted : Nat → List (Nat × EndpointConstraint) → ConvexBST
  | 0, _ | _, [] => .leaf
  | fuel + 1, xs =>
    let m := xs.length / 2
    match xs[m]? with
    | none => .leaf
    | some (k, c) => .node k c (bstOfSorted fuel (xs.take m)) (bstOfSorted fuel (xs.drop (m + 1)))

private def bstLookup (t : ConvexBST) (k : Nat) : Option EndpointConstraint :=
  match t with
  | .leaf => none
  | .node k₀ c₀ l r => if k < k₀ then bstLookup l k else if k₀ < k then bstLookup r k else some c₀

private def bstAll (t : ConvexBST) (p : Nat → EndpointConstraint → Bool) : Bool :=
  match t with | .leaf => true | .node k c l r => p k c && bstAll l p && bstAll r p

private theorem bstAll_spec (t : ConvexBST) (p : Nat → EndpointConstraint → Bool)
    (ht : bstAll t p = true) (k : Nat) (c : EndpointConstraint) (h : bstLookup t k = some c) :
    p k c = true := by
  induction t with
  | leaf => contradiction
  | node k₀ c₀ l r ihl ihr =>
    simp only [bstAll, Bool.and_eq_true] at ht; simp only [bstLookup] at h
    split_ifs at h with h1 h2
    · exact ihl ht.1.2 h
    · exact ihr ht.2 h
    · have hk : k = k₀ := Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
      have hc : c₀ = c := Option.some.inj h; subst hk; subst hc; exact ht.1.1

private def convexPairs83 : List (Nat × EndpointConstraint) :=
  [(0, ⟨.lt, .lt, .lt, .eq⟩), (1, ⟨.lt, .lt, .lt, .lt⟩), (2, ⟨.ge, .gt, .ge, .ge⟩),
   (4, ⟨.lt, .lt, .eq, .lt⟩), (5, ⟨.lt, .lt, .le, .lt⟩), (8, ⟨.ge, .eq, .ge, .ge⟩),
   (10, ⟨.ge, .ge, .ge, .ge⟩), (16, ⟨.lt, .lt, .gt, .lt⟩), (20, ⟨.lt, .lt, .ge, .lt⟩),
   (21, ⟨.lt, .lt, .any, .lt⟩), (32, ⟨.gt, .lt, .ge, .gt⟩), (40, ⟨.gt, .le, .ge, .gt⟩),
   (42, ⟨.gt, .any, .ge, .gt⟩), (64, ⟨.eq, .lt, .ge, .lt⟩), (80, ⟨.le, .lt, .gt, .lt⟩),
   (84, ⟨.le, .lt, .ge, .lt⟩), (85, ⟨.le, .lt, .any, .lt⟩), (128, ⟨.eq, .lt, .ge, .gt⟩),
   (160, ⟨.ge, .lt, .ge, .gt⟩), (168, ⟨.ge, .le, .ge, .gt⟩), (170, ⟨.ge, .any, .ge, .gt⟩),
   (256, ⟨.gt, .lt, .ge, .lt⟩), (320, ⟨.ge, .lt, .ge, .lt⟩), (336, ⟨.any, .lt, .gt, .lt⟩),
   (340, ⟨.any, .lt, .ge, .lt⟩), (341, ⟨.any, .lt, .any, .lt⟩), (512, ⟨.lt, .lt, .ge, .gt⟩),
   (640, ⟨.le, .lt, .ge, .gt⟩), (672, ⟨.any, .lt, .ge, .gt⟩), (680, ⟨.any, .le, .ge, .gt⟩),
   (682, ⟨.any, .any, .ge, .gt⟩), (1024, ⟨.gt, .lt, .ge, .eq⟩), (1056, ⟨.gt, .lt, .ge, .ge⟩),
   (1064, ⟨.gt, .le, .ge, .ge⟩), (1066, ⟨.gt, .any, .ge, .ge⟩), (1280, ⟨.gt, .lt, .ge, .le⟩),
   (1312, ⟨.gt, .lt, .ge, .any⟩), (1320, ⟨.gt, .le, .ge, .any⟩), (1322, ⟨.gt, .any, .ge, .any⟩),
   (2048, ⟨.lt, .lt, .ge, .eq⟩), (2064, ⟨.lt, .lt, .gt, .le⟩), (2068, ⟨.lt, .lt, .ge, .le⟩),
   (2069, ⟨.lt, .lt, .any, .le⟩), (2560, ⟨.lt, .lt, .ge, .ge⟩), (2576, ⟨.lt, .lt, .gt, .any⟩),
   (2580, ⟨.lt, .lt, .ge, .any⟩), (2581, ⟨.lt, .lt, .any, .any⟩), (4096, ⟨.eq, .lt, .ge, .eq⟩),
   (4160, ⟨.eq, .lt, .ge, .le⟩), (4224, ⟨.eq, .lt, .ge, .ge⟩), (4288, ⟨.eq, .lt, .ge, .any⟩),
   (5120, ⟨.ge, .lt, .ge, .eq⟩), (5280, ⟨.ge, .lt, .ge, .ge⟩), (5288, ⟨.ge, .le, .ge, .ge⟩),
   (5290, ⟨.ge, .any, .ge, .ge⟩), (5440, ⟨.ge, .lt, .ge, .le⟩), (5600, ⟨.ge, .lt, .ge, .any⟩),
   (5608, ⟨.ge, .le, .ge, .any⟩), (5610, ⟨.ge, .any, .ge, .any⟩), (6144, ⟨.le, .lt, .ge, .eq⟩),
   (6224, ⟨.le, .lt, .gt, .le⟩), (6228, ⟨.le, .lt, .ge, .le⟩), (6229, ⟨.le, .lt, .any, .le⟩),
   (6784, ⟨.le, .lt, .ge, .ge⟩), (6864, ⟨.le, .lt, .gt, .any⟩), (6868, ⟨.le, .lt, .ge, .any⟩),
   (6869, ⟨.le, .lt, .any, .any⟩), (7168, ⟨.any, .lt, .ge, .eq⟩), (7504, ⟨.any, .lt, .gt, .le⟩),
   (7508, ⟨.any, .lt, .ge, .le⟩), (7509, ⟨.any, .lt, .any, .le⟩), (7840, ⟨.any, .lt, .ge, .ge⟩),
   (7848, ⟨.any, .le, .ge, .ge⟩), (7850, ⟨.any, .any, .ge, .ge⟩), (8176, ⟨.any, .lt, .gt, .any⟩),
   (8180, ⟨.any, .lt, .ge, .any⟩), (8181, ⟨.any, .lt, .any, .any⟩), (8184, ⟨.any, .le, .gt, .any⟩),
   (8186, ⟨.any, .any, .gt, .any⟩), (8188, ⟨.any, .le, .ge, .any⟩), (8189, ⟨.any, .le, .any, .any⟩),
   (8190, ⟨.any, .any, .ge, .any⟩), (8191, ⟨.any, .any, .any, .any⟩)]

private def convexBST : ConvexBST := bstOfSorted 8 convexPairs83

private def bitOrLoop (p : Nat → Bool) (f : Nat → Nat) : Nat → Nat
  | 0 => 0 | n + 1 => if p n then bitOrLoop p f n ||| f n else bitOrLoop p f n

private def mulMasks (m₁ m₂ : Nat) : Nat :=
  bitOrLoop (fun j ↦ (m₂ / 2 ^ j) % 2 == 1) (fun j ↦
    bitOrLoop (fun i ↦ (m₁ / 2 ^ i) % 2 == 1)
      (fun i ↦ relToMask (AllenAtom.atomMul (bitToAtom i) (bitToAtom j))) 13) 13

private theorem lor_bit_eq_one_iff (x y k : Nat) :
    ((x ||| y) / 2 ^ k) % 2 = 1 ↔ (x / 2 ^ k) % 2 = 1 ∨ (y / 2 ^ k) % 2 = 1 := by
  have h1 : ((x ||| y) / 2 ^ k) % 2 =
      if (x / 2 ^ k) % 2 == 1 || (y / 2 ^ k) % 2 == 1 then 1 else 0 := by
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_or_distrib, ← Nat.and_one_is_mod, ← Nat.and_one_is_mod, ← Nat.and_one_is_mod,
      Nat.and_or_distrib_right]
    have hx : (x >>> k) &&& 1 = 0 ∨ (x >>> k) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
    have hy : (y >>> k) &&& 1 = 0 ∨ (y >>> k) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
    rcases hx with a | a <;> rcases hy with b | b <;> simp [a, b]
  rw [h1]; simp only [ite_eq_left_iff, Bool.or_eq_true, beq_iff_eq, zero_ne_one, imp_false, not_not]

private theorem bitOrLoop_bit_iff (p : Nat → Bool) (f : Nat → Nat) (n k : Nat) :
    ((bitOrLoop p f n) / 2 ^ k) % 2 = 1 ↔ ∃ i < n, p i = true ∧ (f i / 2 ^ k) % 2 = 1 := by
  induction n with | zero => simp [bitOrLoop] | succ n ih =>
    simp only [bitOrLoop]; split_ifs with hn
    · rw [lor_bit_eq_one_iff, ih]
      exact ⟨fun h ↦ h.elim (fun ⟨i, hi, hp, hf⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hp, hf⟩)
          (fun hf ↦ ⟨n, Nat.lt_succ_self n, hn, hf⟩),
        fun ⟨i, hi, hp, hf⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
          (fun hlt ↦ Or.inl ⟨i, hlt, hp, hf⟩) fun h ↦ Or.inr (h ▸ hf)⟩
    · rw [ih]; exact ⟨fun ⟨i, hi, hp, hf⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hp, hf⟩,
        fun ⟨i, hi, hp, hf⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (fun h ↦ ⟨i, h, hp, hf⟩)
          fun h ↦ absurd (h ▸ hp) hn⟩

private theorem maskToRel_toFun_eq_true_iff (m : Nat) (a : AllenAtom) :
    (maskToRel m).toFun a = true ↔ (m / 2 ^ atomToBit a) % 2 = 1 := by
  simp only [maskToRel, beq_iff_eq]

private theorem mulMasks_bit_iff (m₁ m₂ k : Nat) :
    (mulMasks m₁ m₂ / 2 ^ k) % 2 = 1 ↔ ∃ j < 13, (m₂ / 2 ^ j) % 2 = 1 ∧
      ∃ i < 13, (m₁ / 2 ^ i) % 2 = 1 ∧
        (relToMask (AllenAtom.atomMul (bitToAtom i) (bitToAtom j)) / 2 ^ k) % 2 = 1 := by
  rw [mulMasks, bitOrLoop_bit_iff]
  refine ⟨fun ⟨j, hj, hm₂, hloop⟩ ↦ ?_, fun ⟨j, hj, hm₂, i, hi, hm₁, hat⟩ ↦ ?_⟩
  · rw [bitOrLoop_bit_iff] at hloop; rcases hloop with ⟨i, hi, hm₁, hat⟩
    exact ⟨j, hj, beq_iff_eq.mp hm₂, i, hi, beq_iff_eq.mp hm₁, hat⟩
  · refine ⟨j, hj, beq_iff_eq.mpr hm₂, ?_⟩; rw [bitOrLoop_bit_iff]
    exact ⟨i, hi, beq_iff_eq.mpr hm₁, hat⟩

private theorem maskToRel_mulMasks (m₁ m₂ : Nat) :
    maskToRel (mulMasks m₁ m₂) = maskToRel m₁ * maskToRel m₂ := by
  refine AllenRelation.ext (funext fun c ↦ Bool.eq_iff_iff.mpr ?_)
  rw [AllenRelation.mul_toFun_eq_true_iff, maskToRel_toFun_eq_true_iff, mulMasks_bit_iff]
  constructor
  · rintro ⟨j, hj, hm₂, i, hi, hm₁, hat⟩
    refine ⟨bitToAtom i, bitToAtom j, ?_, ?_, ?_⟩
    · rw [maskToRel_toFun_eq_true_iff, atomToBit_bitToAtom hi]; exact hm₁
    · rw [maskToRel_toFun_eq_true_iff, atomToBit_bitToAtom hj]; exact hm₂
    · have hc := congrArg (fun R : AllenRelation ↦ R.toFun c)
        (maskToRel_relToMask (AllenAtom.atomMul (bitToAtom i) (bitToAtom j)))
      rw [← hc, maskToRel_toFun_eq_true_iff]; exact hat
  · rintro ⟨a, b, ha, hb, hab⟩
    rw [maskToRel_toFun_eq_true_iff] at ha hb
    refine ⟨atomToBit b, by cases b <;> decide, hb, atomToBit a, by cases a <;> decide, ha, ?_⟩
    have hc := congrArg (fun R : AllenRelation ↦ R.toFun c)
      (maskToRel_relToMask (AllenAtom.atomMul a b))
    rw [bitToAtom_atomToBit, bitToAtom_atomToBit]
    rw [← hc, maskToRel_toFun_eq_true_iff] at hab; exact hab

private theorem convexBST_master_aux :
    (bstAll convexBST (fun k c ↦ relToMask (ofEndpointConstraint c) == k) &&
      allEndpointOps.all (fun o1 ↦ allEndpointOps.all fun o2 ↦ allEndpointOps.all fun o3 ↦
        allEndpointOps.all fun o4 ↦
          (bstLookup convexBST (relToMask (ofEndpointConstraint ⟨o1, o2, o3, o4⟩))).isSome) &&
      bstAll convexBST (fun m₁ _ ↦ bstAll convexBST (fun m₂ _ ↦
        (bstLookup convexBST (mulMasks m₁ m₂)).isSome))) = true := by decide

/-- `IsEndpointConvex` is closed under Allen composition `*`. -/
theorem isEndpointConvex_mul {R S : AllenRelation}
    (hR : IsEndpointConvex R) (hS : IsEndpointConvex S) : IsEndpointConvex (R * S) := by
  rcases hR with ⟨⟨o1, o2, o3, o4⟩, rfl⟩; rcases hS with ⟨⟨p1, p2, p3, p4⟩, rfl⟩
  have hm := convexBST_master_aux; simp only [Bool.and_eq_true] at hm
  have hall_in := hm.1.2; simp only [List.all_eq_true, Option.isSome_iff_exists] at hall_in
  obtain ⟨c₁, hc₁⟩ := hall_in o1 (mem_allEndpointOps o1) o2 (mem_allEndpointOps o2) o3
    (mem_allEndpointOps o3) o4 (mem_allEndpointOps o4)
  obtain ⟨c₂, hc₂⟩ := hall_in p1 (mem_allEndpointOps p1) p2 (mem_allEndpointOps p2) p3
    (mem_allEndpointOps p3) p4 (mem_allEndpointOps p4)
  have h1 := bstAll_spec convexBST _ hm.2 _ c₁ hc₁
  obtain ⟨c₃, hc₃⟩ := Option.isSome_iff_exists.mp (bstAll_spec convexBST _ h1 _ c₂ hc₂)
  have hk3 := beq_iff_eq.mp (bstAll_spec convexBST _ hm.1.1 _ c₃ hc₃)
  refine ⟨c₃, ?_⟩
  have hrel : maskToRel (mulMasks (relToMask (ofEndpointConstraint ⟨o1, o2, o3, o4⟩))
      (relToMask (ofEndpointConstraint ⟨p1, p2, p3, p4⟩))) = ofEndpointConstraint c₃ :=
    (congrArg maskToRel hk3.symm).trans (maskToRel_relToMask _)
  rwa [maskToRel_mulMasks, maskToRel_relToMask, maskToRel_relToMask] at hrel

/-- Negative witness: the disjunction `before ⊔ after` is not endpoint-convex. -/
theorem not_isEndpointConvex_before_or_after :
    ¬ IsEndpointConvex (AllenRelation.singleton .before ⊔ AllenRelation.singleton .after) := by
  rintro ⟨c, hc⟩
  have h := fun a ↦ congrArg (fun R : AllenRelation ↦ R.toFun a) hc
  have hb := h .before; have ha := h .after; have he := h .eq
  simp only [AllenRelation.sup_toFun, AllenRelation.singleton_toFun, ofEndpointConstraint,
    AllenAtom.endpointProfile] at hb ha he
  have hbot : ∀ op : EndpointOp, op.eval .lt = true → op.eval .gt = true → op = .any :=
    fun op hlt hgt ↦ by cases op <;> simp_all [EndpointOp.eval]
  have hsplit : ∀ r, (c.loLo.eval r && c.loHi.eval r && c.hiLo.eval r && c.hiHi.eval r) = true →
      c.loLo.eval r = true ∧ c.loHi.eval r = true ∧ c.hiLo.eval r = true ∧ c.hiHi.eval r = true :=
    fun r hr ↦ by simp only [Bool.and_eq_true] at hr; exact ⟨hr.1.1.1, hr.1.1.2, hr.1.2, hr.2⟩
  have hb' := hsplit .lt (by simpa using hb.symm); have ha' := hsplit .gt (by simpa using ha.symm)
  rw [hbot c.loLo hb'.1 ha'.1, hbot c.loHi hb'.2.1 ha'.2.1,
    hbot c.hiLo hb'.2.2.1 ha'.2.2.1, hbot c.hiHi hb'.2.2.2 ha'.2.2.2] at he
  simp [EndpointOp.eval] at he

end EndpointConvex

end PaperLib.Order.SimplificationHausdorffAllen
