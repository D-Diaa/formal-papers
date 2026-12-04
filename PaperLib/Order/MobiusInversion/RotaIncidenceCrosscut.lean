module

public import PaperLib.Order.MobiusInversion.CrapoComplement
public import PaperLib.Order.MobiusInversion.MaximalChainBound
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex

import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra
import PaperLib.Order.MobiusInversion.Inversion
import PaperLib.Order.Partition.Mobius
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Antichain
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rota's Theory of Möbius Functions: Incidence Algebras, Philip Hall, Weisner, and Crosscut

This module provides a unified development of Gian-Carlo Rota's foundational theory of Möbius
functions on locally finite partial orders and lattices, verified using only standard Lean axioms.

## Main declarations

- **Order complex of open intervals and strict-chain enumeration**:
  `PaperLib.Order.openIntervalOrderComplex`, `PaperLib.Order.openIntervalFaces`,
  `PaperLib.Order.strictChainCardFinsets`, `PaperLib.Order.evenChainCount`,
  `PaperLib.Order.oddChainCount`, and `PaperLib.Order.reducedEulerCharOrderComplex`, with
  complete `_def`, `_iff` / `_apply`, and `@[grind =]` API.
- **Incidence algebra, Möbius inversion, Neumann expansion, and Philip Hall's theorem**:
  `PaperLib.Order.incidenceAlgebra_mobiusInversion_philipHallEuler`.
- **Weisner's theorem and complementation vanishing**:
  `PaperLib.Order.weisnerTheorem_latticeMobius_complementSumZero`.
- **Rota's crosscut theorem**: `PaperLib.Order.IsCrosscutAntichain` (with `_def`/`_iff` API) and
  `PaperLib.Order.rotaCrosscutTheorem_antichainSpanning_mobius`.
- **Canonical lattice evaluations**: `PaperLib.Order.booleanLattice_mu_bot_top` and
  `PaperLib.Order.subspaceLattice_mu_bot_top`, together with concrete non-vacuity and sharpness
  examples.
-/

public section

open Finset

namespace PaperLib.Order

/-! ### 1. Open-Interval Order Complex and Strict-Chain Enumeration Definitions -/

section OrderComplexDefs

variable {P : Type*} [PartialOrder P]

/-- The abstract simplicial order complex on the open interval `(x, y)` of a partial order `P`. -/
noncomputable def openIntervalOrderComplex (x y : P) :
    AbstractSimplicialComplex (Set.Ioo x y) :=
  TauCeti.AbstractSimplicialComplex.orderComplex (Set.Ioo x y)

/-- Definitional expansion of `PaperLib.Order.openIntervalOrderComplex`. -/
theorem openIntervalOrderComplex_def (x y : P) :
    openIntervalOrderComplex x y =
      TauCeti.AbstractSimplicialComplex.orderComplex (Set.Ioo x y) := by rfl

/-- Membership characterization for `PaperLib.Order.openIntervalOrderComplex`. -/
@[grind =]
theorem mem_openIntervalOrderComplex_iff {x y : P} {σ : Finset (Set.Ioo x y)} :
    σ ∈ openIntervalOrderComplex x y ↔
      σ.Nonempty ∧ IsChain (· ≤ ·) (↑σ : Set (Set.Ioo x y)) := by
  rw [openIntervalOrderComplex_def, TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff]

variable [LocallyFiniteOrder P]

/-- The finite set of all faces of the open-interval order complex on `(x, y)`. -/
noncomputable def openIntervalFaces (x y : P) : Finset (Finset (Set.Ioo x y)) :=
  @Finset.filter (Finset (Set.Ioo x y)) (· ∈ openIntervalOrderComplex x y)
    (Classical.decPred _) (Finset.univ : Finset (Set.Ioo x y)).powerset

/-- Definitional expansion of `PaperLib.Order.openIntervalFaces`. -/
theorem openIntervalFaces_def (x y : P) :
    openIntervalFaces x y =
      @Finset.filter (Finset (Set.Ioo x y)) (· ∈ openIntervalOrderComplex x y)
        (Classical.decPred _) (Finset.univ : Finset (Set.Ioo x y)).powerset := by rfl

/-- Membership characterization for `PaperLib.Order.openIntervalFaces`. -/
@[simp, grind =]
theorem mem_openIntervalFaces_iff {x y : P} {σ : Finset (Set.Ioo x y)} :
    σ ∈ openIntervalFaces x y ↔ σ ∈ openIntervalOrderComplex x y := by
  rw [openIntervalFaces_def, @Finset.mem_filter _ _ (Classical.decPred _),
    Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.subset_univ σ, h⟩⟩

/-- The reduced Euler characteristic `-1 + ∑ σ ∈ openIntervalFaces x y, (-1)^(|σ| - 1)` of the
open-interval order complex on `(x, y)` over a ring `R`. -/
noncomputable def reducedEulerCharOrderComplex (R : Type*) [Ring R] (x y : P) : R :=
  -1 + ∑ σ ∈ openIntervalFaces x y, (-1 : R) ^ (#σ - 1)

/-- Function-level unfolding of `PaperLib.Order.reducedEulerCharOrderComplex`. -/
theorem reducedEulerCharOrderComplex_def (R : Type*) [Ring R] :
    (reducedEulerCharOrderComplex R : P → P → R) =
      fun x y ↦ -1 + ∑ σ ∈ openIntervalFaces x y, (-1 : R) ^ (#σ - 1) := by rfl

/-- Pointwise evaluation of `PaperLib.Order.reducedEulerCharOrderComplex`. -/
@[grind =]
theorem reducedEulerCharOrderComplex_apply (R : Type*) [Ring R] (x y : P) :
    reducedEulerCharOrderComplex R x y =
      -1 + ∑ σ ∈ openIntervalFaces x y, (-1 : R) ^ (#σ - 1) := by rfl

end OrderComplexDefs

section StrictChainDefs

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] [DecidableLT P]

/-- Endpoint-inclusive strict chains in `[a, b]` of cardinality `k + 1`. -/
def strictChainCardFinsets (a b : P) (k : ℕ) : Finset (Finset P) :=
  (PosetChain.strictChainFinsetsIcc a b).filter (·.card = k + 1)

/-- Definitional expansion of `PaperLib.Order.strictChainCardFinsets`. -/
theorem strictChainCardFinsets_def (a b : P) (k : ℕ) :
    strictChainCardFinsets a b k =
      (PosetChain.strictChainFinsetsIcc a b).filter (·.card = k + 1) := by rfl

/-- Membership characterization for `PaperLib.Order.strictChainCardFinsets`. -/
@[grind =]
theorem mem_strictChainCardFinsets_iff {a b : P} {k : ℕ} {C : Finset P} :
    C ∈ strictChainCardFinsets a b k ↔
      C ∈ PosetChain.strictChainFinsetsIcc a b ∧ #C = k + 1 := by
  rw [strictChainCardFinsets_def, Finset.mem_filter]

/-- Number of endpoint-inclusive strict chains `C ∈ strictChainFinsetsIcc x y` with
`Even (|C| - 1)`. -/
noncomputable def evenChainCount (x y : P) : ℕ :=
  (@Finset.filter (Finset P) (fun C ↦ Even (#C - 1)) (Classical.decPred _)
    (PosetChain.strictChainFinsetsIcc x y)).card

/-- Function-level unfolding of `PaperLib.Order.evenChainCount`. -/
theorem evenChainCount_def :
    (evenChainCount : P → P → ℕ) = fun x y ↦
      (@Finset.filter (Finset P) (fun C ↦ Even (#C - 1)) (Classical.decPred _)
        (PosetChain.strictChainFinsetsIcc x y)).card := by rfl

/-- Pointwise evaluation of `PaperLib.Order.evenChainCount`. -/
@[grind =]
theorem evenChainCount_apply (x y : P) :
    evenChainCount x y =
      (@Finset.filter (Finset P) (fun C ↦ Even (#C - 1)) (Classical.decPred _)
        (PosetChain.strictChainFinsetsIcc x y)).card := by rfl

/-- Number of endpoint-inclusive strict chains `C ∈ strictChainFinsetsIcc x y` with
`Odd (|C| - 1)`. -/
noncomputable def oddChainCount (x y : P) : ℕ :=
  (@Finset.filter (Finset P) (fun C ↦ Odd (#C - 1)) (Classical.decPred _)
    (PosetChain.strictChainFinsetsIcc x y)).card

/-- Function-level unfolding of `PaperLib.Order.oddChainCount`. -/
theorem oddChainCount_def :
    (oddChainCount : P → P → ℕ) = fun x y ↦
      (@Finset.filter (Finset P) (fun C ↦ Odd (#C - 1)) (Classical.decPred _)
        (PosetChain.strictChainFinsetsIcc x y)).card := by rfl

/-- Pointwise evaluation of `PaperLib.Order.oddChainCount`. -/
@[grind =]
theorem oddChainCount_apply (x y : P) :
    oddChainCount x y =
      (@Finset.filter (Finset P) (fun C ↦ Odd (#C - 1)) (Classical.decPred _)
        (PosetChain.strictChainFinsetsIcc x y)).card := by rfl

end StrictChainDefs

/-! ### 2. Incidence Algebra Inversion, Neumann Expansion, and Philip Hall's Theorem -/

section PhilipHallHelpers

private lemma strictMono_id_le_fin {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f)
    (i : Fin m) : i ≤ f i := by
  induction hn : i.1 generalizing i with
  | zero => exact Fin.le_def.2 (by omega)
  | succ k ih =>
    let j : Fin m := ⟨k, by omega⟩
    have hj : j < i := Fin.lt_def.2 (by dsimp [j]; omega)
    have h1 : k ≤ (f j).1 := ih j rfl
    have h2 : (f j).1 < (f i).1 := hf hj
    exact Fin.le_def.2 (by omega)

private lemma strictMono_eq_of_image_eq {α : Type*} [PartialOrder α] [DecidableEq α] {m : ℕ}
    {x y : Fin m → α} (hx : StrictMono x) (hy : StrictMono y)
    (himg : Finset.univ.image x = Finset.univ.image y) : x = y := by
  have hmem₁ : ∀ i : Fin m, ∃ j : Fin m, y j = x i := fun i ↦ by
    rcases Finset.mem_image.1 (himg ▸ Finset.mem_image_of_mem x (Finset.mem_univ i)) with
      ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  have hmem₂ : ∀ j : Fin m, ∃ i : Fin m, x i = y j := fun j ↦ by
    rcases Finset.mem_image.1 (himg.symm ▸ Finset.mem_image_of_mem y (Finset.mem_univ j)) with
      ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  choose f hf using hmem₁
  choose g hg using hmem₂
  have hf_mono : StrictMono f := fun _ _ h ↦ hy.lt_iff_lt.1 (by rw [hf, hf]; exact hx h)
  have hg_mono : StrictMono g := fun _ _ h ↦ hx.lt_iff_lt.1 (by rw [hg, hg]; exact hy h)
  ext i
  have hfg : f (g i) = i := hy.injective (by rw [hf, hg])
  have hle₁ : g i ≤ i := (strictMono_id_le_fin hf_mono (g i)).trans_eq hfg
  have hgi : g i = i := le_antisymm hle₁ (strictMono_id_le_fin hg_mono i)
  rw [← hg i, hgi]

private lemma card_strictChainCardFinsets_succ_eq_card_strictChains {P : Type*} [PartialOrder P]
    [LocallyFiniteOrder P] [DecidableEq P] [DecidableLT P] (a b : P) (m : ℕ) :
    #(strictChainCardFinsets a b (m + 1)) = #(IncidenceAlgebra.strictChains a b m) := by
  by_cases hab : a < b
  · symm
    refine Finset.card_bij (fun x _ ↦ insert a (insert b (Finset.univ.image x))) ?_ ?_ ?_
    · intro x hx
      rcases IncidenceAlgebra.mem_strictChains.1 hx with ⟨_, hmem, hmono⟩
      have ha_not : a ∉ Finset.univ.image x := fun h ↦ by
        rcases Finset.mem_image.1 h with ⟨i, _, hi⟩
        exact (Finset.mem_Ioo.1 (hmem i)).1.ne' hi
      have hb_not : b ∉ Finset.univ.image x := fun h ↦ by
        rcases Finset.mem_image.1 h with ⟨i, _, hi⟩
        exact (Finset.mem_Ioo.1 (hmem i)).2.ne hi
      have hsub : insert a (insert b (Finset.univ.image x)) ⊆ Finset.Icc a b := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz
        rcases hz with rfl | rfl | ⟨i, rfl⟩
        · exact Finset.mem_Icc.2 ⟨le_rfl, hab.le⟩
        · exact Finset.mem_Icc.2 ⟨hab.le, le_rfl⟩
        · exact Finset.Ioo_subset_Icc_self (hmem i)
      have hchain :
          IsChain (· < ·) ((insert a (insert b (Finset.univ.image x)) : Finset P) : Set P) := by
        intro u hu v hv hne
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and] at hu hv
        rcases hu with rfl | rfl | ⟨i, rfl⟩ <;> rcases hv with rfl | rfl | ⟨j, rfl⟩
        · exact (hne rfl).elim
        · exact Or.inl hab
        · exact Or.inl (Finset.mem_Ioo.1 (hmem j)).1
        · exact Or.inr hab
        · exact (hne rfl).elim
        · exact Or.inr (Finset.mem_Ioo.1 (hmem j)).2
        · exact Or.inr (Finset.mem_Ioo.1 (hmem i)).1
        · exact Or.inl (Finset.mem_Ioo.1 (hmem i)).2
        · rcases lt_trichotomy i j with hij | rfl | hji
          · exact Or.inl (hmono hij)
          · exact (hne rfl).elim
          · exact Or.inr (hmono hji)
      have hcard : #(insert a (insert b (Finset.univ.image x))) = m + 1 + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [hab.ne, ha_not]),
          Finset.card_insert_of_notMem hb_not,
          Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
      exact mem_strictChainCardFinsets_iff.2 ⟨PosetChain.mem_strictChainFinsetsIcc.2
        ⟨hsub, hchain, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, hcard⟩
    · intro x hx y hy heq
      rcases IncidenceAlgebra.mem_strictChains.1 hx with ⟨_, hmemx, hmonox⟩
      rcases IncidenceAlgebra.mem_strictChains.1 hy with ⟨_, hmemy, hmonoy⟩
      have hmem_of : ∀ {u v : Fin m → P}, (∀ i, u i ∈ Finset.Ioo a b) →
          insert a (insert b (Finset.univ.image u)) =
            insert a (insert b (Finset.univ.image v)) →
          Finset.univ.image u ⊆ Finset.univ.image v := fun {u v} hmu huv z hz ↦ by
        rcases Finset.mem_image.1 hz with ⟨i, _, rfl⟩
        have hi := Finset.mem_Ioo.1 (hmu i)
        have hm : u i ∈ insert a (insert b (Finset.univ.image v)) :=
          huv ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
        rcases Finset.mem_insert.1 hm with h1 | hm
        · exact (hi.1.ne' h1).elim
        · rcases Finset.mem_insert.1 hm with h2 | h3
          · exact (hi.2.ne h2).elim
          · exact h3
      exact strictMono_eq_of_image_eq hmonox hmonoy
        (Finset.Subset.antisymm (hmem_of hmemx heq) (hmem_of hmemy heq.symm))
    · intro C hC
      classical
      rcases mem_strictChainCardFinsets_iff.1 hC with ⟨hCmem, hCcard⟩
      rcases PosetChain.mem_strictChainFinsetsIcc.1 hCmem with ⟨hsub, hchain, haC, hbC⟩
      let C' : Finset P := (C.erase a).erase b
      have hC'_sub : C' ⊆ C := (Finset.erase_subset b _).trans (Finset.erase_subset a C)
      have hC'_card : #C' = m := by
        have h1 : #C' + 1 = #(C.erase a) :=
          Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hab.ne', hbC⟩)
        have h2 : #(C.erase a) + 1 = #C := Finset.card_erase_add_one haC
        omega
      let _ : LinearOrder ↥C' := (hchain.mono (Finset.coe_subset.2 hC'_sub)).linearOrder
      let e : Fin m ≃o ↥C' :=
        Fintype.orderIsoFinOfCardEq (α := ↥C') (by rw [Fintype.card_coe, hC'_card])
      let x : Fin m → P := fun i ↦ (e i).1
      refine ⟨x, IncidenceAlgebra.mem_strictChains.2 ⟨hab, fun i ↦ ?_,
        fun _ _ hij ↦ e.strictMono hij⟩, ?_⟩
      · have hi : x i ∈ C' := (e i).2
        have hIcc := Finset.mem_Icc.1 (hsub (hC'_sub hi))
        exact Finset.mem_Ioo.2
          ⟨lt_of_le_of_ne hIcc.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1.symm,
            lt_of_le_of_ne hIcc.2 (Finset.mem_erase.1 hi).1⟩
      · ext z
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨?_, fun hz ↦ ?_⟩
        · rintro (rfl | rfl | ⟨i, rfl⟩)
          · exact haC
          · exact hbC
          · exact hC'_sub (e i).2
        · by_cases hza : z = a
          · exact Or.inl hza
          · by_cases hzb : z = b
            · exact Or.inr (Or.inl hzb)
            · exact Or.inr (Or.inr
                ⟨e.symm ⟨z, Finset.mem_erase.2 ⟨hzb, Finset.mem_erase.2 ⟨hza, hz⟩⟩⟩, by simp [x]⟩)
  · rw [IncidenceAlgebra.strictChains_eq_empty_of_not_lt hab, Finset.card_empty]
    have hemp : strictChainCardFinsets a b (m + 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro C hC
      rcases mem_strictChainCardFinsets_iff.1 hC with ⟨hCmem, hCcard⟩
      rcases PosetChain.mem_strictChainFinsetsIcc.1 hCmem with ⟨hsub, _, haC, _⟩
      have haeqb : a = b := (Finset.mem_Icc.1 (hsub haC)).2.eq_or_lt.resolve_right hab
      subst haeqb
      rw [PosetChain.strictChainFinsetsIcc_self, Finset.mem_singleton] at hCmem
      subst hCmem
      simp at hCcard
    rw [hemp, Finset.card_empty]

private lemma card_strictChainCardFinsets_zero {P : Type*} [PartialOrder P]
    [LocallyFiniteOrder P] [DecidableEq P] [DecidableLT P] (a b : P) :
    #(strictChainCardFinsets a b 0) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    have hset : strictChainCardFinsets a a 0 = {{a}} := by
      ext C
      rw [mem_strictChainCardFinsets_iff, PosetChain.strictChainFinsetsIcc_self,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h, Finset.card_singleton]⟩⟩
    rw [hset, Finset.card_singleton, ite_eq_left_iff.2 (fun h ↦ (h rfl).elim)]
  · have hemp : strictChainCardFinsets a b 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro C hC
      rcases mem_strictChainCardFinsets_iff.1 hC with ⟨hCmem, hCcard⟩
      rcases PosetChain.mem_strictChainFinsetsIcc.1 hCmem with ⟨_, _, haC, hbC⟩
      have hle : 2 ≤ #C := by
        have h := Finset.card_le_card
          (Finset.insert_subset_iff.2 ⟨haC, Finset.singleton_subset_iff.2 hbC⟩)
        rwa [Finset.card_pair hab] at h
      omega
    rw [hemp, Finset.card_empty, ite_eq_right_iff.2 (fun h ↦ (hab h).elim)]

private lemma zeta_sub_one_pow_apply_eq_card {R P : Type*} [Ring R] [PartialOrder P]
    [LocallyFiniteOrder P] [DecidableEq P] [DecidableLE P] [DecidableLT P]
    (k : ℕ) (x y : P) :
    (((IncidenceAlgebra.zeta R : IncidenceAlgebra R P) - 1) ^ k) x y =
      ((strictChainCardFinsets x y k).card : R) := by
  cases k with
  | zero =>
    rw [pow_zero, IncidenceAlgebra.one_apply, card_strictChainCardFinsets_zero]
    split_ifs <;> simp
  | succ m =>
    rw [IncidenceAlgebra.zeta_sub_one, IncidenceAlgebra.strictZeta_pow_succ_apply,
      card_strictChainCardFinsets_succ_eq_card_strictChains]

private lemma mu_eq_even_sub_odd {R P : Type*} [Ring R] [PartialOrder P]
    [LocallyFiniteOrder P] [DecidableEq P] [DecidableLT P] (x y : P) :
    IncidenceAlgebra.mu R x y = (evenChainCount x y : R) - (oddChainCount x y : R) := by
  classical
  rw [IncidenceAlgebra.mu_eq_sum_strictChainFinsetsIcc]
  let S := PosetChain.strictChainFinsetsIcc x y
  let Se := @Finset.filter (Finset P) (fun C ↦ Even (#C - 1)) (Classical.decPred _) S
  let So := @Finset.filter (Finset P) (fun C ↦ Odd (#C - 1)) (Classical.decPred _) S
  have hpart : S = Se ∪ So := by
    ext C
    simp only [Se, So, S, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_union]
    constructor
    · intro hC
      rcases Nat.even_or_odd (#C - 1) with he | ho
      · exact Or.inl ⟨hC, he⟩
      · exact Or.inr ⟨hC, ho⟩
    · rintro (⟨hC, _⟩ | ⟨hC, _⟩) <;> exact hC
  have hdisj : Disjoint Se So := by
    rw [Finset.disjoint_left]
    intro C hCe hCo
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hCe hCo
    exact (Nat.not_odd_iff_even.2 hCe.2) hCo.2
  change ∑ C ∈ S, (-1 : R) ^ (#C - 1) = (evenChainCount x y : R) - (oddChainCount x y : R)
  rw [hpart, Finset.sum_union hdisj]
  have he : ∑ C ∈ Se, (-1 : R) ^ (#C - 1) = (evenChainCount x y : R) := by
    have h1 : ∀ C ∈ Se, (-1 : R) ^ (#C - 1) = 1 := fun C hC ↦ by
      rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hC
      exact hC.2.neg_one_pow
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
  have ho : ∑ C ∈ So, (-1 : R) ^ (#C - 1) = -(oddChainCount x y : R) := by
    have h1 : ∀ C ∈ So, (-1 : R) ^ (#C - 1) = -1 := fun C hC ↦ by
      rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hC
      exact hC.2.neg_one_pow
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    congr 1
  rw [he, ho, sub_eq_add_neg]

private lemma mu_eq_reducedEulerChar {R P : Type*} [Ring R] [PartialOrder P]
    [LocallyFiniteOrder P] [DecidableEq P] {x y : P} (hxy : x < y) :
    IncidenceAlgebra.mu R x y = reducedEulerCharOrderComplex R x y := by
  classical
  rw [IncidenceAlgebra.mu_eq_sum_strictChainFinsetsIcc, reducedEulerCharOrderComplex_apply]
  let S := PosetChain.strictChainFinsetsIcc x y
  have hpair_mem : ({x, y} : Finset P) ∈ S := by
    refine PosetChain.mem_strictChainFinsetsIcc.2 ⟨?_, ?_, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    · exact Finset.insert_subset_iff.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, hxy.le⟩,
        Finset.singleton_subset_iff.2 (Finset.mem_Icc.2 ⟨hxy.le, le_rfl⟩)⟩
    · simpa only [Finset.coe_pair] using IsChain.pair hxy
  rw [← Finset.add_sum_erase S (fun C ↦ (-1 : R) ^ (#C - 1)) hpair_mem]
  have hpair_val : (-1 : R) ^ (#({x, y} : Finset P) - 1) = -1 := by
    rw [Finset.card_pair hxy.ne]; norm_num
  rw [hpair_val]
  congr 1
  have hnot_empty_Ioo : ∀ {C : Finset P}, C ∈ S.erase {x, y} →
      (((C.erase x).erase y).subtype (· ∈ Set.Ioo x y)).Nonempty := by
    intro C hC
    rw [Finset.mem_erase, PosetChain.mem_strictChainFinsetsIcc] at hC
    rcases hC with ⟨hCne, hsub, _, haC, hbC⟩
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub2 : C ⊆ {x, y} := fun z hz ↦ by
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hzIcc := Finset.mem_Icc.1 (hsub hz)
      have hmem : (⟨z, lt_of_le_of_ne hzIcc.1 (Ne.symm hnot.1),
          lt_of_le_of_ne hzIcc.2 hnot.2⟩ : Set.Ioo x y) ∈
          ((C.erase x).erase y).subtype (· ∈ Set.Ioo x y) :=
        Finset.mem_subtype.2 (Finset.mem_erase.2 ⟨hnot.2, Finset.mem_erase.2 ⟨hnot.1, hz⟩⟩)
      exact Finset.notMem_empty _ (hemp ▸ hmem)
    exact hCne (Finset.Subset.antisymm hsub2
      (Finset.insert_subset_iff.2 ⟨haC, Finset.singleton_subset_iff.2 hbC⟩))
  refine Finset.sum_nbij'
    (fun C ↦ ((C.erase x).erase y).subtype (· ∈ Set.Ioo x y))
    (fun σ ↦ insert x (insert y (σ.map ⟨Subtype.val, Subtype.val_injective⟩)))
    ?_ ?_ ?_ ?_ ?_
  · intro C hC
    rw [mem_openIntervalFaces_iff, mem_openIntervalOrderComplex_iff]
    refine ⟨hnot_empty_Ioo hC, fun u hu v hv huv ↦ ?_⟩
    rw [Finset.mem_erase, PosetChain.mem_strictChainFinsetsIcc] at hC
    rw [Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase, Finset.mem_erase] at hu hv
    rcases hC.2.2.1 (Finset.mem_coe.2 hu.2.2) (Finset.mem_coe.2 hv.2.2)
      (Subtype.coe_ne_coe.2 huv) with hlt | hgt
    · exact Or.inl (Subtype.coe_lt_coe.1 hlt).le
    · exact Or.inr (Subtype.coe_lt_coe.1 hgt).le
  · intro σ hσ
    rw [mem_openIntervalFaces_iff, mem_openIntervalOrderComplex_iff] at hσ
    rcases hσ with ⟨hne, hchain⟩
    rw [Finset.mem_erase, PosetChain.mem_strictChainFinsetsIcc]
    refine ⟨fun hEq ↦ ?_, fun z hz ↦ ?_, fun a ha b hb hab ↦ ?_, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    · obtain ⟨z, hz⟩ := hne
      have hzmem : z.1 ∈ insert x (insert y (σ.map ⟨Subtype.val, Subtype.val_injective⟩)) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨z, hz, rfl⟩))
      rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hzmem
      rcases hzmem with hzx | hzy
      · exact z.2.1.ne' hzx
      · exact z.2.2.ne hzy
    · simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hz
      rcases hz with rfl | rfl | ⟨u, _, rfl⟩
      · exact Finset.mem_Icc.2 ⟨le_rfl, hxy.le⟩
      · exact Finset.mem_Icc.2 ⟨hxy.le, le_rfl⟩
      · exact Finset.mem_Icc.2 ⟨u.2.1.le, u.2.2.le⟩
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk] at ha hb
      rcases ha with rfl | rfl | ⟨u, hu, rfl⟩ <;> rcases hb with rfl | rfl | ⟨v, hv, rfl⟩
      · exact (hab rfl).elim
      · exact Or.inl hxy
      · exact Or.inl v.2.1
      · exact Or.inr hxy
      · exact (hab rfl).elim
      · exact Or.inr v.2.2
      · exact Or.inr u.2.1
      · exact Or.inl u.2.2
      · rcases hchain (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv)
          (fun h ↦ hab (congrArg Subtype.val h)) with hle | hge
        · exact Or.inl (lt_of_le_of_ne (Subtype.coe_le_coe.2 hle) hab)
        · exact Or.inr (lt_of_le_of_ne (Subtype.coe_le_coe.2 hge) hab.symm)
  · intro C hC
    rw [Finset.mem_erase, PosetChain.mem_strictChainFinsetsIcc] at hC
    rcases hC with ⟨_, hsub, _, haC, hbC⟩
    ext z
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_subtype, Finset.mem_erase,
      Function.Embedding.coeFn_mk, Subtype.exists]
    refine ⟨?_, fun hzC ↦ ?_⟩
    · rintro (rfl | rfl | ⟨w, _, ⟨_, _, hwC⟩, rfl⟩)
      · exact haC
      · exact hbC
      · exact hwC
    · by_cases hzx : z = x
      · exact Or.inl hzx
      · by_cases hzy : z = y
        · exact Or.inr (Or.inl hzy)
        · have hzIcc := Finset.mem_Icc.1 (hsub hzC)
          exact Or.inr (Or.inr ⟨z, ⟨lt_of_le_of_ne hzIcc.1 (Ne.symm hzx),
            lt_of_le_of_ne hzIcc.2 hzy⟩, ⟨hzy, hzx, hzC⟩, rfl⟩)
  · intro σ _
    ext ⟨z, hz⟩
    simp only [Finset.mem_subtype, Finset.mem_erase, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine ⟨?_, fun hzσ ↦ ⟨hz.2.ne, hz.1.ne', Or.inr (Or.inr ⟨⟨z, hz⟩, hzσ, rfl⟩)⟩⟩
    rintro ⟨hzy, hzx, rfl | rfl | ⟨u, hu, huEq⟩⟩
    · exact (hzx rfl).elim
    · exact (hzy rfl).elim
    · exact (Subtype.ext huEq : u = ⟨z, hz⟩) ▸ hu
  · intro C hC
    have hσne := hnot_empty_Ioo hC
    rw [Finset.mem_erase, PosetChain.mem_strictChainFinsetsIcc] at hC
    rcases hC with ⟨_, hsub, _, haC, hbC⟩
    let σ : Finset (Set.Ioo x y) := ((C.erase x).erase y).subtype (· ∈ Set.Ioo x y)
    have hsub_map : σ.map ⟨Subtype.val, Subtype.val_injective⟩ = (C.erase x).erase y := by
      ext z
      simp only [σ, Finset.mem_map, Finset.mem_subtype, Finset.mem_erase,
        Function.Embedding.coeFn_mk, Subtype.exists]
      refine ⟨fun ⟨_, _, hw, heq⟩ ↦ heq ▸ hw, fun ⟨hzy, hzx, hzC⟩ ↦ ?_⟩
      have hzIcc := Finset.mem_Icc.1 (hsub hzC)
      exact ⟨z, ⟨lt_of_le_of_ne hzIcc.1 (Ne.symm hzx), lt_of_le_of_ne hzIcc.2 hzy⟩,
        ⟨hzy, hzx, hzC⟩, rfl⟩
    have h1 : #((C.erase x).erase y) + 1 = #(C.erase x) :=
      Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hxy.ne', hbC⟩)
    have h2 : #(C.erase x) + 1 = #C := Finset.card_erase_add_one haC
    have hcard_eq : #σ + 2 = #C := by
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hsub_map]; omega
    have hσpos : 0 < #σ := Finset.card_pos.2 hσne
    have hexp : #C - 1 = (#σ - 1) + 2 := by omega
    rw [hexp, pow_add, pow_two, neg_one_mul, neg_neg, mul_one]

end PhilipHallHelpers

/-- **Incidence algebra, Möbius inversion, Neumann expansion, and Philip Hall's theorem**:
over any locally finite partial order `P` and associative unital ring `R`, combines:
1. two-sided inversion `ζ * μ = 1` and `μ * ζ = 1`;
2. lower-ray Möbius inversion equivalence;
3. strict-chain convolution power formula `((ζ - 1)^k)(x, y) = |strictChainCardFinsets x y k|`;
4. finite Neumann expansion `μ(x, y) = ∑ k < |Icc x y|, (-1)^k ((ζ - 1)^k)(x, y)` for `x ≤ y`;
5. Philip Hall's alternating chain-count and reduced Euler-characteristic formulas for `x < y`. -/
theorem incidenceAlgebra_mobiusInversion_philipHallEuler {P R : Type*} [PartialOrder P]
    [LocallyFiniteOrder P] [DecidableEq P] [DecidableLE P] [DecidableLT P] [Ring R] :
    ((IncidenceAlgebra.zeta R : IncidenceAlgebra R P) * IncidenceAlgebra.mu R = 1 ∧
        (IncidenceAlgebra.mu R : IncidenceAlgebra R P) * IncidenceAlgebra.zeta R = 1) ∧
      (∀ [LocallyFiniteOrderBot P] (f g : P → R),
        (∀ x, g x = ∑ y ∈ Finset.Iic x, f y) ↔
          (∀ x, f x = ∑ y ∈ Finset.Iic x, IncidenceAlgebra.mu R y x • g y)) ∧
      (∀ (k : ℕ) (x y : P),
        (((IncidenceAlgebra.zeta R : IncidenceAlgebra R P) - 1) ^ k) x y =
          ((strictChainCardFinsets x y k).card : R)) ∧
      (∀ {x y : P}, x ≤ y →
        IncidenceAlgebra.mu R x y =
          ∑ k ∈ Finset.range #(Finset.Icc x y),
            (-1 : R) ^ k * (((IncidenceAlgebra.zeta R : IncidenceAlgebra R P) - 1) ^ k) x y) ∧
      (∀ {x y : P}, x < y →
        IncidenceAlgebra.mu R x y = (evenChainCount x y : R) - (oddChainCount x y : R) ∧
          IncidenceAlgebra.mu R x y = reducedEulerCharOrderComplex R x y) := by
  refine ⟨⟨IncidenceAlgebra.zeta_mul_mu, IncidenceAlgebra.mu_mul_zeta R P⟩, ?_, ?_, ?_, ?_⟩
  · intro _ f g
    have hsmul : ∀ y x : P,
        IncidenceAlgebra.mu R y x • g y = IncidenceAlgebra.mu ℤ y x • g y := fun y x ↦ by
      rw [smul_eq_mul, ← IncidenceAlgebra.intCast_mu, ← zsmul_eq_mul]
    simp_rw [hsmul]
    exact IncidenceAlgebra.moebius_inversion_bot_iff
  · intro k x y
    exact zeta_sub_one_pow_apply_eq_card k x y
  · intro x y hxy
    have hcard : #(Finset.Ioc x y) < #(Finset.Icc x y) := by
      rw [Finset.card_Ioc_eq_card_Icc_sub_one]
      have hpos : 0 < #(Finset.Icc x y) := Finset.card_pos.2 ⟨x, Finset.left_mem_Icc.2 hxy⟩
      omega
    rw [IncidenceAlgebra.mu_apply_eq_sum_strictZeta_pow hcard]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [IncidenceAlgebra.zeta_sub_one, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  · intro x y hxy
    exact ⟨mu_eq_even_sub_odd x y, mu_eq_reducedEulerChar hxy⟩

/-! ### 3. Weisner's Theorem and Lattice Vanishing -/

section Weisner

private lemma weisner_join_mu_eq_zero {L R : Type*} [Lattice L] [LocallyFiniteOrder L]
    [DecidableEq L] [Ring R] (u v a : L) (hau : ¬ a ≤ u) :
    ∑ z ∈ (Finset.Icc u v).filter (fun z ↦ z ⊔ a = v), IncidenceAlgebra.mu R u z = 0 := by
  classical
  by_cases huv : u ≤ v ∧ a ≤ v
  · obtain ⟨_, _⟩ := huv
    have hdetect : ∀ z ∈ Finset.Icc u v,
        (if z ⊔ a = v then IncidenceAlgebra.mu R u z else 0) =
          ∑ y ∈ (Finset.Icc a v).filter (fun y ↦ z ≤ y),
            IncidenceAlgebra.mu R u z * IncidenceAlgebra.mu R y v := fun z _ ↦ by
      have hset : (Finset.Icc a v).filter (fun y ↦ z ≤ y) = Finset.Icc (z ⊔ a) v := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_Icc, sup_le_iff]
        tauto
      rw [hset, ← Finset.mul_sum, IncidenceAlgebra.sum_Icc_mu_left]
      split_ifs <;> simp
    rw [Finset.sum_filter, Finset.sum_congr rfl hdetect]
    rw [Finset.sum_comm' (t' := Finset.Icc a v)
      (s' := fun y ↦ (Finset.Icc u v).filter (fun z ↦ z ≤ y)) (fun z y ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        tauto)]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    obtain ⟨hay, hyv⟩ := Finset.mem_Icc.1 hy
    have hset : (Finset.Icc u v).filter (fun z ↦ z ≤ y) = Finset.Icc u y := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨huz, _⟩, hzy⟩ ↦ ⟨huz, hzy⟩, fun ⟨huz, hzy⟩ ↦ ⟨⟨huz, hzy.trans hyv⟩, hzy⟩⟩
    have huy : u ≠ y := fun h ↦ hau (h ▸ hay)
    rw [hset, ← Finset.sum_mul, IncidenceAlgebra.sum_Icc_mu_right, ite_eq_right huy, zero_mul]
  · refine Finset.sum_eq_zero fun z hz ↦ ?_
    obtain ⟨hzIcc, hzsup⟩ := Finset.mem_filter.1 hz
    obtain ⟨huz, hzv⟩ := Finset.mem_Icc.1 hzIcc
    exact (huv ⟨huz.trans hzv, le_sup_right.trans hzsup.le⟩).elim

private lemma weisner_meet_mu_eq_zero {L R : Type*} [Lattice L] [LocallyFiniteOrder L]
    [DecidableEq L] [Ring R] (u v a : L) (hva : ¬ v ≤ a) :
    ∑ z ∈ (Finset.Icc u v).filter (fun z ↦ z ⊓ a = u), IncidenceAlgebra.mu R z v = 0 := by
  have hdual := weisner_join_mu_eq_zero (R := R) (OrderDual.toDual v) (OrderDual.toDual u)
    (OrderDual.toDual a) hva
  have hmap : ((Finset.Icc (OrderDual.toDual v) (OrderDual.toDual u)).filter
      (fun z ↦ z ⊔ OrderDual.toDual a = OrderDual.toDual u)) =
      ((Finset.Icc u v).filter (fun z ↦ z ⊓ a = u)).map OrderDual.toDual.toEmbedding := by
    ext z
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map_equiv, OrderDual.toDual_symm_eq,
      Finset.mem_filter, Finset.mem_Icc, OrderDual.toDual_le, OrderDual.le_toDual,
      ← OrderDual.ofDual.injective.eq_iff (a := z ⊔ OrderDual.toDual a),
      _root_.ofDual_sup, OrderDual.ofDual_toDual, OrderDual.ofDual_toDual,
      and_comm (a := OrderDual.ofDual z ≤ v)]
  rw [hmap, Finset.sum_map] at hdual
  simpa [IncidenceAlgebra.mu_toDual] using hdual

/-- **Weisner's theorem and complementation vanishing**: on any locally finite lattice `L` and
associative unital ring `R`, combines join-Weisner cancellation, restricted join-Weisner
cancellation, meet-Weisner cancellation, relative-complement vanishing, and vanishing of
`μ(⊥, ⊤)` (`eulerChar R L`) on non-complemented bounded lattices. -/
theorem weisnerTheorem_latticeMobius_complementSumZero {L R : Type*} [Lattice L]
    [LocallyFiniteOrder L] [DecidableEq L] [Ring R] :
    (∀ u v a : L, ¬ a ≤ u →
      ∑ z ∈ (Finset.Icc u v).filter (fun z ↦ z ⊔ a = v), IncidenceAlgebra.mu R u z = 0) ∧
    (∀ u y a v : L, u < y ⊓ a →
      ∑ z ∈ (Finset.Icc u y).filter (fun z ↦ z ⊔ a = v), IncidenceAlgebra.mu R u z = 0) ∧
    (∀ u v a : L, ¬ v ≤ a →
      ∑ z ∈ (Finset.Icc u v).filter (fun z ↦ z ⊓ a = u), IncidenceAlgebra.mu R z v = 0) ∧
    (∀ u v t : L, t ∈ Finset.Icc u v → Finset.relComplFinset u v t = ∅ →
      IncidenceAlgebra.mu R u v = 0) ∧
    (∀ [BoundedOrder L], ¬ ComplementedLattice L →
      IncidenceAlgebra.mu R (⊥ : L) ⊤ = 0 ∧ IncidenceAlgebra.eulerChar R L = 0) := by
  refine ⟨weisner_join_mu_eq_zero, ?_, weisner_meet_mu_eq_zero, ?_, ?_⟩
  · intro u y a v h
    exact IncidenceAlgebra.sum_Icc_filter_sup_eq_mu_of_lt_inf h
  · intro u v t ht hemp
    exact IncidenceAlgebra.mu_eq_zero_of_relComplFinset_eq_empty ht hemp
  · intro _ hnc
    have hchi : IncidenceAlgebra.eulerChar R L = 0 :=
      IncidenceAlgebra.eulerChar_eq_zero_of_not_complementedLattice hnc
    exact ⟨hchi, hchi⟩

end Weisner

/-! ### 4. Crosscut Antichains and Rota's Crosscut Theorem -/

section Crosscut

/-- A finite subset `A` of a bounded locally finite partial order `L` is a **crosscut antichain**
if `⊥ < ⊤`, `A` is an antichain avoiding `⊥` and `⊤`, and `A` intersects every maximal chain
from `⊥` to `⊤`. -/
def IsCrosscutAntichain {L : Type*} [PartialOrder L] [BoundedOrder L] [LocallyFiniteOrder L]
    [DecidableEq L] [DecidableLT L] (A : Finset L) : Prop :=
  (⊥ : L) < ⊤ ∧ IsAntichain (· ≤ ·) (A : Set L) ∧ (⊥ : L) ∉ A ∧ (⊤ : L) ∉ A ∧
    ∀ M ∈ PosetChain.maximalChainFinsetsIcc (⊥ : L) ⊤, (A ∩ M).Nonempty

/-- Definitional expansion of `PaperLib.Order.IsCrosscutAntichain`. -/
theorem isCrosscutAntichain_def {L : Type*} [PartialOrder L] [BoundedOrder L]
    [LocallyFiniteOrder L] [DecidableEq L] [DecidableLT L] (A : Finset L) :
    IsCrosscutAntichain A =
      ((⊥ : L) < ⊤ ∧ IsAntichain (· ≤ ·) (A : Set L) ∧ (⊥ : L) ∉ A ∧ (⊤ : L) ∉ A ∧
        ∀ M ∈ PosetChain.maximalChainFinsetsIcc (⊥ : L) ⊤, (A ∩ M).Nonempty) := by rfl

/-- Biconditional characterization of `PaperLib.Order.IsCrosscutAntichain`. -/
@[grind =]
theorem isCrosscutAntichain_iff {L : Type*} [PartialOrder L] [BoundedOrder L]
    [LocallyFiniteOrder L] [DecidableEq L] [DecidableLT L] {A : Finset L} :
    IsCrosscutAntichain A ↔
      (⊥ : L) < ⊤ ∧ IsAntichain (· ≤ ·) (A : Set L) ∧ (⊥ : L) ∉ A ∧ (⊤ : L) ∉ A ∧
        ∀ M ∈ PosetChain.maximalChainFinsetsIcc (⊥ : L) ⊤, (A ∩ M).Nonempty := by
  exact Iff.rfl

private lemma sum_powerset_neg_one_pow_ring {α R : Type*} [Ring R] (S : Finset α) :
    ∑ B ∈ S.powerset, (-1 : R) ^ #B = if S.Nonempty then 0 else 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
        intro J₁ hJ₁ J₂ hJ₂ heq
        have h1 : a ∉ J₁ := fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hJ₁) h)
        have h2 : a ∉ J₂ := fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_coe.mp hJ₂) h)
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
          congrArg (fun T ↦ T.erase a) heq
      have hterm : ∑ J ∈ s.powerset.image (insert a), (-1 : R) ^ #J =
          -(∑ J ∈ s.powerset, (-1 : R) ^ #J) := by
        rw [Finset.sum_image hinj, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun J hJ ↦ ?_
        have haJ : a ∉ J := fun h ↦ ha (Finset.mem_powerset.mp hJ h)
        rw [Finset.card_insert_of_notMem haJ, pow_succ, mul_neg_one]
      rw [hterm, add_neg_cancel]
      simp [Finset.insert_nonempty]
    · rw [Finset.disjoint_left]
      intro J hJ hJim
      obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hJim
      exact ha (Finset.mem_powerset.mp hJ (Finset.mem_insert_self a K))

private lemma sum_nonempty_powerset_neg_one_pow_ring {α R : Type*} [Ring R] (S : Finset α) :
    ∑ B ∈ S.powerset.filter Finset.Nonempty, (-1 : R) ^ #B = if S.Nonempty then -1 else 0 := by
  classical
  have hsplit : S.powerset = insert ∅ (S.powerset.filter Finset.Nonempty) := by
    ext B
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_powerset,
      Finset.nonempty_iff_ne_empty]
    constructor
    · intro hB
      by_cases h : B = ∅
      · exact Or.inl h
      · exact Or.inr ⟨hB, h⟩
    · rintro (rfl | ⟨hB, _⟩)
      · exact Finset.empty_subset S
      · exact hB
  have hnot : (∅ : Finset α) ∉ S.powerset.filter Finset.Nonempty := by simp
  have htot := sum_powerset_neg_one_pow_ring (R := R) S
  rw [hsplit, Finset.sum_insert hnot, Finset.card_empty, pow_zero] at htot
  split_ifs at htot ⊢
  · exact eq_neg_of_add_eq_zero_right htot
  · exact add_left_cancel (htot.trans (add_zero 1).symm)

private lemma exists_mem_maximalChainFinsetsIcc_superset_pair {L : Type*} [PartialOrder L]
    [BoundedOrder L] [LocallyFiniteOrder L] [DecidableEq L] [DecidableLT L] {x y : L}
    (hxy : x ≤ y) :
    ∃ M ∈ PosetChain.maximalChainFinsetsIcc (⊥ : L) ⊤, x ∈ M ∧ y ∈ M := by
  let C₀ : Finset L := {⊥, x, y, ⊤}
  have hC₀_sub : C₀ ⊆ Finset.Icc (⊥ : L) ⊤ := by
    intro z _
    exact Finset.mem_Icc.2 ⟨bot_le, le_top⟩
  have hC₀_chain : IsChain (· < ·) (C₀ : Set L) := by
    intro a ha b hb hab
    have hle : a ≤ b ∨ b ≤ a := by
      simp only [C₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      · exact Or.inl le_rfl
      · exact Or.inl bot_le
      · exact Or.inl bot_le
      · exact Or.inl bot_le
      · exact Or.inr bot_le
      · exact Or.inl le_rfl
      · exact Or.inl hxy
      · exact Or.inl le_top
      · exact Or.inr bot_le
      · exact Or.inr hxy
      · exact Or.inl le_rfl
      · exact Or.inl le_top
      · exact Or.inr bot_le
      · exact Or.inr le_top
      · exact Or.inr le_top
      · exact Or.inl le_rfl
    exact hle.elim (fun h ↦ Or.inl (lt_of_le_of_ne h hab))
      (fun h ↦ Or.inr (lt_of_le_of_ne h hab.symm))
  have hC₀_mem : C₀ ∈ PosetChain.strictChainFinsetsIcc (⊥ : L) ⊤ :=
    PosetChain.mem_strictChainFinsetsIcc.2 ⟨hC₀_sub, hC₀_chain,
      Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
  let S := (PosetChain.strictChainFinsetsIcc (⊥ : L) ⊤).filter (fun M ↦ C₀ ⊆ M)
  have hC₀S : C₀ ∈ S := Finset.mem_filter.2 ⟨hC₀_mem, Finset.Subset.rfl⟩
  obtain ⟨M, hMS, hMmax⟩ := Finset.exists_max_image S Finset.card ⟨C₀, hC₀S⟩
  rcases Finset.mem_filter.1 hMS with ⟨hMmem, hC₀M⟩
  refine ⟨M, PosetChain.mem_maximalChainFinsetsIcc.2 ⟨hMmem, fun z hz hznot hzch ↦ ?_⟩,
    hC₀M (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
    hC₀M (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))⟩
  rcases PosetChain.mem_strictChainFinsetsIcc.1 hMmem with ⟨hMsub, _, hbotM, htopM⟩
  have hle := hMmax (insert z M) (Finset.mem_filter.2
    ⟨PosetChain.mem_strictChainFinsetsIcc.2
      ⟨Finset.insert_subset_iff.2 ⟨hz, hMsub⟩, hzch,
        Finset.mem_insert_of_mem hbotM, Finset.mem_insert_of_mem htopM⟩,
      hC₀M.trans (Finset.subset_insert z M)⟩)
  rw [Finset.card_insert_of_notMem hznot] at hle
  omega

private lemma sum_filter_left_mu_mul {L R : Type*} [PartialOrder L] [BoundedOrder L]
    [LocallyFiniteOrder L] [DecidableEq L] [DecidableLE L] [Ring R]
    (S : Finset L) (htop : (⊤ : L) ∈ S) :
    ∑ p ∈ (Finset.Icc (⊥ : L) ⊤ ×ˢ Finset.Icc (⊥ : L) ⊤).filter
        (fun p ↦ p.1 ≤ p.2 ∧ p.1 ∈ S),
      IncidenceAlgebra.mu R ⊥ p.1 * IncidenceAlgebra.mu R p.2 ⊤ =
      IncidenceAlgebra.mu R (⊥ : L) ⊤ := by
  have hbij :
      ∑ p ∈ (Finset.Icc (⊥ : L) ⊤ ×ˢ Finset.Icc (⊥ : L) ⊤).filter
          (fun p ↦ p.1 ≤ p.2 ∧ p.1 ∈ S),
        IncidenceAlgebra.mu R ⊥ p.1 * IncidenceAlgebra.mu R p.2 ⊤ =
        ∑ x ∈ S.filter (· ∈ Finset.Icc (⊥ : L) ⊤),
          ∑ y ∈ Finset.Icc x ⊤, IncidenceAlgebra.mu R ⊥ x * IncidenceAlgebra.mu R y ⊤ := by
    symm; rw [Finset.sum_sigma']; symm
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.2.2, hp.1.1⟩, hp.2.1, hp.1.2.2⟩
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h; cases h; rfl
    · rintro ⟨x, y⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hq
      exact ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_Icc.2 hq.1.2, Finset.mem_Icc.2 ⟨bot_le, le_top⟩⟩, hq.2.1, hq.1.1⟩, rfl⟩
  rw [hbij]
  have hinner : ∀ x : L,
      (∑ y ∈ Finset.Icc x ⊤, IncidenceAlgebra.mu R ⊥ x * IncidenceAlgebra.mu R y ⊤) =
        if x = ⊤ then IncidenceAlgebra.mu R ⊥ ⊤ else 0 := fun x ↦ by
    rw [← Finset.mul_sum, IncidenceAlgebra.sum_Icc_mu_left]
    by_cases hx : x = ⊤
    · subst hx; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
    · simp [hx]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_Icc, bot_le, le_top,
    and_self, and_true, ite_eq_left_iff]
  intro h; exact (h htop).elim

private lemma rota_crosscut_eq {L R : Type*} [Lattice L] [BoundedOrder L]
    [LocallyFiniteOrder L] [DecidableEq L] [DecidableLT L] [Ring R]
    {A : Finset L} (hA : IsCrosscutAntichain A) :
    IncidenceAlgebra.mu R (⊥ : L) ⊤ =
      ∑ B ∈ A.powerset.filter (fun B ↦ B.Nonempty ∧ B.inf id = ⊥ ∧ B.sup id = ⊤),
        (-1 : R) ^ #B := by
  classical
  let _ : DecidableLE L := Classical.decRel _
  rcases isCrosscutAntichain_iff.1 hA with ⟨_, hanti, hbot_not, htop_not, hcross⟩
  obtain ⟨M₀, hM₀⟩ := PosetChain.maximalChainFinsetsIcc_nonempty_of_le (bot_le : (⊥ : L) ≤ ⊤)
  obtain ⟨a₀, ha₀⟩ := hcross M₀ hM₀
  have ha₀A : a₀ ∈ A := (Finset.mem_inter.1 ha₀).1
  let allL : Finset L := Finset.Icc (⊥ : L) ⊤
  have hmem_allL : ∀ x : L, x ∈ allL := fun x ↦ Finset.mem_Icc.2 ⟨bot_le, le_top⟩
  let S : R := ∑ B ∈ A.powerset.filter Finset.Nonempty, (-1 : R) ^ #B *
    ∑ x ∈ Finset.Icc (⊥ : L) (B.inf id),
      ∑ y ∈ Finset.Icc (B.sup id) (⊤ : L),
        IncidenceAlgebra.mu R ⊥ x * IncidenceAlgebra.mu R y ⊤
  have hLHS : S =
      ∑ B ∈ A.powerset.filter (fun B ↦ B.Nonempty ∧ B.inf id = ⊥ ∧ B.sup id = ⊤),
        (-1 : R) ^ #B := by
    have hinner : ∀ B : Finset L,
        (∑ x ∈ Finset.Icc (⊥ : L) (B.inf id),
          ∑ y ∈ Finset.Icc (B.sup id) (⊤ : L),
            IncidenceAlgebra.mu R ⊥ x * IncidenceAlgebra.mu R y ⊤) =
          if B.inf id = ⊥ ∧ B.sup id = ⊤ then 1 else 0 := fun B ↦ by
      have hfactor :
          (∑ x ∈ Finset.Icc (⊥ : L) (B.inf id),
            ∑ y ∈ Finset.Icc (B.sup id) (⊤ : L),
              IncidenceAlgebra.mu R ⊥ x * IncidenceAlgebra.mu R y ⊤) =
            (∑ x ∈ Finset.Icc (⊥ : L) (B.inf id), IncidenceAlgebra.mu R ⊥ x) *
              (∑ y ∈ Finset.Icc (B.sup id) (⊤ : L), IncidenceAlgebra.mu R y ⊤) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hfactor, IncidenceAlgebra.sum_Icc_mu_right, IncidenceAlgebra.sum_Icc_mu_left]
      by_cases h1 : B.inf id = ⊥ <;> by_cases h2 : B.sup id = ⊤ <;> simp [eq_comm, h1, h2]
    calc S = ∑ B ∈ A.powerset.filter Finset.Nonempty,
          (-1 : R) ^ #B * (if B.inf id = ⊥ ∧ B.sup id = ⊤ then 1 else 0) := by
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          congr 1; convert hinner B
      _ = ∑ B ∈ A.powerset.filter (fun B ↦ B.Nonempty ∧ B.inf id = ⊥ ∧ B.sup id = ⊤),
          (-1 : R) ^ #B := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          by_cases h1 : B.Nonempty <;> by_cases h2 : B.inf id = ⊥ ∧ B.sup id = ⊤ <;> simp [h1, h2]
  let P_le : Finset (L × L) := (allL ×ˢ allL).filter (fun p ↦ p.1 ≤ p.2)
  have hRHS1 : S =
      -∑ p ∈ P_le.filter (fun p ↦ (A ∩ Finset.Icc p.1 p.2).Nonempty),
        IncidenceAlgebra.mu R ⊥ p.1 * IncidenceAlgebra.mu R p.2 ⊤ := by
    have hstep1 : S =
        ∑ B ∈ A.powerset.filter Finset.Nonempty,
          ∑ p ∈ P_le.filter (fun p ↦ p.1 ≤ B.inf id ∧ B.sup id ≤ p.2),
            (-1 : R) ^ #B * (IncidenceAlgebra.mu R ⊥ p.1 * IncidenceAlgebra.mu R p.2 ⊤) := by
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      obtain ⟨_, a, haB⟩ := Finset.mem_filter.1 hB
      rw [← Finset.sum_product']
      have heq : Finset.Icc (⊥ : L) (B.inf id) ×ˢ Finset.Icc (B.sup id) (⊤ : L) =
          P_le.filter (fun p ↦ p.1 ≤ B.inf id ∧ B.sup id ≤ p.2) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_filter, P_le, hmem_allL,
          and_self, true_and, bot_le, le_top, and_true]
        exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx.trans ((Finset.inf_le (f := id) haB).trans
          ((Finset.le_sup (f := id) haB).trans hy)), hx, hy⟩, fun ⟨_, hx, hy⟩ ↦ ⟨hx, hy⟩⟩
      rw [heq, Finset.mul_sum]
    have hcomm : S =
        ∑ p ∈ P_le,
          ∑ B ∈ (A ∩ Finset.Icc p.1 p.2).powerset.filter Finset.Nonempty,
            (-1 : R) ^ #B * (IncidenceAlgebra.mu R ⊥ p.1 * IncidenceAlgebra.mu R p.2 ⊤) := by
      rw [hstep1]
      refine Finset.sum_comm' (t' := P_le)
        (s' := fun p ↦ (A ∩ Finset.Icc p.1 p.2).powerset.filter Finset.Nonempty) (fun B p ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
        Finset.mem_inter, Finset.mem_Icc, Finset.le_inf_iff, Finset.sup_le_iff, id_eq]
      constructor
      · rintro ⟨⟨hBA, hBne⟩, hp, hx, hy⟩
        exact ⟨⟨fun a ha ↦ ⟨hBA ha, hx a ha, hy a ha⟩, hBne⟩, hp⟩
      · rintro ⟨⟨hBsub, hBne⟩, hp⟩
        exact ⟨⟨fun a ha ↦ (hBsub ha).1, hBne⟩, hp,
          fun a ha ↦ (hBsub ha).2.1, fun a ha ↦ (hBsub ha).2.2⟩
    have hcoeff : ∀ p ∈ P_le,
        (∑ B ∈ (A ∩ Finset.Icc p.1 p.2).powerset.filter Finset.Nonempty,
          (-1 : R) ^ #B * (IncidenceAlgebra.mu R ⊥ p.1 * IncidenceAlgebra.mu R p.2 ⊤)) =
          -(if (A ∩ Finset.Icc p.1 p.2).Nonempty then
              IncidenceAlgebra.mu R ⊥ p.1 * IncidenceAlgebra.mu R p.2 ⊤ else 0) := fun p _ ↦ by
      rw [← Finset.sum_mul, sum_nonempty_powerset_neg_one_pow_ring]; split_ifs <;> simp
    rw [hcomm, Finset.sum_congr rfl hcoeff, Finset.sum_neg_distrib,
      Finset.sum_filter (p := fun p : L × L ↦ (A ∩ Finset.Icc p.1 p.2).Nonempty)]
  let hit := P_le.filter (fun p ↦ (A ∩ Finset.Icc p.1 p.2).Nonempty)
  let miss := P_le.filter (fun p ↦ ¬ (A ∩ Finset.Icc p.1 p.2).Nonempty)
  have htotal : ∑ p ∈ P_le, IncidenceAlgebra.mu R ⊥ p.1 * IncidenceAlgebra.mu R p.2 ⊤ =
      IncidenceAlgebra.mu R (⊥ : L) ⊤ := by
    have hP : P_le = (allL ×ˢ allL).filter (fun p ↦ p.1 ≤ p.2 ∧ p.1 ∈ allL) := by
      ext p; simp [P_le, hmem_allL]
    rw [hP]; exact sum_filter_left_mu_mul allL (hmem_allL ⊤)
  let missL := P_le.filter (fun p ↦ ∃ a ∈ A, a < p.1)
  let missR := P_le.filter (fun p ↦ ∃ a ∈ A, p.2 < a)
  have hmiss_eq : miss = missL ∪ missR := by
    ext ⟨x, y⟩
    simp only [miss, missL, missR, Finset.mem_filter, Finset.mem_union, P_le, Finset.mem_product,
      hmem_allL, and_self, true_and]
    constructor
    · rintro ⟨hxy, hnot⟩
      obtain ⟨M, hM, hxM, hyM⟩ := exists_mem_maximalChainFinsetsIcc_superset_pair hxy
      obtain ⟨a, ha⟩ := hcross M hM
      obtain ⟨haA, haM⟩ := Finset.mem_inter.1 ha
      have hchain := (PosetChain.mem_strictChainFinsetsIcc.1
        (PosetChain.mem_maximalChainFinsetsIcc.1 hM).1).2.1
      by_cases hax : a < x
      · exact Or.inl ⟨hxy, a, haA, hax⟩
      · have hxa : x < a := by
          by_cases h : a = x
          · exact (hnot ⟨a, Finset.mem_inter.2 ⟨haA, Finset.mem_Icc.2 ⟨h.ge, h.le.trans hxy⟩⟩⟩).elim
          · rcases hchain (Finset.mem_coe.2 haM) (Finset.mem_coe.2 hxM) h with hlt | hgt
            · exact (hax hlt).elim
            · exact hgt
        have hya : y < a := by
          by_cases h : a = y
          · exact (hnot ⟨a, Finset.mem_inter.2 ⟨haA, Finset.mem_Icc.2 ⟨hxa.le, h.le⟩⟩⟩).elim
          · rcases hchain (Finset.mem_coe.2 haM) (Finset.mem_coe.2 hyM) h with hlt | hgt
            · exact (hnot ⟨a, Finset.mem_inter.2
                ⟨haA, Finset.mem_Icc.2 ⟨hxa.le, hlt.le⟩⟩⟩).elim
            · exact hgt
        exact Or.inr ⟨hxy, a, haA, hya⟩
    · rintro (⟨hxy, a, haA, hax⟩ | ⟨hxy, a, haA, hya⟩)
      · refine ⟨hxy, fun ⟨b, hb⟩ ↦ ?_⟩
        obtain ⟨hbA, hbIcc⟩ := Finset.mem_inter.1 hb
        exact hanti.not_lt (Finset.mem_coe.2 haA) (Finset.mem_coe.2 hbA)
          (hax.trans_le (Finset.mem_Icc.1 hbIcc).1)
      · refine ⟨hxy, fun ⟨b, hb⟩ ↦ ?_⟩
        obtain ⟨hbA, hbIcc⟩ := Finset.mem_inter.1 hb
        exact hanti.not_lt (Finset.mem_coe.2 hbA) (Finset.mem_coe.2 haA)
          (lt_of_le_of_lt (Finset.mem_Icc.1 hbIcc).2 hya)
  have hmiss_disj : Disjoint missL missR := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ hL hR
    obtain ⟨hpL, a, haA, hax⟩ := Finset.mem_filter.1 hL
    obtain ⟨_, b, hbA, hyb⟩ := Finset.mem_filter.1 hR
    exact hanti.not_lt (Finset.mem_coe.2 haA) (Finset.mem_coe.2 hbA)
      ((hax.trans_le (Finset.mem_filter.1 hpL).2).trans hyb)
  have hsumL : ∑ p ∈ missL, IncidenceAlgebra.mu R ⊥ p.1 * IncidenceAlgebra.mu R p.2 ⊤ =
      IncidenceAlgebra.mu R (⊥ : L) ⊤ := by
    let SL := allL.filter (fun x ↦ ∃ a ∈ A, a < x)
    have hP : missL = (allL ×ˢ allL).filter (fun p ↦ p.1 ≤ p.2 ∧ p.1 ∈ SL) := by
      ext ⟨x, y⟩; simp [missL, P_le, SL, hmem_allL]
    rw [hP]
    exact sum_filter_left_mu_mul SL (Finset.mem_filter.2 ⟨hmem_allL _, a₀, ha₀A,
      lt_of_le_of_ne le_top (fun h ↦ htop_not (h ▸ ha₀A))⟩)
  have hsumR : ∑ p ∈ missR, IncidenceAlgebra.mu R ⊥ p.1 * IncidenceAlgebra.mu R p.2 ⊤ =
      IncidenceAlgebra.mu R (⊥ : L) ⊤ := by
    have hbij : ∑ p ∈ missR, IncidenceAlgebra.mu R ⊥ p.1 * IncidenceAlgebra.mu R p.2 ⊤ =
        ∑ y ∈ allL.filter (fun y ↦ ∃ a ∈ A, y < a),
          ∑ x ∈ Finset.Icc ⊥ y, IncidenceAlgebra.mu R ⊥ x * IncidenceAlgebra.mu R y ⊤ := by
      symm; rw [Finset.sum_sigma']; symm
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · rintro ⟨x, y⟩ hp
        obtain ⟨hpL, hex⟩ := Finset.mem_filter.1 hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hmem_allL y, hex⟩, bot_le, (Finset.mem_filter.1 hpL).2⟩
      · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h; cases h; rfl
      · rintro ⟨y, x⟩ hq
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hq
        exact ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨hmem_allL x, hmem_allL y⟩, hq.2.2⟩, hq.1.2⟩, rfl⟩
    rw [hbij]
    have hinner : ∀ y : L,
        (∑ x ∈ Finset.Icc ⊥ y, IncidenceAlgebra.mu R ⊥ x * IncidenceAlgebra.mu R y ⊤) =
          if y = ⊥ then IncidenceAlgebra.mu R ⊥ ⊤ else 0 := fun y ↦ by
      rw [← Finset.sum_mul, IncidenceAlgebra.sum_Icc_mu_right]
      by_cases hy : y = ⊥
      · subst hy; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
      · simp [eq_comm, hy]
    have hbot_mem : (⊥ : L) ∈ allL.filter (fun y ↦ ∃ a ∈ A, y < a) :=
      Finset.mem_filter.2 ⟨hmem_allL _, a₀, ha₀A,
        lt_of_le_of_ne bot_le (fun h ↦ hbot_not (h.symm ▸ ha₀A))⟩
    simp_rw [hinner, Finset.sum_ite_eq', ite_eq_left_iff]
    intro h; exact (h hbot_mem).elim
  have hhit_sum : ∑ p ∈ hit, IncidenceAlgebra.mu R ⊥ p.1 * IncidenceAlgebra.mu R p.2 ⊤ =
      -IncidenceAlgebra.mu R (⊥ : L) ⊤ := by
    have hdisj : Disjoint hit miss := Finset.disjoint_filter_filter_not P_le P_le _
    have hunion : hit ∪ miss = P_le := Finset.filter_union_filter_not_eq _ P_le
    have h := Finset.sum_union hdisj
      (f := fun p : L × L ↦ IncidenceAlgebra.mu R ⊥ p.1 * IncidenceAlgebra.mu R p.2 ⊤)
    rw [hunion, htotal, hmiss_eq, Finset.sum_union hmiss_disj, hsumL, hsumR] at h
    have h0 : IncidenceAlgebra.mu R (⊥ : L) ⊤ + 0 = IncidenceAlgebra.mu R (⊥ : L) ⊤ +
        (∑ x ∈ hit, IncidenceAlgebra.mu R ⊥ x.1 * IncidenceAlgebra.mu R x.2 ⊤ +
          IncidenceAlgebra.mu R (⊥ : L) ⊤) := by
      rw [add_zero]; conv_rhs => rw [← add_assoc, add_comm (IncidenceAlgebra.mu R (⊥ : L) ⊤),
        add_assoc]
      exact h
    exact eq_neg_of_add_eq_zero_left (add_left_cancel h0).symm
  calc IncidenceAlgebra.mu R (⊥ : L) ⊤
      = -(-IncidenceAlgebra.mu R (⊥ : L) ⊤) := (neg_neg _).symm
    _ = -∑ p ∈ hit, IncidenceAlgebra.mu R ⊥ p.1 * IncidenceAlgebra.mu R p.2 ⊤ := by rw [hhit_sum]
    _ = S := hRHS1.symm
    _ = ∑ B ∈ A.powerset.filter (fun B ↦ B.Nonempty ∧ B.inf id = ⊥ ∧ B.sup id = ⊤),
          (-1 : R) ^ #B := hLHS

/-- **Rota's crosscut theorem and vanishing corollaries**: for any locally finite bounded lattice
`L`, associative unital ring `R`, and crosscut antichain `A`, proves:
1. `μ(⊥, ⊤) = ∑_{∅ ≠ B ⊆ A, inf B = ⊥, sup B = ⊤} (-1)^|B|`;
2. vanishing of `μ(⊥, ⊤)` whenever no nonempty subset of `A` spans `[⊥, ⊤]`;
3. vanishing of `μ(⊥, ⊤)` whenever `A.inf id ≠ ⊥ ∨ A.sup id ≠ ⊤`. -/
theorem rotaCrosscutTheorem_antichainSpanning_mobius {L R : Type*} [Lattice L] [BoundedOrder L]
    [LocallyFiniteOrder L] [DecidableEq L] [DecidableLT L] [Ring R]
    {A : Finset L} (hA : IsCrosscutAntichain A) :
    (IncidenceAlgebra.mu R (⊥ : L) ⊤ =
      ∑ B ∈ A.powerset.filter (fun B ↦ B.Nonempty ∧ B.inf id = ⊥ ∧ B.sup id = ⊤),
        (-1 : R) ^ #B) ∧
    ((∀ B ∈ A.powerset, B.Nonempty → B.inf id ≠ ⊥ ∨ B.sup id ≠ ⊤) →
      IncidenceAlgebra.mu R (⊥ : L) ⊤ = 0) ∧
    ((A.inf id ≠ ⊥ ∨ A.sup id ≠ ⊤) → IncidenceAlgebra.mu R (⊥ : L) ⊤ = 0) := by
  have hmain := rota_crosscut_eq (R := R) hA
  refine ⟨hmain, ?_, ?_⟩
  · intro hno
    rw [hmain]
    refine Finset.sum_eq_zero fun B hB ↦ ?_
    rcases Finset.mem_filter.1 hB with ⟨hBA, hBne, hinf, hsup⟩
    rcases hno B hBA hBne with h | h
    · exact (h hinf).elim
    · exact (h hsup).elim
  · intro hne
    rw [hmain]
    refine Finset.sum_eq_zero fun B hB ↦ ?_
    rcases Finset.mem_filter.1 hB with ⟨hBA, _, hinf, hsup⟩
    have hBsub : B ⊆ A := Finset.mem_powerset.1 hBA
    rcases hne with hinfA | hsupA
    · have hle : A.inf id ≤ B.inf id := Finset.inf_mono hBsub
      rw [hinf] at hle
      exact (hinfA (le_bot_iff.1 hle)).elim
    · have hle : B.sup id ≤ A.sup id := Finset.sup_mono hBsub
      rw [hsup] at hle
      exact (hsupA (top_le_iff.1 hle)).elim

end Crosscut

/-! ### 5. Lattice Evaluations and Subspace Lattice Möbius Formula -/

section LatticeEvaluations

/-- Möbius invariant of the finite Boolean lattice `Finset α`: `μ(⊥, ⊤) = (-1)^|α|`. -/
theorem booleanLattice_mu_bot_top {R α : Type*} [Ring R] [Fintype α] [DecidableEq α] :
    IncidenceAlgebra.mu R (⊥ : Finset α) ⊤ = (-1 : R) ^ Fintype.card α := by
  change IncidenceAlgebra.mu R (∅ : Finset α) Finset.univ = (-1 : R) ^ Fintype.card α
  rw [IncidenceAlgebra.mu_finset_of_subset (Finset.empty_subset Finset.univ),
    Finset.card_univ, Finset.card_empty, Nat.sub_zero]

private lemma finite_submodule_of_finiteDimensional {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] : Finite (Submodule K V) := by
  let b := Module.finBasis K V
  have _ : Finite V := Finite.of_equiv (Fin (Module.finrank K V) → K) b.equivFun.symm
  exact Finite.of_injective (fun W : Submodule K V ↦ (W : Set V)) SetLike.coe_injective

private lemma subspaceLattice_mu_bot_top_aux {R K : Type*} [Ring R] [Field K] [Fintype K] :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [LocallyFiniteOrder (Submodule K V)] [DecidableEq (Submodule K V)],
      Module.finrank K V = n →
      IncidenceAlgebra.mu R (⊥ : Submodule K V) ⊤ =
        (-1 : R) ^ n * (Fintype.card K : R) ^ (n.choose 2) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ _ _ hfin
    have _ : Subsingleton V := Module.finrank_zero_iff.mp hfin
    have hbot : (⊥ : Submodule K V) = ⊤ := Subsingleton.elim _ _
    rw [hbot, IncidenceAlgebra.mu_self]
    simp
  | succ n ih =>
    intro V _ _ _ _ _ hfin
    let b : Module.Basis (Fin (n + 1)) K V := Module.finBasisOfFinrankEq K V hfin
    let a : Submodule K V := K ∙ b 0
    have hb0 : b 0 ≠ 0 := b.ne_zero 0
    have ha_not_le : ¬ a ≤ ⊥ := fun h ↦
      hb0 ((Submodule.mem_bot (R := K)).1 (h (Submodule.mem_span_singleton_self (b 0))))
    have hW := weisner_join_mu_eq_zero (R := R) (⊥ : Submodule K V) ⊤ a ha_not_le
    let F := (Finset.Icc (⊥ : Submodule K V) ⊤).filter (fun W ↦ W ⊔ a = ⊤)
    have htopF : (⊤ : Submodule K V) ∈ F :=
      Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨bot_le, le_top⟩, top_sup_eq a⟩
    rw [← Finset.add_sum_erase F (fun W ↦ IncidenceAlgebra.mu R ⊥ W) htopF] at hW
    have hmu_eq : IncidenceAlgebra.mu R (⊥ : Submodule K V) ⊤ =
        -∑ W ∈ F.erase ⊤, IncidenceAlgebra.mu R ⊥ W := eq_neg_of_add_eq_zero_left hW
    let Wfun : (Fin n → K) → Submodule K V := fun c ↦
      Submodule.span K (Set.range (fun i : Fin n ↦ b i.succ - c i • b 0))
    have hlin : ∀ c : Fin n → K,
        LinearIndependent K (fun i : Fin n ↦ b i.succ - c i • b 0) := fun c ↦ by
      rw [Fintype.linearIndependent_iff]
      intro α hsum i
      have h0 : (∑ j : Fin n, α j • (b j.succ - c j • b 0)) =
          (∑ j : Fin n, α j • b j.succ) + (-∑ j : Fin n, α j * c j) • b 0 := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, neg_smul,
          sub_eq_add_neg]
      rw [h0] at hsum
      have hrepr := congrArg (fun v ↦ (b.repr v) i.succ) hsum
      simp only [map_add, map_sum, map_smul, Finsupp.coe_add, Finsupp.coe_smul,
        Finset.sum_apply', Pi.add_apply, Pi.smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hrepr
      have hne0 : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      have hsucc : ∀ x : Fin n, (x.succ = i.succ) ↔ x = i := fun x ↦ Fin.succ_inj
      simp only [hne0, ite_false, mul_zero, add_zero, hsucc, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hrepr
      exact hrepr
    have hW_finrank : ∀ c : Fin n → K, Module.finrank K (Wfun c) = n := fun c ↦
      (Module.finrank_eq_card_basis (Module.Basis.span (hlin c))).trans (Fintype.card_fin n)
    have hW_sup : ∀ c : Fin n → K, Wfun c ⊔ a = ⊤ := fun c ↦ by
      rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine Fin.cases (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (b 0)))
        (fun i ↦ ?_) j
      rw [← sub_add_cancel (b i.succ) (c i • b 0)]
      exact Submodule.add_mem_sup (Submodule.subset_span (Set.mem_range_self i))
        (Submodule.smul_mem a (c i) (Submodule.mem_span_singleton_self (b 0)))
    have hW_ne_top : ∀ c : Fin n → K, Wfun c ≠ ⊤ := fun c htop ↦ by
      have h1 := hW_finrank c; rw [htop, finrank_top, hfin] at h1; omega
    have hW_not_b0 : ∀ {W : Submodule K V}, W ⊔ a = ⊤ → W ≠ ⊤ → b 0 ∉ W := fun hsup hne hbmem ↦ by
      apply hne; rw [← hsup, eq_comm, sup_eq_left]
      exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hbmem)
    have hW_inj : Function.Injective Wfun := fun c₁ c₂ heq ↦ by
      ext i
      have hm1 : b i.succ - c₁ i • b 0 ∈ Wfun c₂ := by
        have hmem : b i.succ - c₁ i • b 0 ∈ Wfun c₁ := Submodule.subset_span (Set.mem_range_self i)
        rwa [heq] at hmem
      have hm2 : b i.succ - c₂ i • b 0 ∈ Wfun c₂ := Submodule.subset_span (Set.mem_range_self i)
      have hsub : (c₂ i - c₁ i) • b 0 ∈ Wfun c₂ := by
        have h := (Wfun c₂).sub_mem hm1 hm2
        rwa [sub_sub_sub_cancel_left, ← sub_smul] at h
      by_contra hne
      have hb0_mem : b 0 ∈ Wfun c₂ := by
        have := (Wfun c₂).smul_mem (c₂ i - c₁ i)⁻¹ hsub
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm hne)), one_smul] at this
      exact hW_not_b0 (hW_sup c₂) (hW_ne_top c₂) hb0_mem
    have hW_bij : ∑ W ∈ F.erase ⊤, IncidenceAlgebra.mu R ⊥ W =
        ∑ c : Fin n → K, IncidenceAlgebra.mu R ⊥ (Wfun c) := by
      symm
      refine Finset.sum_bij (fun c _ ↦ Wfun c) ?_ (fun _ _ _ _ h ↦ hW_inj h) ?_ (fun _ _ ↦ rfl)
      · intro c _
        exact Finset.mem_erase.2 ⟨hW_ne_top c,
          Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨bot_le, le_top⟩, hW_sup c⟩⟩
      · intro W hWmem
        obtain ⟨hWne, hWF⟩ := Finset.mem_erase.1 hWmem
        have hWsup : W ⊔ a = ⊤ := (Finset.mem_filter.1 hWF).2
        have hb0_not : b 0 ∉ W := hW_not_b0 hWsup hWne
        have hex : ∀ i : Fin n, ∃ c : K, b i.succ - c • b 0 ∈ W := fun i ↦ by
          have hbmem : b i.succ ∈ W ⊔ a := hWsup ▸ Submodule.mem_top
          rcases Submodule.mem_sup.1 hbmem with ⟨w, hw, y, hy, hwy⟩
          rcases Submodule.mem_span_singleton.1 hy with ⟨c, rfl⟩
          exact ⟨c, by rw [← hwy, add_sub_cancel_right]; exact hw⟩
        choose c hc using hex
        refine ⟨c, Finset.mem_univ c, ?_⟩
        have hWc_le : Wfun c ≤ W := Submodule.span_le.2 (Set.range_subset_iff.2 hc)
        have hdisj : W ⊓ a = ⊥ :=
          disjoint_iff.1 ((Submodule.disjoint_span_singleton' hb0).2 hb0_not)
        have hrank_sum := Submodule.finrank_sup_add_finrank_inf_eq W a
        rw [hWsup, hdisj, finrank_top, hfin, finrank_bot, add_zero,
          finrank_span_singleton hb0] at hrank_sum
        exact Submodule.eq_of_le_of_finrank_eq hWc_le (by rw [hW_finrank c]; omega)
    have hterm : ∀ c : Fin n → K,
        IncidenceAlgebra.mu R ⊥ (Wfun c) =
          (-1 : R) ^ n * (Fintype.card K : R) ^ (n.choose 2) := fun c ↦ by
      let _ : DecidablePred (· ∈ Set.Iic (Wfun c)) := Classical.decPred _
      let _ : DecidableEq (Submodule K (Wfun c)) := Classical.decEq _
      let _ : LocallyFiniteOrder (Submodule K (Wfun c)) :=
        (Submodule.mapIic (Wfun c)).locallyFiniteOrder
      have hloc := IncidenceAlgebra.mu_subtype_Iic (𝕜 := R)
        (b := Wfun c) ⟨⊥, Set.mem_Iic.2 bot_le⟩ ⟨Wfun c, Set.mem_Iic.2 le_rfl⟩
      have hiso := (Submodule.mapIic (Wfun c)).mu_map (𝕜 := R) (⊥ : Submodule K (Wfun c)) ⊤
      have hbot_map : Submodule.mapIic (Wfun c) (⊥ : Submodule K (Wfun c)) =
          ⟨⊥, Set.mem_Iic.2 bot_le⟩ := Subtype.ext (Submodule.map_bot _)
      have htop_map : Submodule.mapIic (Wfun c) (⊤ : Submodule K (Wfun c)) =
          ⟨Wfun c, Set.mem_Iic.2 le_rfl⟩ := by ext x; simp
      rw [hbot_map, htop_map, hloc] at hiso
      change IncidenceAlgebra.mu R ⊥ (Wfun c) = IncidenceAlgebra.mu R ⊥ ⊤ at hiso
      rw [hiso]; exact ih (Wfun c) (hW_finrank c)
    rw [hmu_eq, hW_bij, Finset.sum_congr rfl (fun c _ ↦ hterm c), Finset.sum_const,
      Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hchoose : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hcomm_nat : ∀ (m : ℕ), (m : R) * (-1 : R) ^ n = (-1 : R) ^ n * (m : R) := fun m ↦
      ((Nat.cast_commute m (-1 : R)).pow_right n).eq
    rw [hchoose, ← Nat.cast_pow, pow_add, pow_add, pow_one, ← mul_assoc, hcomm_nat, mul_assoc]
    simp only [neg_mul, mul_neg_one, Nat.cast_pow]

/-- **Subspace lattice Möbius formula**: over a finite field `K` of cardinality `q = Fintype.card K`
and any finite-dimensional `K`-vector space `V` of dimension `n = Module.finrank K V`,
`μ_R(⊥, ⊤) = (-1)^n · q^{C(n, 2)}` in `Submodule K V`. -/
theorem subspaceLattice_mu_bot_top {R K V : Type*} [Ring R] [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (_instLFO : LocallyFiniteOrder (Submodule K V))
    (_instDec : DecidableEq (Submodule K V)) :
    IncidenceAlgebra.mu R (⊥ : Submodule K V) ⊤ =
      (-1 : R) ^ Module.finrank K V * (Fintype.card K : R) ^ (Module.finrank K V).choose 2 :=
  subspaceLattice_mu_bot_top_aux (Module.finrank K V) V rfl

private lemma fin_three_not_complemented : ¬ ComplementedLattice (Fin 3) := by
  intro ⟨h⟩
  obtain ⟨x, hx⟩ := h (1 : Fin 3)
  have hd : x ⊓ (1 : Fin 3) = ⊥ := hx.symm.disjoint.eq_bot
  have hc : x ⊔ (1 : Fin 3) = ⊤ := hx.symm.codisjoint.eq_top
  fin_cases x <;> revert hd hc <;> decide

private lemma mu_zmod2_fin_fun (n : ℕ) [NeZero n] :
    Nontrivial (Submodule (ZMod 2) (Fin n → ZMod 2)) ∧
      ∃ (_ : LocallyFiniteOrder (Submodule (ZMod 2) (Fin n → ZMod 2)))
          (_ : DecidableEq (Submodule (ZMod 2) (Fin n → ZMod 2))),
        IncidenceAlgebra.mu ℤ (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) ⊤ =
          (-1 : ℤ) ^ n * (2 : ℤ) ^ (n.choose 2) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩, ?_⟩
  · have hm : (fun _ : Fin n ↦ (1 : ZMod 2)) ∈ (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) :=
      h ▸ Submodule.mem_top
    exact one_ne_zero (congrFun ((Submodule.mem_bot (R := ZMod 2)).1 hm) 0)
  · let _ : Fintype (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
      @Fintype.ofFinite _ finite_submodule_of_finiteDimensional
    let instDec : DecidableEq (Submodule (ZMod 2) (Fin n → ZMod 2)) := Classical.decEq _
    let _ : DecidableLE (Submodule (ZMod 2) (Fin n → ZMod 2)) := Classical.decRel _
    let _ : DecidableLT (Submodule (ZMod 2) (Fin n → ZMod 2)) := Classical.decRel _
    let instLFO : LocallyFiniteOrder (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
      Fintype.toLocallyFiniteOrder
    refine ⟨instLFO, instDec, ?_⟩
    rw [subspaceLattice_mu_bot_top (R := ℤ) (K := ZMod 2) (V := Fin n → ZMod 2) instLFO instDec,
      Module.finrank_fin_fun, ZMod.card]
    norm_num

private theorem crapoDiamond_crosscut_witness :
    Nontrivial _root_.Order.CrapoDiamond ∧
      IsCrosscutAntichain ({.a, .b, .c} : Finset _root_.Order.CrapoDiamond) ∧
      ¬ IsCrosscutAntichain ({.a, .b} : Finset _root_.Order.CrapoDiamond) := by
  classical
  have hCrapo_pos : IsCrosscutAntichain ({.a, .b, .c} : Finset _root_.Order.CrapoDiamond) := by
    rw [isCrosscutAntichain_iff]
    refine ⟨by decide, fun x hx y hy hne hxy ↦ ?_, by decide, by decide, fun M hM ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      revert hxy hne
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide
    · rw [PosetChain.mem_maximalChainFinsetsIcc] at hM
      rcases PosetChain.mem_strictChainFinsetsIcc.1 hM.1 with ⟨_, _, hbot, htop⟩
      by_contra hnot
      rw [Finset.not_nonempty_iff_eq_empty] at hnot
      have haM : _root_.Order.CrapoDiamond.a ∉ M := fun h ↦
        Finset.notMem_empty _ (hnot ▸ Finset.mem_inter.2 ⟨by decide, h⟩)
      have hbM : _root_.Order.CrapoDiamond.b ∉ M := fun h ↦
        Finset.notMem_empty _ (hnot ▸ Finset.mem_inter.2 ⟨by decide, h⟩)
      have hcM : _root_.Order.CrapoDiamond.c ∉ M := fun h ↦
        Finset.notMem_empty _ (hnot ▸ Finset.mem_inter.2 ⟨by decide, h⟩)
      have hMeq : M = {⊥, ⊤} := Finset.Subset.antisymm (fun z hz ↦ by
        cases z
        · exact Finset.mem_insert_self _ _
        · exact absurd hz haM
        · exact absurd hz hbM
        · exact absurd hz hcM
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (Finset.insert_subset_iff.2 ⟨hbot, Finset.singleton_subset_iff.2 htop⟩)
      have hbad := hM.2 .a (by decide) haM; rw [hMeq] at hbad; exact hbad (by decide)
  have hCrapo_neg : ¬ IsCrosscutAntichain ({.a, .b} : Finset _root_.Order.CrapoDiamond) := by
    intro h
    have hM : ({⊥, .c, ⊤} : Finset _root_.Order.CrapoDiamond) ∈
        PosetChain.maximalChainFinsetsIcc ⊥ ⊤ :=
      PosetChain.mem_maximalChainFinsetsIcc.2
        ⟨PosetChain.mem_strictChainFinsetsIcc.2 ⟨by decide, by decide, by decide, by decide⟩,
          by decide⟩
    obtain ⟨x, hx⟩ := (isCrosscutAntichain_iff.1 h).2.2.2.2 _ hM
    rw [Finset.mem_inter] at hx; revert x hx; decide
  exact ⟨⟨.bot, .top, by decide⟩, hCrapo_pos, hCrapo_neg⟩

-- Concrete `[Nontrivial]` Möbius evaluations and sharpness witnesses across Boolean, partition,
-- subspace, total-order, and modular diamond lattices, plus crosscut positive and negative
-- witnesses.
example :
    Nontrivial (Finset (Fin 3)) ∧
      IncidenceAlgebra.mu ℤ (⊥ : Finset (Fin 3)) ⊤ = -1 ∧
      evenChainCount (⊥ : Finset (Fin 3)) ⊤ = 6 ∧
      oddChainCount (⊥ : Finset (Fin 3)) ⊤ = 7 ∧
      reducedEulerCharOrderComplex ℤ (⊥ : Finset (Fin 3)) ⊤ = -1 ∧
      Nontrivial (Finpartition (Finset.univ : Finset (Fin 3))) ∧
      IncidenceAlgebra.mu ℤ (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) ⊤ = 2 ∧
      Nontrivial (Finpartition (Finset.univ : Finset (Fin 4))) ∧
      IncidenceAlgebra.mu ℤ (⊥ : Finpartition (Finset.univ : Finset (Fin 4))) ⊤ = -6 ∧
      Nontrivial (Submodule (ZMod 2) (Fin 2 → ZMod 2)) ∧
      (∃ (_ : LocallyFiniteOrder (Submodule (ZMod 2) (Fin 2 → ZMod 2)))
          (_ : DecidableEq (Submodule (ZMod 2) (Fin 2 → ZMod 2))),
        IncidenceAlgebra.mu ℤ (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) ⊤ = 2) ∧
      Nontrivial (Submodule (ZMod 2) (Fin 3 → ZMod 2)) ∧
      (∃ (_ : LocallyFiniteOrder (Submodule (ZMod 2) (Fin 3 → ZMod 2)))
          (_ : DecidableEq (Submodule (ZMod 2) (Fin 3 → ZMod 2))),
        IncidenceAlgebra.mu ℤ (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) ⊤ = -8) ∧
      Nontrivial (Fin 3) ∧
      ¬ ComplementedLattice (Fin 3) ∧
      IncidenceAlgebra.mu ℤ (⊥ : Fin 3) ⊤ = 0 ∧
      Nontrivial _root_.Order.CrapoDiamond ∧
      IncidenceAlgebra.mu ℤ (⊥ : _root_.Order.CrapoDiamond) ⊤ = 2 ∧
      IsCrosscutAntichain ({.a, .b, .c} : Finset _root_.Order.CrapoDiamond) ∧
      ¬ IsCrosscutAntichain ({.a, .b} : Finset _root_.Order.CrapoDiamond) := by
  classical
  have hB3 : IncidenceAlgebra.mu ℤ (⊥ : Finset (Fin 3)) ⊤ = -1 := by
    rw [booleanLattice_mu_bot_top, Fintype.card_fin]; norm_num
  have hB3_eul : reducedEulerCharOrderComplex ℤ (⊥ : Finset (Fin 3)) ⊤ = -1 := by
    rw [← (incidenceAlgebra_mobiusInversion_philipHallEuler.2.2.2.2
      (by decide : (⊥ : Finset (Fin 3)) < ⊤)).2]
    exact hB3
  have hB3_sum : evenChainCount (⊥ : Finset (Fin 3)) ⊤ +
      oddChainCount (⊥ : Finset (Fin 3)) ⊤ = 13 := by
    rw [← PosetChain.finset_fin3_maximalChain_witness.2.2.2.2.1, evenChainCount_apply,
      oddChainCount_apply, ← Finset.card_union_of_disjoint]
    · congr 1; ext C
      simp only [Finset.mem_union, @Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
        (Nat.even_or_odd (#C - 1)).elim (fun he ↦ Or.inl ⟨h, he⟩) (fun ho ↦ Or.inr ⟨h, ho⟩)⟩
    · rw [Finset.disjoint_left]
      intro C he ho
      rw [@Finset.mem_filter _ _ (Classical.decPred _)] at he ho
      exact (Nat.not_odd_iff_even.2 he.2) ho.2
  have hB3_diff : (evenChainCount (⊥ : Finset (Fin 3)) ⊤ : ℤ) -
      (oddChainCount (⊥ : Finset (Fin 3)) ⊤ : ℤ) = -1 := by
    rw [← (incidenceAlgebra_mobiusInversion_philipHallEuler.2.2.2.2
      (by decide : (⊥ : Finset (Fin 3)) < ⊤)).1]
    exact hB3
  obtain ⟨hS2_nt, hS2⟩ := mu_zmod2_fin_fun 2
  obtain ⟨hS3_nt, hS3⟩ := mu_zmod2_fin_fun 3
  obtain ⟨hCrapo_nt, hCrapo_pos, hCrapo_neg⟩ := crapoDiamond_crosscut_witness
  refine ⟨⟨∅, Finset.univ, by decide⟩, hB3, by omega, by omega, hB3_eul,
    ⟨⊥, ⊤, ?_⟩, ?_, ⟨⊥, ⊤, ?_⟩, ?_, hS2_nt, by simpa using hS2, hS3_nt, by simpa using hS3,
    ⟨0, 2, by decide⟩, fin_three_not_complemented,
    (weisnerTheorem_latticeMobius_complementSumZero.2.2.2.2 fin_three_not_complemented).1,
    hCrapo_nt, _root_.Order.CrapoDiamond.mu_bot_top, hCrapo_pos, hCrapo_neg⟩
  · intro h; have hc := congrArg (fun P : Finpartition (Finset.univ : Finset (Fin 3)) ↦ #P.parts) h
    rw [Finpartition.card_bot, Finpartition.parts_top Finset.univ_nonempty.ne_empty,
      Finset.card_singleton] at hc; revert hc; decide
  · rw [IncidenceAlgebra.mu_bot_top_finpartition Finset.univ_nonempty]; norm_num [Nat.factorial]
  · intro h; have hc := congrArg (fun P : Finpartition (Finset.univ : Finset (Fin 4)) ↦ #P.parts) h
    rw [Finpartition.card_bot, Finpartition.parts_top Finset.univ_nonempty.ne_empty,
      Finset.card_singleton] at hc; revert hc; decide
  · rw [IncidenceAlgebra.mu_bot_top_finpartition Finset.univ_nonempty]; norm_num [Nat.factorial]

end LatticeEvaluations

end PaperLib.Order

end
