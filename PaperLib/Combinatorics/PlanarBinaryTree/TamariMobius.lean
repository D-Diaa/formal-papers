/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PlanarBinaryTree.OverUnder
public import PaperLib.Combinatorics.Enumerative.Tamari
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

import PaperLib.Order.MobiusInversion.CrapoComplement
import PaperLib.Order.MobiusInversion.Inversion
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Tamari Interval Factorization and Möbius Function Evaluation

This module develops the Björner–Wachs interval factorization and exact Möbius function evaluation
for the Tamari lattice on planar binary trees `BinaryTree.treesOfNumNodesEq n`, using Pallo's
bracket-vector realization `PalloVec n` and Weisner cancellation.

## Main declarations

* `PalloVec.instLocallyFiniteOrder`, `BinaryTree.instLocallyFiniteOrderTreesOfNumNodesEq`:
  computable locally finite order instances on `PalloVec n` and `BinaryTree.treesOfNumNodesEq n`.
* `BinaryTree.toPalloVec_leftComb`, `BinaryTree.toPalloVec_rightComb`,
  `BinaryTree.leftComb_eq_top_treesOfNumNodesEq`, `BinaryTree.rightComb_eq_bot_treesOfNumNodesEq`:
  extremality of left and right combs in the Tamari lattice.
* `BinaryTree.tamariMu`, `BinaryTree.tamariMu_eq_mu_orderDual`, `BinaryTree.tamariMu_eq_palloMu`,
  `BinaryTree.intCast_tamariMu`: canonical integer Tamari Möbius function from the left comb to a
  planar binary tree in the order-dual (Björner–Wachs / Chapoton–Frabetti) orientation.
* `PalloVec.over`, `BinaryTree.toPalloVec_over`, `PalloVec.IciOverOrderIso`,
  `PalloVec.IccOverTopOrderIso`, `PalloVec.mu_over_top`,
  `BinaryTree.tamariIntervalOverOrderIso`, `BinaryTree.tamariMu_over`: Pallo-vector realization
  of over-grafting, Björner–Wachs interval factorization, and multiplicativity of `tamariMu`.
* `PalloVec.underCorolla`, `BinaryTree.toPalloVec_corolla_under`, `PalloVec.coatom`,
  `PalloVec.mu_underCorolla_top_eq_zero`, `PalloVec.mu_bot_top`,
  `BinaryTree.tamariMu_rightComb`, `BinaryTree.tamariMu_corolla_under`,
  `BinaryTree.tamariMu_node`, `BinaryTree.sum_tamariMu_treesOfNumNodesEq`: coatoms of `PalloVec`,
  vanishing on non-comb over-primes, exact evaluation on right combs, and zero-sum cancellation.
-/

@[expose] public section

open Finset OrderDual PaperLib
open scoped BinaryTree PaperLib.BinaryTree

/-! ### Locally finite order instances on `PalloVec` and `BinaryTree.treesOfNumNodesEq` -/

namespace PalloVec

/-- Computable decidability of strict inequality on `PalloVec n`. -/
instance instDecidableLT (n : ℕ) : DecidableLT (PalloVec n) :=
  fun u v ↦ decidable_of_iff (u ≤ v ∧ ¬ v ≤ u) lt_iff_le_not_ge.symm

/-- Computable locally finite order structure on `PalloVec n`. -/
instance instLocallyFiniteOrder (n : ℕ) : LocallyFiniteOrder (PalloVec n) :=
  Fintype.toLocallyFiniteOrder

end PalloVec

namespace BinaryTree

open PaperLib.BinaryTree

/-- Computable decidability of Tamari inequality on `BinaryTree.treesOfNumNodesEq n`. -/
instance instDecidableLETreesOfNumNodesEq (n : ℕ) :
    DecidableLE (BinaryTree.treesOfNumNodesEq n) := fun t t' ↦
  decidable_of_iff (treesOrderIsoPalloVec n t ≤ treesOrderIsoPalloVec n t')
    (treesOrderIsoPalloVec n).le_iff_le

/-- Computable decidability of strict Tamari inequality on `BinaryTree.treesOfNumNodesEq n`. -/
instance instDecidableLTTreesOfNumNodesEq (n : ℕ) :
    DecidableLT (BinaryTree.treesOfNumNodesEq n) := fun t t' ↦
  decidable_of_iff (treesOrderIsoPalloVec n t < treesOrderIsoPalloVec n t')
    (treesOrderIsoPalloVec n).lt_iff_lt

/-- Computable locally finite order structure on `BinaryTree.treesOfNumNodesEq n`. -/
instance instLocallyFiniteOrderTreesOfNumNodesEq (n : ℕ) :
    LocallyFiniteOrder (BinaryTree.treesOfNumNodesEq n) :=
  Fintype.toLocallyFiniteOrder

/-! ### Comb extremality and the canonical Tamari Möbius function -/

/-- The Pallo bracket vector of the left comb `leftComb n` is the top element `⊤ : PalloVec n`. -/
theorem toPalloVec_leftComb (n : ℕ) :
    PalloVec.cast (numNodes_leftComb n) (toPalloVec (leftComb n)) = ⊤ := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    ext i; rw [PalloVec.val_cast_apply, PalloVec.val_top]
    let idx : Fin ((leftComb n) △ .nil).numNodes := i.cast (numNodes_leftComb (n + 1)).symm
    change (toPalloVec ((leftComb n) △ .nil)).1 idx = i.1
    by_cases hlt : i.1 < n
    · rw [toPalloVec_node_apply_lt (leftComb n) .nil (by
        change i.1 < (leftComb n).numNodes; rw [numNodes_leftComb]; exact hlt)]
      have hih := congrArg (fun w : PalloVec n ↦ w.1 ⟨i.1, hlt⟩) ih
      rw [PalloVec.val_cast_apply, PalloVec.val_top] at hih; simpa [Fin.cast, idx] using hih
    · rw [toPalloVec_node_apply_eq (leftComb n) .nil (by
        change i.1 = (leftComb n).numNodes; rw [numNodes_leftComb]; omega), numNodes_leftComb]
      omega

/-- The Pallo bracket vector of the right comb `rightComb n` is `⊥ : PalloVec n`. -/
theorem toPalloVec_rightComb (n : ℕ) :
    PalloVec.cast (numNodes_rightComb n) (toPalloVec (rightComb n)) = ⊥ := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    ext i; rw [PalloVec.val_cast_apply, PalloVec.val_bot]
    let idx : Fin (.nil △ (rightComb n)).numNodes := i.cast (numNodes_rightComb (n + 1)).symm
    change (toPalloVec (.nil △ (rightComb n))).1 idx = 0
    by_cases h0 : i.1 = 0
    · rw [toPalloVec_node_apply_eq .nil (rightComb n) (by change i.1 = 0; exact h0)]; rfl
    · rw [toPalloVec_node_apply_gt .nil (rightComb n) (by change 0 + 1 ≤ i.1; omega)]
      have hih := congrArg (fun w : PalloVec n ↦ w.1 ⟨i.1 - 1, by omega⟩) ih
      rw [PalloVec.val_cast_apply, PalloVec.val_bot] at hih; simpa [Fin.cast, idx] using hih

/-- Uncast form of `toPalloVec_rightComb`: `toPalloVec (rightComb n) = ⊥`. -/
theorem toPalloVec_rightComb_eq_bot (n : ℕ) : toPalloVec (rightComb n) = ⊥ :=
  (PalloVec.cast (numNodes_rightComb n)).injective (by rw [toPalloVec_rightComb, map_bot])

/-- A tree's Pallo bracket vector is `⊥` if and only if the tree is a right comb. -/
theorem toPalloVec_eq_bot_iff {t : BinaryTree Unit} :
    toPalloVec t = ⊥ ↔ t = rightComb t.numNodes := by
  refine ⟨fun h ↦ toPalloVec_injective_of_numNodes_eq (numNodes_rightComb t.numNodes).symm ?_,
    fun ht ↦ PalloVec.ext fun i ↦ ?_⟩
  · exact (PalloVec.cast (numNodes_rightComb t.numNodes)).injective
      (by rw [toPalloVec_rightComb, PalloVec.cast_trans, PalloVec.cast_refl, h])
  · exact (show ∀ (s : BinaryTree Unit) (n : ℕ), s = rightComb n →
        ∀ j : Fin s.numNodes, (toPalloVec s).1 j = 0 by
      rintro s n rfl j; rw [toPalloVec_rightComb_eq_bot]; rfl) t t.numNodes ht i

/-- Under `treesOrderIsoPalloVec n`, the left comb `leftComb n` maps to `⊤ : PalloVec n`. -/
theorem treesOrderIsoPalloVec_leftComb (n : ℕ) :
    treesOrderIsoPalloVec n ⟨leftComb n, mem_treesOfNumNodesEq.mpr (numNodes_leftComb n)⟩ = ⊤ := by
  rw [treesOrderIsoPalloVec_apply, treesEquivPalloVec_apply]; exact toPalloVec_leftComb n

/-- Under `treesOrderIsoPalloVec n`, the right comb `rightComb n` maps to `⊥ : PalloVec n`. -/
theorem treesOrderIsoPalloVec_rightComb (n : ℕ) :
    treesOrderIsoPalloVec n
      ⟨rightComb n, mem_treesOfNumNodesEq.mpr (numNodes_rightComb n)⟩ = ⊥ := by
  rw [treesOrderIsoPalloVec_apply, treesEquivPalloVec_apply]; exact toPalloVec_rightComb n

/-- The left comb `leftComb n` is the top element `⊤` of `BinaryTree.treesOfNumNodesEq n`. -/
theorem leftComb_eq_top_treesOfNumNodesEq (n : ℕ) :
    (⟨leftComb n, mem_treesOfNumNodesEq.mpr (numNodes_leftComb n)⟩ : treesOfNumNodesEq n) = ⊤ :=
  (treesOrderIsoPalloVec n).injective (by rw [treesOrderIsoPalloVec_leftComb, map_top])

/-- The right comb `rightComb n` is the bottom element `⊥` of `BinaryTree.treesOfNumNodesEq n`. -/
theorem rightComb_eq_bot_treesOfNumNodesEq (n : ℕ) :
    (⟨rightComb n, mem_treesOfNumNodesEq.mpr (numNodes_rightComb n)⟩ : treesOfNumNodesEq n) = ⊥ :=
  (treesOrderIsoPalloVec n).injective (by rw [treesOrderIsoPalloVec_rightComb, map_bot])

/-- The canonical Tamari Möbius function $\mu_{\mathrm{Tam}}(t) \in \mathbb{Z}$, defined as
$\mu_{Y_{|t|}}(t, \top)$, which equals the Möbius function from the left comb $L_{|t|}$ to $t$ in
the order-dual (Björner–Wachs / Chapoton–Frabetti) Tamari lattice $(Y_{|t|})^{\mathrm{op}}$. -/
def tamariMu (t : BinaryTree Unit) : ℤ :=
  IncidenceAlgebra.mu ℤ (⟨t, mem_treesOfNumNodesEq.mpr rfl⟩ : treesOfNumNodesEq t.numNodes) ⊤

/-- Definitional unfolding of `BinaryTree.tamariMu`. -/
theorem tamariMu_def (t : BinaryTree Unit) :
    tamariMu t =
      IncidenceAlgebra.mu ℤ (⟨t, mem_treesOfNumNodesEq.mpr rfl⟩ : treesOfNumNodesEq t.numNodes) ⊤ :=
  rfl

/-- `BinaryTree.tamariMu t` equals the Möbius function from `leftComb t.numNodes` to `t` in the
order-dual Tamari lattice `(treesOfNumNodesEq t.numNodes)ᵒᵈ`. -/
theorem tamariMu_eq_mu_orderDual (t : BinaryTree Unit) :
    tamariMu t =
      IncidenceAlgebra.mu ℤ
        (toDual (⟨leftComb t.numNodes,
          mem_treesOfNumNodesEq.mpr (numNodes_leftComb _)⟩ : treesOfNumNodesEq t.numNodes))
        (toDual (⟨t, mem_treesOfNumNodesEq.mpr rfl⟩ : treesOfNumNodesEq t.numNodes)) := by
  rw [leftComb_eq_top_treesOfNumNodesEq, IncidenceAlgebra.mu_toDual, tamariMu_def]

/-- `BinaryTree.tamariMu t` equals `IncidenceAlgebra.mu ℤ (toPalloVec t) ⊤` in `PalloVec`. -/
theorem tamariMu_eq_palloMu (t : BinaryTree Unit) :
    tamariMu t = IncidenceAlgebra.mu ℤ (toPalloVec t) ⊤ := by
  rw [tamariMu_def, ← OrderIso.mu_map (treesOrderIsoPalloVec t.numNodes)]
  simp [treesOrderIsoPalloVec_apply, treesEquivPalloVec_apply]

/-- For any `t : treesOfNumNodesEq n`, `tamariMu t.1` equals `IncidenceAlgebra.mu ℤ t ⊤`. -/
theorem tamariMu_eq_mu_treesOfNumNodesEq {n : ℕ} (t : treesOfNumNodesEq n) :
    tamariMu t.1 = IncidenceAlgebra.mu ℤ t ⊤ := by
  rcases t with ⟨t, ht⟩; obtain rfl : t.numNodes = n := mem_treesOfNumNodesEq.mp ht; rfl

/-- Scalar transport of `BinaryTree.tamariMu` into any associative unital ring `𝕜`. -/
theorem intCast_tamariMu {𝕜 : Type*} [Ring 𝕜] (t : BinaryTree Unit) :
    (tamariMu t : 𝕜) =
      IncidenceAlgebra.mu 𝕜 (⟨t, mem_treesOfNumNodesEq.mpr rfl⟩ : treesOfNumNodesEq t.numNodes) ⊤ :=
  IncidenceAlgebra.intCast_mu _ _

@[simp]
theorem tamariMu_leftComb (n : ℕ) : tamariMu (leftComb n) = 1 := by
  rw [tamariMu_eq_palloMu, ← OrderIso.mu_map (PalloVec.cast (numNodes_leftComb n)),
    OrderIso.map_top, toPalloVec_leftComb, IncidenceAlgebra.mu_self]

@[simp] theorem tamariMu_nil : tamariMu .nil = 1 := tamariMu_leftComb 0

@[simp] theorem tamariMu_corolla : tamariMu corolla = 1 := tamariMu_leftComb 1

end BinaryTree

/-! ### Pallo-vector realization of `over` and Björner–Wachs interval factorization -/

namespace PalloVec

open PaperLib.PalloVec

/-- Over-grafting preserves the Pallo bracket-vector condition `IsPalloVec`. -/
theorem isPalloVec_over {p q : ℕ} (u : PalloVec p) (v : PalloVec q) :
    IsPalloVec (fun idx : Fin (p + q) ↦
      if hlt : idx.1 < p then u.1 ⟨idx.1, hlt⟩
      else let j : Fin q := ⟨idx.1 - p, by omega⟩; if v.1 j = j.1 then idx.1 else v.1 j) := by
  refine ⟨fun idx ↦ ?_, fun i j hji hlj ↦ ?_⟩
  · dsimp only; split_ifs with hlt hv
    · exact u.le_index ⟨idx.1, hlt⟩
    · exact le_rfl
    · have := v.le_index ⟨idx.1 - p, by omega⟩; dsimp only at this; omega
  · dsimp only at hlj ⊢; have hji_val : j.1 ≤ i.1 := hji
    by_cases hi : i.1 < p
    · have hj : j.1 < p := by omega
      simp only [hi, hj, ↓reduceDIte] at hlj ⊢
      exact u.bracket_le (show (⟨j.1, hj⟩ : Fin p) ≤ ⟨i.1, hi⟩ from hji_val) hlj
    · simp only [hi, ↓reduceDIte] at hlj ⊢
      let si : Fin q := ⟨i.1 - p, by omega⟩
      by_cases hvi : v.1 si = si.1
      · change i.1 - (if v.1 si = si.1 then i.1 else v.1 si) ≤ _; rw [ite_eq_left hvi]; omega
      · change i.1 - (if v.1 si = si.1 then i.1 else v.1 si) ≤ j.1 at hlj
        change i.1 - (if v.1 si = si.1 then i.1 else v.1 si) ≤ _
        rw [ite_eq_right hvi] at hlj ⊢
        have hvi_lt : v.1 si < i.1 - p := lt_of_le_of_ne (v.le_index si) hvi
        simp only [show ¬ j.1 < p by omega, ↓reduceDIte]
        let sj : Fin q := ⟨j.1 - p, by omega⟩
        have hbr : (i.1 - p) - v.1 si ≤ (j.1 - p) - v.1 sj :=
          v.bracket_le (i := si) (j := sj) (by change j.1 - p ≤ i.1 - p; omega)
            (by change (i.1 - p) - v.1 si ≤ j.1 - p; omega)
        change i.1 - v.1 si ≤ j.1 - (if v.1 sj = sj.1 then j.1 else v.1 sj)
        rw [ite_eq_right (by change v.1 sj ≠ j.1 - p; omega)]; omega

/-- Over-grafting product `PalloVec.over u v : PalloVec (p + q)` corresponding to Loday's
`BinaryTree.over` under `BinaryTree.toPalloVec`. -/
def over {p q : ℕ} (u : PalloVec p) (v : PalloVec q) : PalloVec (p + q) :=
  mk (fun idx ↦ if hlt : idx.1 < p then u.1 ⟨idx.1, hlt⟩
      else let j : Fin q := ⟨idx.1 - p, by omega⟩; if v.1 j = j.1 then idx.1 else v.1 j)
    (isPalloVec_over u v)

/-- Piecewise unfolding of `(PalloVec.over u v).1 idx`. -/
theorem val_over_def {p q : ℕ} (u : PalloVec p) (v : PalloVec q) (idx : Fin (p + q)) :
    (over u v).1 idx = if hlt : idx.1 < p then u.1 ⟨idx.1, hlt⟩
      else let j : Fin q := ⟨idx.1 - p, by omega⟩; if v.1 j = j.1 then idx.1 else v.1 j := rfl

@[simp, grind =] theorem val_over_left {p q : ℕ} (u : PalloVec p) (v : PalloVec q) (i : Fin p) :
    (over u v).1 ⟨i.1, by omega⟩ = u.1 i := by rw [val_over_def, dite_eq_left i.2]

/-- Evaluation of `PalloVec.over u v` on prefix indices `idx < p`. -/
theorem val_over_of_lt {p q : ℕ} (u : PalloVec p) (v : PalloVec q) {idx : Fin (p + q)}
    (hlt : idx.1 < p) : (over u v).1 idx = u.1 ⟨idx.1, hlt⟩ := by
  rw [val_over_def, dite_eq_left hlt]

@[simp, grind =] theorem val_over_right {p q : ℕ} (u : PalloVec p) (v : PalloVec q) (j : Fin q) :
    (over u v).1 ⟨p + j.1, by omega⟩ = if v.1 j = j.1 then p + j.1 else v.1 j := by
  rw [val_over_def, dite_eq_right (by change ¬ p + j.1 < p; omega),
    show (⟨p + j.1 - p, by omega⟩ : Fin q) = j from Fin.ext (by change p + j.1 - p = j.1; omega)]

/-- Evaluation of `PalloVec.over u v` on suffix indices `p ≤ idx`. -/
theorem val_over_of_ge {p q : ℕ} (u : PalloVec p) (v : PalloVec q) {idx : Fin (p + q)}
    (hge : p ≤ idx.1) : (over u v).1 idx =
      if v.1 ⟨idx.1 - p, by omega⟩ = idx.1 - p then idx.1 else v.1 ⟨idx.1 - p, by omega⟩ := by
  rw [val_over_def, dite_eq_right (by omega)]

@[simp] theorem val_over_split {p q : ℕ} (hq : 0 < q) (u : PalloVec p) (v : PalloVec q) :
    (over u v).1 ⟨p, by omega⟩ = p := by
  have hv0 : v.1 ⟨0, hq⟩ = 0 := Nat.eq_zero_of_le_zero (v.le_index ⟨0, hq⟩)
  simpa [hv0] using val_over_right u v ⟨0, hq⟩

@[simp] theorem over_top_top (p q : ℕ) : over (⊤ : PalloVec p) (⊤ : PalloVec q) = ⊤ := by
  ext idx; rw [val_over_def, val_top]; split_ifs <;> simp

/-- Componentwise order characterization of `PalloVec.over`. -/
@[simp]
theorem over_le_over_iff {p q : ℕ} {u₁ u₂ : PalloVec p} {v₁ v₂ : PalloVec q} :
    over u₁ v₁ ≤ over u₂ v₂ ↔ u₁ ≤ u₂ ∧ v₁ ≤ v₂ := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hu, hv⟩ idx ↦ ?_⟩
  · have hi := h ⟨i.1, by omega⟩; rwa [val_over_left, val_over_left] at hi
  · have hj := h ⟨p + j.1, by omega⟩; rw [val_over_right, val_over_right] at hj
    by_cases hv₂ : v₂.1 j = j.1
    · rw [hv₂]; exact v₁.le_index j
    · rw [ite_eq_right hv₂] at hj
      have hv₂_lt : v₂.1 j < j.1 := lt_of_le_of_ne (v₂.le_index j) hv₂
      by_cases hv₁ : v₁.1 j = j.1
      · rw [ite_eq_left hv₁] at hj; omega
      · rwa [ite_eq_right hv₁] at hj
  · by_cases hlt : idx.1 < p
    · rw [val_over_of_lt u₁ v₁ hlt, val_over_of_lt u₂ v₂ hlt]; exact hu ⟨idx.1, hlt⟩
    · rw [val_over_of_ge u₁ v₁ (by omega), val_over_of_ge u₂ v₂ (by omega)]
      let j : Fin q := ⟨idx.1 - p, by omega⟩
      have hvj : v₁.1 j ≤ v₂.1 j := hv j; have hv₂_le : v₂.1 j ≤ idx.1 - p := v₂.le_index j
      change (if v₁.1 j = idx.1 - p then idx.1 else v₁.1 j) ≤
        if v₂.1 j = idx.1 - p then idx.1 else v₂.1 j
      split_ifs <;> omega

/-- Injectivity of `PalloVec.over` at fixed lengths `p, q`. -/
theorem over_inj {p q : ℕ} {u₁ u₂ : PalloVec p} {v₁ v₂ : PalloVec q} :
    over u₁ v₁ = over u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  rw [le_antisymm_iff, over_le_over_iff, over_le_over_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨le_antisymm h1 h3, le_antisymm h2 h4⟩,
    fun ⟨rfl, rfl⟩ ↦ ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩⟩

/-- Dichotomy for any Pallo vector `z : PalloVec (p + q)` fixing `p`: every suffix coordinate
`z (p + j)` either equals `p + j` or is strictly less than `j`. -/
theorem val_over_split_eq_or_lt {p q : ℕ} {hq : 0 < q} (z : PalloVec (p + q))
    (hz : z.1 ⟨p, by omega⟩ = p) (j : Fin q) :
    z.1 ⟨p + j.1, by omega⟩ = p + j.1 ∨ z.1 ⟨p + j.1, by omega⟩ < j.1 := by
  by_cases hlt : z.1 ⟨p + j.1, by omega⟩ < j.1
  · exact Or.inr hlt
  · left
    have hle := z.le_index ⟨p + j.1, by omega⟩
    have hbr := z.bracket_le (i := ⟨p + j.1, by omega⟩) (j := ⟨p, by omega⟩)
      (by change p ≤ p + j.1; omega) (by change p + j.1 - z.1 ⟨p + j.1, by omega⟩ ≤ p; omega)
    dsimp only at hle hbr; omega

/-- Prefix projection `PalloVec (p + q) → PalloVec p` onto the first `p` coordinates. -/
def overLeft {p q : ℕ} (z : PalloVec (p + q)) : PalloVec p :=
  mk (fun i ↦ z.1 ⟨i.1, by omega⟩)
    ⟨fun i ↦ z.le_index ⟨i.1, by omega⟩, fun i j hji hlj ↦
      z.bracket_le (i := ⟨i.1, by omega⟩) (j := ⟨j.1, by omega⟩) hji hlj⟩

@[simp, grind =] theorem val_overLeft {p q : ℕ} (z : PalloVec (p + q)) (i : Fin p) :
    (overLeft z).1 i = z.1 ⟨i.1, by omega⟩ := rfl

/-- Suffix projection preserves `IsPalloVec` whenever `z` fixes index `p`. -/
theorem isPalloVec_overRight {p q : ℕ} {hq : 0 < q} (z : PalloVec (p + q))
    (hz : z.1 ⟨p, by omega⟩ = p) :
    IsPalloVec (fun j : Fin q ↦ min (z.1 ⟨p + j.1, by omega⟩) j.1) := by
  refine ⟨fun j ↦ min_le_right _ _, fun j₁ j₂ h21 hlj ↦ ?_⟩
  dsimp only at hlj ⊢
  rcases val_over_split_eq_or_lt (hq := hq) z hz j₁ with heq | hlt
  · rw [show min (z.1 ⟨p + j₁.1, by omega⟩) j₁.1 = j₁.1 by rw [heq]; omega]; omega
  · rw [min_eq_left hlt.le] at hlj ⊢; have h21_val : j₂.1 ≤ j₁.1 := h21
    have hbr := z.bracket_le (i := ⟨p + j₁.1, by omega⟩) (j := ⟨p + j₂.1, by omega⟩)
      (by change p + j₂.1 ≤ p + j₁.1; omega)
      (by change p + j₁.1 - z.1 ⟨p + j₁.1, by omega⟩ ≤ p + j₂.1; omega)
    dsimp only at hbr; rw [min_eq_left (by omega : z.1 ⟨p + j₂.1, by omega⟩ ≤ j₂.1)]; omega

/-- Suffix projection `overRight z hz : PalloVec q` extracted from `z` fixing index `p`. -/
def overRight {p q : ℕ} {hq : 0 < q} (z : PalloVec (p + q))
    (hz : z.1 ⟨p, by omega⟩ = p) : PalloVec q :=
  mk (fun j ↦ min (z.1 ⟨p + j.1, by omega⟩) j.1) (isPalloVec_overRight (hq := hq) z hz)

@[simp, grind =] theorem val_overRight {p q : ℕ} {hq : 0 < q} (z : PalloVec (p + q))
    (hz : z.1 ⟨p, by omega⟩ = p) (j : Fin q) :
    (overRight (hq := hq) z hz).1 j = min (z.1 ⟨p + j.1, by omega⟩) j.1 := rfl

/-- Reconstruction `over (overLeft z) (overRight z hz) = z` for any `z` fixing index `p`. -/
theorem over_overLeft_overRight {p q : ℕ} {hq : 0 < q} (z : PalloVec (p + q))
    (hz : z.1 ⟨p, by omega⟩ = p) : over (overLeft z) (overRight (hq := hq) z hz) = z := by
  ext idx; by_cases hlt : idx.1 < p
  · rw [val_over_of_lt _ _ hlt, val_overLeft]
  · let j : Fin q := ⟨idx.1 - p, by omega⟩
    rw [show idx = ⟨p + j.1, by omega⟩ from Fin.ext (by dsimp only [j]; omega),
      val_over_right, val_overRight]
    rcases val_over_split_eq_or_lt (hq := hq) z hz j with heq | hltj
    · rw [show min (z.1 ⟨p + j.1, by omega⟩) j.1 = j.1 by rw [heq]; omega, ite_eq_left rfl, heq]
    · rw [min_eq_left hltj.le, ite_eq_right hltj.ne]

@[simp] theorem overLeft_over {p q : ℕ} (u : PalloVec p) (v : PalloVec q) :
    overLeft (over u v) = u := ext fun i ↦ val_over_left u v i

@[simp] theorem overRight_over {p q : ℕ} (hq : 0 < q) (u : PalloVec p) (v : PalloVec q) :
    overRight (hq := hq) (over u v) (val_over_split hq u v) = v := by
  ext j; rw [val_overRight, val_over_right]; split_ifs with hv
  · rw [hv]; omega
  · exact min_eq_left (v.le_index j)

/-- Every upper bound `z ≥ over u v` (with `0 < q`) fixes index `p`. -/
theorem val_split_of_over_le {p q : ℕ} (hq : 0 < q) {u : PalloVec p} {v : PalloVec q}
    {z : PalloVec (p + q)} (hz : over u v ≤ z) : z.1 ⟨p, by omega⟩ = p :=
  le_antisymm (z.le_index ⟨p, by omega⟩) (by simpa [val_over_split hq u v] using hz ⟨p, by omega⟩)

/-- **Björner–Wachs interval factorization on Pallo bracket vectors**: for `0 < q`, the principal
upper filter `Set.Ici (PalloVec.over u v)` is order-isomorphic to `Set.Ici u × Set.Ici v`. -/
def IciOverOrderIso {p q : ℕ} (hq : 0 < q) (u : PalloVec p) (v : PalloVec q) :
    Set.Ici (over u v) ≃o Set.Ici u × Set.Ici v where
  toFun z :=
    let hz := val_split_of_over_le hq z.2
    have hle : over u v ≤ over (overLeft z.1) (overRight (hq := hq) z.1 hz) := by
      rw [over_overLeft_overRight]; exact z.2
    (⟨overLeft z.1, (over_le_over_iff.mp hle).1⟩,
      ⟨overRight (hq := hq) z.1 hz, (over_le_over_iff.mp hle).2⟩)
  invFun xy := ⟨over xy.1.1 xy.2.1, over_le_over_iff.mpr ⟨xy.1.2, xy.2.2⟩⟩
  left_inv z := Subtype.ext (over_overLeft_overRight (hq := hq) z.1 (val_split_of_over_le hq z.2))
  right_inv xy := Prod.ext (Subtype.ext (overLeft_over xy.1.1 xy.2.1))
    (Subtype.ext (overRight_over hq xy.1.1 xy.2.1))
  map_rel_iff' {z₁ z₂} := by
    have h₁ := over_overLeft_overRight (hq := hq) z₁.1 (val_split_of_over_le hq z₁.2)
    have h₂ := over_overLeft_overRight (hq := hq) z₂.1 (val_split_of_over_le hq z₂.2)
    change (overLeft z₁.1 ≤ overLeft z₂.1 ∧
        overRight (hq := hq) z₁.1 (val_split_of_over_le hq z₁.2) ≤
          overRight (hq := hq) z₂.1 (val_split_of_over_le hq z₂.2)) ↔ z₁.1 ≤ z₂.1
    rw [← over_le_over_iff, h₁, h₂]

@[simp] theorem IciOverOrderIso_symm_apply {p q : ℕ} (hq : 0 < q) (u : PalloVec p) (v : PalloVec q)
    (xy : Set.Ici u × Set.Ici v) : (IciOverOrderIso hq u v).symm xy =
      ⟨over xy.1.1 xy.2.1, over_le_over_iff.mpr ⟨xy.1.2, xy.2.2⟩⟩ := rfl

/-- Closed-interval form of the Björner–Wachs factorization: for `0 < q`,
`Set.Icc (PalloVec.over u v) ⊤ ≃o Set.Icc u ⊤ × Set.Icc v ⊤`. -/
def IccOverTopOrderIso {p q : ℕ} (hq : 0 < q) (u : PalloVec p) (v : PalloVec q) :
    Set.Icc (over u v) ⊤ ≃o Set.Icc u ⊤ × Set.Icc v ⊤ where
  toFun z := let r := IciOverOrderIso hq u v ⟨z.1, z.2.1⟩
    (⟨r.1.1, r.1.2, le_top⟩, ⟨r.2.1, r.2.2, le_top⟩)
  invFun xy := ⟨over xy.1.1 xy.2.1, over_le_over_iff.mpr ⟨xy.1.2.1, xy.2.2.1⟩, le_top⟩
  left_inv z := Subtype.ext (over_overLeft_overRight (hq := hq) z.1 (val_split_of_over_le hq z.2.1))
  right_inv xy := Prod.ext (Subtype.ext (overLeft_over xy.1.1 xy.2.1))
    (Subtype.ext (overRight_over hq xy.1.1 xy.2.1))
  map_rel_iff' {z₁ z₂} :=
    (IciOverOrderIso hq u v).map_rel_iff' (a := ⟨z₁.1, z₁.2.1⟩) (b := ⟨z₂.1, z₂.2.1⟩)

@[simp] theorem IccOverTopOrderIso_symm_apply {p q : ℕ} (hq : 0 < q) (u : PalloVec p)
    (v : PalloVec q) (xy : Set.Icc u ⊤ × Set.Icc v ⊤) : (IccOverTopOrderIso hq u v).symm xy =
      ⟨over xy.1.1 xy.2.1, over_le_over_iff.mpr ⟨xy.1.2.1, xy.2.2.1⟩, le_top⟩ := rfl

/-- Multiplicativity of the upper Möbius function under `PalloVec.over` for all lengths `p, q`. -/
theorem mu_over_top {p q : ℕ} (u : PalloVec p) (v : PalloVec q) :
    IncidenceAlgebra.mu ℤ (over u v) ⊤ =
      IncidenceAlgebra.mu ℤ u ⊤ * IncidenceAlgebra.mu ℤ v ⊤ := by
  by_cases hq : 0 < q
  · let e := IciOverOrderIso hq u v
    let x₀ : Set.Ici (over u v) := ⟨over u v, Set.mem_Ici.mpr le_rfl⟩
    let x₁ : Set.Ici (over u v) := ⟨⊤, Set.mem_Ici.mpr le_top⟩
    let u₀ : Set.Ici u := ⟨u, Set.mem_Ici.mpr le_rfl⟩
    let u₁ : Set.Ici u := ⟨⊤, Set.mem_Ici.mpr le_top⟩
    let v₀ : Set.Ici v := ⟨v, Set.mem_Ici.mpr le_rfl⟩
    let v₁ : Set.Ici v := ⟨⊤, Set.mem_Ici.mpr le_top⟩
    have hbot : e x₀ = (u₀, v₀) := e.symm.injective (by rw [OrderIso.symm_apply_apply]; rfl)
    have htop : e x₁ = (u₁, v₁) := e.symm.injective (by
      rw [OrderIso.symm_apply_apply]; exact Subtype.ext (over_top_top p q).symm)
    calc
      IncidenceAlgebra.mu ℤ (over u v) ⊤
        = IncidenceAlgebra.mu ℤ (e x₀) (e x₁) := by
          rw [OrderIso.mu_map, IncidenceAlgebra.mu_subtype_Ici]
      _ = IncidenceAlgebra.mu ℤ (u₀, v₀) (u₁, v₁) := by rw [hbot, htop]
      _ = IncidenceAlgebra.mu ℤ u₀ u₁ * IncidenceAlgebra.mu ℤ v₀ v₁ := by
          rw [← IncidenceAlgebra.mu_prod_mu]; rfl
      _ = IncidenceAlgebra.mu ℤ u ⊤ * IncidenceAlgebra.mu ℤ v ⊤ := by
          rw [IncidenceAlgebra.mu_subtype_Ici, IncidenceAlgebra.mu_subtype_Ici]
  · obtain rfl : q = 0 := by omega
    obtain rfl : v = ⊤ := Subsingleton.elim v ⊤
    have hov : over u (⊤ : PalloVec 0) = cast (Nat.add_zero p).symm u := by
      ext i; rw [val_over_of_lt _ _ i.2, val_cast_apply]; rfl
    rw [hov, IncidenceAlgebra.mu_self, mul_one, ← OrderIso.mu_map (cast (Nat.add_zero p)),
      OrderIso.map_top, cast_trans, cast_refl]

end PalloVec

namespace BinaryTree

open PaperLib.BinaryTree

/-- Pallo's bracket vector intertwines Loday's over-grafting `BinaryTree.over` with
`PalloVec.over`. -/
theorem toPalloVec_over (t₁ t₂ : BinaryTree Unit) :
    PalloVec.cast (numNodes_over t₁ t₂) (toPalloVec (t₁.over t₂)) =
      PalloVec.over (toPalloVec t₁) (toPalloVec t₂) := by
  induction t₂ using BinaryTree.unitRecOn with
  | base => ext idx; rw [PalloVec.val_cast_apply, PalloVec.val_over_of_lt _ _ idx.2]; rfl
  | ind l r ihl _ =>
    ext idx; rw [PalloVec.val_cast_apply]
    let idx₀ : Fin ((t₁.over l) △ r).numNodes := idx.cast (numNodes_over t₁ (l △ r)).symm
    change (toPalloVec ((t₁.over l) △ r)).1 idx₀ =
      (PalloVec.over (toPalloVec t₁) (toPalloVec (l △ r))).1 idx
    have hidx_bound : idx.1 < t₁.numNodes + (l.numNodes + r.numNodes + 1) := idx.2
    by_cases h1 : idx.1 < t₁.numNodes
    · rw [PalloVec.val_over_of_lt _ _ h1, toPalloVec_node_apply_lt (t₁.over l) r (by
        change idx.1 < (t₁.over l).numNodes; rw [numNodes_over]; omega)]
      have hih := congrArg (fun w : PalloVec (t₁.numNodes + l.numNodes) ↦
        w.1 ⟨idx.1, by omega⟩) ihl
      rw [PalloVec.val_cast_apply,
        PalloVec.val_over_of_lt _ _ (by change idx.1 < t₁.numNodes; exact h1)] at hih
      simpa [Fin.cast, idx₀] using hih
    · by_cases h2 : idx.1 < t₁.numNodes + l.numNodes
      · rw [toPalloVec_node_apply_lt (t₁.over l) r (by
            change idx.1 < (t₁.over l).numNodes; rw [numNodes_over]; exact h2),
          PalloVec.val_over_of_ge _ _ (by omega)]
        have hih := congrArg (fun w : PalloVec (t₁.numNodes + l.numNodes) ↦
          w.1 ⟨idx.1, h2⟩) ihl
        rw [PalloVec.val_cast_apply,
          PalloVec.val_over_of_ge _ _ (by change t₁.numNodes ≤ idx.1; omega)] at hih
        rw [toPalloVec_node_apply_lt l r (by dsimp only; omega)]; simpa [Fin.cast, idx₀] using hih
      · by_cases h3 : idx.1 = t₁.numNodes + l.numNodes
        · rw [toPalloVec_node_apply_eq (t₁.over l) r (by
              change idx.1 = (t₁.over l).numNodes; rw [numNodes_over]; exact h3),
            numNodes_over, PalloVec.val_over_of_ge _ _ (by omega),
            toPalloVec_node_apply_eq l r (by dsimp only; omega), ite_eq_left (by omega)]; omega
        · rw [toPalloVec_node_apply_gt (t₁.over l) r (by
              change (t₁.over l).numNodes + 1 ≤ idx.1; rw [numNodes_over]; omega),
            PalloVec.val_over_of_ge _ _ (by omega),
            toPalloVec_node_apply_gt l r (by dsimp only; omega)]
          have hlt_r : (toPalloVec r).1 ⟨idx.1 - t₁.numNodes - (l.numNodes + 1), by omega⟩ <
              idx.1 - t₁.numNodes := by
            have := (toPalloVec r).le_index ⟨idx.1 - t₁.numNodes - (l.numNodes + 1), by omega⟩
            dsimp only at this; omega
          rw [ite_eq_right hlt_r.ne]
          exact congrArg (toPalloVec r).1 (Fin.ext (by
            change idx.1 - ((t₁.over l).numNodes + 1) = idx.1 - t₁.numNodes - (l.numNodes + 1)
            rw [numNodes_over]; omega))

/-- **Björner–Wachs interval factorization on planar binary trees**: for `0 < q`, the lower Tamari
interval `[L_{p+q}, t₁ / t₂]` in `(treesOfNumNodesEq (p + q))ᵒᵈ` is order-isomorphic to the product
interval `[L_p, t₁] × [L_q, t₂]`. -/
def tamariIntervalOverOrderIso {p q : ℕ} (hq : 0 < q)
    (t₁ : treesOfNumNodesEq p) (t₂ : treesOfNumNodesEq q) :
    Set.Icc
        (toDual (⟨leftComb (p + q),
          mem_treesOfNumNodesEq.mpr (numNodes_leftComb _)⟩ : treesOfNumNodesEq (p + q)))
        (toDual (⟨t₁.1.over t₂.1, mem_treesOfNumNodesEq.mpr (by
          rw [numNodes_over, mem_treesOfNumNodesEq.mp t₁.2,
            mem_treesOfNumNodesEq.mp t₂.2])⟩ : treesOfNumNodesEq (p + q))) ≃o
      Set.Icc
          (toDual (⟨leftComb p,
            mem_treesOfNumNodesEq.mpr (numNodes_leftComb _)⟩ : treesOfNumNodesEq p))
          (toDual t₁) ×
        Set.Icc
          (toDual (⟨leftComb q,
            mem_treesOfNumNodesEq.mpr (numNodes_leftComb _)⟩ : treesOfNumNodesEq q))
          (toDual t₂) := by
  let t₁₂ : treesOfNumNodesEq (p + q) := ⟨t₁.1.over t₂.1, mem_treesOfNumNodesEq.mpr (by
    rw [numNodes_over, mem_treesOfNumNodesEq.mp t₁.2, mem_treesOfNumNodesEq.mp t₂.2])⟩
  have h12 : treesOrderIsoPalloVec (p + q) t₁₂ =
      PalloVec.over (treesOrderIsoPalloVec p t₁) (treesOrderIsoPalloVec q t₂) := by
    rcases t₁ with ⟨a₁, ha₁⟩; rcases t₂ with ⟨a₂, ha₂⟩
    obtain rfl : a₁.numNodes = p := mem_treesOfNumNodesEq.mp ha₁
    obtain rfl : a₂.numNodes = q := mem_treesOfNumNodesEq.mp ha₂
    simpa [t₁₂, treesOrderIsoPalloVec_apply, treesEquivPalloVec_apply] using toPalloVec_over a₁ a₂
  rw [leftComb_eq_top_treesOfNumNodesEq, leftComb_eq_top_treesOfNumNodesEq,
    leftComb_eq_top_treesOfNumNodesEq]
  let iccDual {α : Type} [PartialOrder α] [OrderTop α] (a : α) :
      Set.Icc (toDual (⊤ : α)) (toDual a) ≃o (Set.Ici a)ᵒᵈ :=
    ⟨⟨fun x ↦ toDual ⟨ofDual x.1, x.2.2⟩,
      fun y ↦ ⟨toDual (ofDual y).1, toDual_le_toDual.mpr le_top, (ofDual y).2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  let isoIci {α β : Type} [PartialOrder α] [PartialOrder β] (e : α ≃o β) (a : α) :
      Set.Ici a ≃o Set.Ici (e a) :=
    ⟨⟨fun x ↦ ⟨e x.1, e.monotone x.2⟩, fun y ↦ ⟨e.symm y.1, by simpa using e.symm.monotone y.2⟩,
      fun x ↦ Subtype.ext (e.symm_apply_apply x.1), fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩,
      e.le_iff_le⟩
  let prodDual (α β : Type) [Preorder α] [Preorder β] : (α × β)ᵒᵈ ≃o αᵒᵈ × βᵒᵈ :=
    ⟨⟨fun x ↦ (toDual (ofDual x).1, toDual (ofDual x).2),
      fun y ↦ toDual (ofDual y.1, ofDual y.2), fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  let prodIso {α₁ β₁ α₂ β₂ : Type} [Preorder α₁] [Preorder β₁] [Preorder α₂] [Preorder β₂]
      (e₁ : α₁ ≃o β₁) (e₂ : α₂ ≃o β₂) : α₁ × α₂ ≃o β₁ × β₂ :=
    ⟨e₁.toEquiv.prodCongr e₂.toEquiv, by simp [Prod.le_def]⟩
  exact (iccDual t₁₂).trans <|
    ((isoIci (treesOrderIsoPalloVec (p + q)) t₁₂).trans
      ((Set.orderIsoOfEq _ _ (by rw [h12])).trans
        (PalloVec.IciOverOrderIso hq (treesOrderIsoPalloVec p t₁)
          (treesOrderIsoPalloVec q t₂)))).dual.trans <|
    (prodDual _ _).trans <|
      prodIso
        ((isoIci (treesOrderIsoPalloVec p) t₁).dual.symm.trans (iccDual t₁).symm)
        ((isoIci (treesOrderIsoPalloVec q) t₂).dual.symm.trans (iccDual t₂).symm)

/-- **Multiplicativity of the Tamari Möbius function under `over`**: for all planar binary trees
`t₁, t₂`, `tamariMu (t₁.over t₂) = tamariMu t₁ * tamariMu t₂`. -/
theorem tamariMu_over (t₁ t₂ : BinaryTree Unit) :
    tamariMu (t₁.over t₂) = tamariMu t₁ * tamariMu t₂ := by
  rw [tamariMu_eq_palloMu, tamariMu_eq_palloMu, tamariMu_eq_palloMu,
    ← OrderIso.mu_map (PalloVec.cast (numNodes_over t₁ t₂)), OrderIso.map_top, toPalloVec_over,
    PalloVec.mu_over_top]

end BinaryTree

/-! ### Coatoms of `PalloVec`, vanishing on over-primes, and right-comb evaluation -/

namespace PalloVec

open PaperLib.PalloVec

/-- Any vector whose entries lie in `{0, i}` at every index `i` is a Pallo bracket vector. -/
theorem isPalloVec_of_zero_or_self {n : ℕ} {f : Fin n → ℕ}
    (hf : ∀ i : Fin n, f i = 0 ∨ f i = i.1) : IsPalloVec f := by
  refine ⟨fun i ↦ by rcases hf i with h0 | hi <;> omega, fun i j hji hlj ↦ ?_⟩
  have hji_val : j.1 ≤ i.1 := hji
  rcases hf i with h0 | hi
  · obtain rfl : i = j := Fin.ext (by omega); exact le_rfl
  · rw [hi, Nat.sub_self]; exact Nat.zero_le _

/-- Embedding `v ↦ (0, v₀, …, v_{n-1}) : PalloVec n → PalloVec (n + 1)` corresponding to
`t ↦ corolla.under t = .nil △ t`. -/
def underCorolla {n : ℕ} (v : PalloVec n) : PalloVec (n + 1) :=
  cast (Nat.add_comm 1 n) (igraft (⊥ : PalloVec 0) v)

@[grind =] theorem val_underCorolla_zero {n : ℕ} (v : PalloVec n) :
    (underCorolla v).1 0 = 0 := val_zero (underCorolla v)

@[simp, grind =] theorem val_underCorolla_succ {n : ℕ} (v : PalloVec n) (j : Fin n) :
    (underCorolla v).1 j.succ = v.1 j := by
  rw [underCorolla, val_cast_apply]
  simpa [Fin.cast, Nat.add_comm] using val_igraft_right (⊥ : PalloVec 0) v j

@[simp] theorem underCorolla_bot (n : ℕ) : underCorolla (⊥ : PalloVec n) = ⊥ := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp

theorem underCorolla_injective {n : ℕ} : Function.Injective (underCorolla (n := n)) :=
  fun _ _ huv ↦ ext fun j ↦ by simpa using congrArg (fun w : PalloVec (n + 1) ↦ w.1 j.succ) huv

@[simp] theorem underCorolla_eq_bot_iff {n : ℕ} {v : PalloVec n} : underCorolla v = ⊥ ↔ v = ⊥ := by
  rw [← underCorolla_bot n, underCorolla_injective.eq_iff]

/-- Every positive coordinate of `underCorolla v` is strictly below its index. -/
theorem val_underCorolla_lt {n : ℕ} (v : PalloVec n) {i : Fin (n + 1)} (hi : 0 < i.1) :
    (underCorolla v).1 i < i.1 := by
  obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_val_ne (by omega : i.1 ≠ 0))
  rw [val_underCorolla_succ]; have := v.le_index j; simp; omega

/-- A Pallo vector `x : PalloVec (n + 1)` lies in the range of `underCorolla` if and only if
it has no positive fixed points (`∀ i > 0, x i < i`). -/
theorem exists_underCorolla_iff {n : ℕ} {x : PalloVec (n + 1)} :
    (∃ v : PalloVec n, x = underCorolla v) ↔ ∀ i : Fin (n + 1), 0 < i.1 → x.1 i < i.1 := by
  refine ⟨by rintro ⟨v, rfl⟩ i hi; exact val_underCorolla_lt v hi, fun hlt ↦ ?_⟩
  have hroot : splitRoot x = 0 := by
    by_contra hne
    have hpos : 0 < (splitRoot x).1 := Nat.pos_of_ne_zero (fun h0 ↦ hne (Fin.ext h0))
    have := val_splitRoot_self x; have := hlt (splitRoot x) hpos; omega
  have hrval : (splitRoot x).1 = 0 := congrArg Fin.val hroot
  refine ⟨PaperLib.PalloVec.cast (by simp [hrval]) (splitRight x), ext fun idx ↦ ?_⟩
  have hinv := congrArg (fun w : PalloVec (n + 1) ↦ w.1 idx) (splitRight_inv x)
  rw [← hinv, underCorolla, val_cast_apply, val_cast_apply]
  by_cases h0 : idx.1 = 0
  · rw [show idx.cast (DyckAreaVec.graft_length_eq n (splitRoot x)).symm =
        ⟨(splitRoot x).1, by omega⟩ from Fin.ext (by change idx.1 = (splitRoot x).1; omega),
      val_igraft_root,
      show idx.cast (Nat.add_comm 1 n).symm = ⟨0, by omega⟩ from
        Fin.ext (by change idx.1 = 0; exact h0), val_igraft_root, hrval]
  · rw [val_igraft_of_gt _ _ (by change (splitRoot x).1 + 1 ≤ idx.1; omega),
      val_igraft_of_gt _ _ (by change 0 + 1 ≤ idx.1; omega), val_cast_apply]
    exact congrArg (splitRight x).1 (Fin.ext (by
      change idx.1 - ((splitRoot x).1 + 1) = idx.1 - 1; omega))

/-- Coatom of `PalloVec (n + 1)` at positive index `k.succ`: agrees with `⊤` except `0` at
`k.succ`. -/
def coatom {n : ℕ} (k : Fin n) : PalloVec (n + 1) :=
  mk (fun i ↦ if i = k.succ then 0 else i.1)
    (isPalloVec_of_zero_or_self fun i ↦ by split_ifs <;> simp)

@[simp, grind =] theorem val_coatom {n : ℕ} (k : Fin n) (i : Fin (n + 1)) :
    (coatom k).1 i = if i = k.succ then 0 else i.1 := rfl

/-- Every `PalloVec.coatom k` lies strictly below `⊤`. -/
theorem coatom_lt_top {n : ℕ} (k : Fin n) : coatom k < ⊤ :=
  lt_iff.mpr ⟨fun i ↦ (coatom k).le_index i, k.succ, by simp⟩

/-- Every element `x < ⊤` of `PalloVec (n + 1)` vanishes at its smallest non-fixed coordinate
`k.succ` and therefore lies below `coatom k`. -/
theorem exists_coatom_ge_of_lt_top {n : ℕ} {x : PalloVec (n + 1)} (hx : x < ⊤) :
    ∃ k : Fin n, x.1 k.succ = 0 ∧ x ≤ coatom k := by
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ x.1 i < i.1
  have hS : S.Nonempty := by
    obtain ⟨_, i, hi⟩ := lt_iff.mp hx; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let m := S.min' hS
  have hm_lt : x.1 m < m.1 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hm_pos : 0 < m.1 := by omega
  obtain ⟨k, hmk⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_val_ne (by omega : m.1 ≠ 0))
  let prev : Fin (n + 1) := ⟨m.1 - 1, by omega⟩
  have hprev_eq : x.1 prev = prev.1 := by
    have hle := x.le_index prev
    have hnot : ¬ x.1 prev < prev.1 := fun hlt ↦ by
      have hmin := Finset.min'_le S prev (Finset.mem_filter.mpr ⟨Finset.mem_univ prev, hlt⟩)
      change m.1 ≤ m.1 - 1 at hmin; omega
    omega
  have hxm_zero : x.1 m = 0 := by
    by_contra hne
    have hbr := x.bracket_le (i := m) (j := prev) (by change m.1 - 1 ≤ m.1; omega)
      (by change m.1 - x.1 m ≤ m.1 - 1; omega)
    rw [hprev_eq, Nat.sub_self] at hbr; omega
  refine ⟨k, hmk ▸ hxm_zero, fun i ↦ ?_⟩
  rw [val_coatom]; split_ifs with hik
  · rw [hik, ← hmk, hxm_zero]
  · exact x.le_index i

/-- **Vanishing of the Tamari Möbius function on non-comb over-prime Pallo vectors**: for every
`v ≠ ⊥` in `PalloVec n`, `IncidenceAlgebra.mu ℤ (underCorolla v) ⊤ = 0`. -/
theorem mu_underCorolla_top_eq_zero {n : ℕ} {v : PalloVec n} (hv : v ≠ ⊥) :
    IncidenceAlgebra.mu ℤ (underCorolla v) ⊤ = 0 := by
  let w := underCorolla v
  let a : PalloVec (n + 1) := mk (fun i ↦ if w.1 i = 0 then 0 else i.1)
    (isPalloVec_of_zero_or_self fun i ↦ by split_ifs <;> simp)
  have hw_lt_a : w < a := by
    have ⟨j, hj⟩ : ∃ j : Fin n, v.1 j ≠ 0 := by by_contra h; push Not at h; exact hv (ext h)
    refine lt_iff.mpr ⟨fun i ↦ ?_, j.succ, ?_⟩
    · change w.1 i ≤ if w.1 i = 0 then 0 else i.1
      split_ifs with h0
      · omega
      · exact w.le_index i
    · change w.1 j.succ < if w.1 j.succ = 0 then 0 else j.succ.1
      have hwj : w.1 j.succ = v.1 j := val_underCorolla_succ v j
      rw [ite_eq_right (by rw [hwj]; exact hj)]; have := v.le_index j; simp [hwj]; omega
  have hsum := IncidenceAlgebra.sum_Icc_filter_sup_eq_mu_of_lt_inf (𝕜 := ℤ)
    (u := w) (y := (⊤ : PalloVec (n + 1))) (t := a) (v := ⊤) (by simpa [top_inf_eq] using hw_lt_a)
  have hfilter : (Finset.Icc w (⊤ : PalloVec (n + 1))).filter (fun x ↦ x ⊔ a = ⊤) = {⊤} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc, le_top, and_true, Finset.mem_singleton]
    refine ⟨fun ⟨hwx, hsup⟩ ↦ ?_, fun hx ↦ by subst hx; exact ⟨le_top, top_sup_eq _⟩⟩
    by_contra hxne
    obtain ⟨k, hxk, hxc⟩ := exists_coatom_ge_of_lt_top (lt_of_le_of_ne le_top hxne)
    have hwk : w.1 k.succ = 0 := Nat.eq_zero_of_le_zero (hxk ▸ hwx k.succ)
    have hac : a ≤ coatom k := fun i ↦ by
      rw [val_coatom]; split_ifs with hik
      · rw [hik]; change (if w.1 k.succ = 0 then 0 else k.succ.1) ≤ 0; simp [hwk]
      · exact a.le_index i
    exact (lt_of_le_of_lt (sup_le hxc hac) (coatom_lt_top k)).ne hsup
  rwa [hfilter, Finset.sum_singleton] at hsum

private lemma sum_val_last_eq_zero_mu_top {m : ℕ} (hm : 2 ≤ m) :
    ∑ x ∈ Finset.univ.filter (fun x : PalloVec (m + 1) ↦ x.1 ⟨m, Nat.lt_succ_self m⟩ = 0),
      IncidenceAlgebra.mu ℤ x ⊤ = 0 := by
  let a : PalloVec (m + 1) := mk (fun i ↦ if i.1 = m then m else 0)
    (isPalloVec_of_zero_or_self fun i ↦ by split_ifs with h <;> simp [h])
  have ha_lt_top : a < ⊤ := lt_iff.mpr ⟨fun i ↦ a.le_index i, ⟨1, by omega⟩, by
    change (if (1 : ℕ) = m then m else 0) < 1; rw [ite_eq_right (by omega)]; omega⟩
  have hsum := IncidenceAlgebra.sum_Icc_filter_inf_eq_mu_of_sup_lt (𝕜 := ℤ)
    (u := (⊥ : PalloVec (m + 1))) (y := ⊥) (t := a) (v := ⊤) (by simpa [bot_sup_eq] using ha_lt_top)
  have hfilter : (Finset.Icc (⊥ : PalloVec (m + 1)) ⊤).filter (fun x ↦ x ⊓ a = ⊥) =
      Finset.univ.filter (fun x : PalloVec (m + 1) ↦ x.1 ⟨m, Nat.lt_succ_self m⟩ = 0) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc, bot_le, le_top, and_self, Finset.mem_univ,
      true_and]
    refine ⟨fun h ↦ ?_, fun h ↦ ext fun i ↦ ?_⟩
    · have hm_eq := congrArg (fun w : PalloVec (m + 1) ↦ w.1 ⟨m, Nat.lt_succ_self m⟩) h
      rw [val_inf, val_bot] at hm_eq
      change min (x.1 ⟨m, Nat.lt_succ_self m⟩) (if m = m then m else 0) = 0 at hm_eq
      rwa [ite_eq_left rfl, min_eq_left (x.le_index ⟨m, Nat.lt_succ_self m⟩)] at hm_eq
    · rw [val_inf, val_bot]; change min (x.1 i) (if i.1 = m then m else 0) = 0
      split_ifs with him
      · rw [show i = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext him, h]; simp
      · simp
  rwa [hfilter] at hsum

private lemma mu_bot_top_two : IncidenceAlgebra.mu ℤ (⊥ : PalloVec 2) ⊤ = -1 := by
  have hne : (⊥ : PalloVec 2) ≠ ⊤ := bot_ne_top
  rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hne]
  have hIco : Finset.Ico (⊥ : PalloVec 2) ⊤ = {⊥} := by
    ext x; simp only [Finset.mem_Ico, bot_le, true_and, Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun h ↦ by subst h; exact bot_lt_top⟩
    have huniv : (Finset.univ : Finset (PalloVec 2)) = {⊥, ⊤} := by
      symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, card_eq_catalan, catalan_two, Finset.card_pair hne]
    have hmem : x ∈ ({⊥, ⊤} : Finset (PalloVec 2)) := huniv ▸ Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; exact hmem.resolve_right hx.ne
  rw [hIco, Finset.sum_singleton, IncidenceAlgebra.mu_self]

private lemma sum_no_pos_fixed_mu_top (n : ℕ) :
    ∑ u ∈ Finset.univ.filter (fun u : PalloVec (n + 1) ↦
        ∀ i : Fin (n + 1), 0 < i.1 → u.1 i < i.1),
      IncidenceAlgebra.mu ℤ u ⊤ = IncidenceAlgebra.mu ℤ (⊥ : PalloVec (n + 1)) ⊤ := by
  refine Finset.sum_eq_single (⊥ : PalloVec (n + 1)) (fun u hu hune ↦ ?_) (fun hnot ↦ ?_)
  · obtain ⟨v, rfl⟩ := exists_underCorolla_iff.mpr (Finset.mem_filter.mp hu).2
    exact mu_underCorolla_top_eq_zero (fun hv ↦ hune (underCorolla_eq_bot_iff.mpr hv))
  · exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by simpa using hi⟩)).elim

private lemma sum_over_fiber_eq_mul {n p q : ℕ} (hpq : p + (q + 1) = n + 1) (hq : 1 ≤ q) :
    ∑ x ∈ Finset.univ.filter (fun x : PalloVec (n + 1) ↦
        x.1 ⟨n, Nat.lt_succ_self n⟩ = 0 ∧ x.1 ⟨p, by omega⟩ = p ∧
        ∀ i : Fin (n + 1), 0 < i.1 → i.1 < p → x.1 i < i.1),
      IncidenceAlgebra.mu ℤ x ⊤ =
      (∑ u ∈ Finset.univ.filter (fun u : PalloVec p ↦ ∀ i : Fin p, 0 < i.1 → u.1 i < i.1),
        IncidenceAlgebra.mu ℤ u ⊤) *
      (∑ v ∈ Finset.univ.filter (fun v : PalloVec (q + 1) ↦ v.1 ⟨q, Nat.lt_succ_self q⟩ = 0),
        IncidenceAlgebra.mu ℤ v ⊤) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']; symm
  refine Finset.sum_bij (fun uv _ ↦ cast hpq (over uv.1 uv.2)) (fun uv huv ↦ ?_)
    (fun _ _ _ _ heq ↦ let ⟨h1, h2⟩ := over_inj.mp ((cast hpq).injective heq); Prod.ext h1 h2)
    (fun x hx ↦ ?_) (fun _ _ ↦ by rw [← OrderIso.mu_map (cast hpq).symm]; simp [mu_over_top])
  · obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, fun i hi hip ↦ ?_⟩
    · rw [val_cast_apply,
        show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).cast hpq.symm =
          ⟨p + (⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)).1, by omega⟩ from
          Fin.ext (by change n = p + q; omega),
        val_over_right, (Finset.mem_filter.mp hv).2, ite_eq_right (by change 0 ≠ q; omega)]
    · rw [val_cast_apply,
        show (⟨p, by omega⟩ : Fin (n + 1)).cast hpq.symm = ⟨p, by omega⟩ from Fin.ext rfl,
        val_over_split (Nat.succ_pos q)]
    · rw [val_cast_apply,
        show i.cast hpq.symm = ⟨(⟨i.1, hip⟩ : Fin p).1, by omega⟩ from Fin.ext rfl, val_over_left]
      exact (Finset.mem_filter.mp hu).2 ⟨i.1, hip⟩ hi
  · obtain ⟨hxn, hxp, hlt⟩ := (Finset.mem_filter.mp hx).2; let z := cast hpq.symm x
    have hzp : z.1 ⟨p, by omega⟩ = p := by
      rw [val_cast_apply,
        show (⟨p, by omega⟩ : Fin (p + (q + 1))).cast hpq = ⟨p, by omega⟩ from Fin.ext rfl, hxp]
    refine ⟨(overLeft z, overRight (hq := Nat.succ_pos q) z hzp),
      Finset.mem_product.mpr ⟨?_, ?_⟩, by rw [over_overLeft_overRight, cast_trans, cast_refl]⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by
        rw [val_overLeft, val_cast_apply]; exact hlt ⟨i.1, by omega⟩ hi i.2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [val_overRight, val_cast_apply,
          show (⟨p + q, by omega⟩ : Fin (p + (q + 1))).cast hpq =
            ⟨n, Nat.lt_succ_self n⟩ from Fin.ext (by change p + q = n; omega), hxn]; simp⟩

private def posFixedSet {n : ℕ} (x : PalloVec (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i ↦ 0 < i.1 ∧ x.1 i = i.1

private def firstPosFixed {n : ℕ} (x : PalloVec (n + 1)) : ℕ :=
  if h : (posFixedSet x).Nonempty then ((posFixedSet x).min' h).1 else 0

private lemma filter_firstPosFixed_eq {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n) :
    ((Finset.univ.filter (fun x : PalloVec (n + 1) ↦ x.1 ⟨n, Nat.lt_succ_self n⟩ = 0)).filter
        (fun x ↦ ¬ ∀ i : Fin (n + 1), 0 < i.1 → x.1 i < i.1)).filter
        (fun x ↦ firstPosFixed x = p) =
      Finset.univ.filter (fun x : PalloVec (n + 1) ↦
        x.1 ⟨n, Nat.lt_succ_self n⟩ = 0 ∧ x.1 ⟨p, by omega⟩ = p ∧
        ∀ i : Fin (n + 1), 0 < i.1 → i.1 < p → x.1 i < i.1) := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨hxn, hnotP⟩, hfp⟩ ↦ ?_, fun ⟨hxn, hxp, hlt⟩ ↦ ?_⟩
  · have hne : (posFixedSet x).Nonempty := by
      simp only [not_forall, not_lt] at hnotP; obtain ⟨i, hi, hge⟩ := hnotP
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, le_antisymm (x.le_index i) hge⟩⟩
    rw [firstPosFixed, dite_eq_left hne] at hfp
    have hmin_eq : (posFixedSet x).min' hne = ⟨p, by omega⟩ := Fin.ext hfp
    refine ⟨hxn, ?_, fun i hi hip ↦ ?_⟩
    · have hm := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.2; rwa [hmin_eq] at hm
    · by_contra hnotlt
      have hle := Finset.min'_le (posFixedSet x) i (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, hi, le_antisymm (x.le_index i) (not_lt.mp hnotlt)⟩)
      rw [hmin_eq] at hle; change p ≤ i.1 at hle; omega
  · let pFin : Fin (n + 1) := ⟨p, by omega⟩
    have hpMem : pFin ∈ posFixedSet x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ pFin, by change 0 < p; omega, hxp⟩
    refine ⟨⟨hxn, fun hall ↦ (hall pFin (by change 0 < p; omega)).ne hxp⟩, ?_⟩
    have hne : (posFixedSet x).Nonempty := ⟨pFin, hpMem⟩
    rw [firstPosFixed, dite_eq_left hne]
    have hle1 : ((posFixedSet x).min' hne).1 ≤ p := Finset.min'_le (posFixedSet x) pFin hpMem
    have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    by_contra hne'; exact (hlt _ hmem.1 (by omega)).ne hmem.2

private lemma firstPosFixed_mem_Ico {n : ℕ} (x : PalloVec (n + 1))
    (hxn : x.1 ⟨n, Nat.lt_succ_self n⟩ = 0)
    (hnotP : ¬ ∀ i : Fin (n + 1), 0 < i.1 → x.1 i < i.1) :
    firstPosFixed x ∈ Finset.Ico 1 n := by
  have hne : (posFixedSet x).Nonempty := by
    simp only [not_forall, not_lt] at hnotP; obtain ⟨i, hi, hge⟩ := hnotP
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, le_antisymm (x.le_index i) hge⟩⟩
  rw [Finset.mem_Ico, firstPosFixed, dite_eq_left hne]
  have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  set k := (posFixedSet x).min' hne
  refine ⟨hmem.1, ?_⟩; have hk_lt : k.1 < n + 1 := k.2
  by_contra hge
  have hkn : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by change k.1 = n; omega)
  have hfix : x.1 k = k.1 := hmem.2; rw [hkn, hxn] at hfix; have := hmem.1; omega

/-- **Exact Möbius evaluation on `PalloVec (n + 1)`**: `IncidenceAlgebra.mu ℤ ⊥ ⊤ = (-1 : ℤ) ^ n`
for all `n : ℕ`. -/
theorem mu_bot_top (n : ℕ) :
    IncidenceAlgebra.mu ℤ (⊥ : PalloVec (n + 1)) ⊤ = (-1 : ℤ) ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      rw [show (⊥ : PalloVec 1) = ⊤ from Subsingleton.elim _ _, IncidenceAlgebra.mu_self]; norm_num
    | 1 => simpa using mu_bot_top_two
    | m + 2 =>
      let n := m + 2
      have htot := sum_val_last_eq_zero_mu_top (m := n) (by omega)
      let S := Finset.univ.filter (fun x : PalloVec (n + 1) ↦ x.1 ⟨n, Nat.lt_succ_self n⟩ = 0)
      let P : PalloVec (n + 1) → Prop := fun x ↦ ∀ i : Fin (n + 1), 0 < i.1 → x.1 i < i.1
      rw [← Finset.sum_filter_add_sum_filter_not S P] at htot
      have hpart1 : ∑ x ∈ S.filter P, IncidenceAlgebra.mu ℤ x ⊤ =
          IncidenceAlgebra.mu ℤ (⊥ : PalloVec (n + 1)) ⊤ := by
        refine Finset.sum_eq_single (⊥ : PalloVec (n + 1)) (fun x hx hxne ↦ ?_) (fun hnot ↦ ?_)
        · obtain ⟨v, rfl⟩ := exists_underCorolla_iff.mpr (Finset.mem_filter.mp hx).2
          exact mu_underCorolla_top_eq_zero (fun hv ↦ hxne (underCorolla_eq_bot_iff.mpr hv))
        · exact (hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
              fun i hi ↦ by simpa using hi⟩)).elim
      have hmaps : ∀ x ∈ S.filter (fun x ↦ ¬ P x), firstPosFixed x ∈ Finset.Ico 1 n := fun x hx ↦
        firstPosFixed_mem_Ico x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          (Finset.mem_filter.mp hx).2
      have hpart2 : ∑ x ∈ S.filter (fun x ↦ ¬ P x), IncidenceAlgebra.mu ℤ x ⊤ =
          (-1 : ℤ) ^ m * (-1) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_eq_single (m + 1)]
        · rw [filter_firstPosFixed_eq (by omega) (by omega),
            sum_over_fiber_eq_mul (q := 1) (by omega) (by omega),
            sum_no_pos_fixed_mu_top m, ih m (by omega)]
          have hsingle : Finset.univ.filter (fun v : PalloVec 2 ↦ v.1 ⟨1, by omega⟩ = 0) = {⊥} := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            refine ⟨fun hv1 ↦ ext fun i ↦ ?_, fun hv ↦ by subst hv; rfl⟩
            fin_cases i
            · exact val_zero v
            · exact hv1
          rw [hsingle, Finset.sum_singleton, mu_bot_top_two]
        · intro p hp hpne; obtain ⟨hp1, hpn⟩ := Finset.mem_Ico.mp hp
          rw [filter_firstPosFixed_eq hp1 hpn,
            sum_over_fiber_eq_mul (q := n - p) (by omega) (by omega),
            sum_val_last_eq_zero_mu_top (by omega), mul_zero]
        · intro hnot; exact (hnot (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).elim
      rw [hpart1, hpart2] at htot
      have hpow : (-1 : ℤ) ^ m = (-1 : ℤ) ^ n := by
        change (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m + 2); rw [pow_add]; norm_num
      linarith

end PalloVec

namespace BinaryTree

open PaperLib.BinaryTree

/-- Pallo's bracket vector intertwines `corolla.under t` with `PalloVec.underCorolla`. -/
theorem toPalloVec_corolla_under (t : BinaryTree Unit) :
    PalloVec.cast (by simp : (corolla.under t).numNodes = t.numNodes + 1)
      (toPalloVec (corolla.under t)) = PalloVec.underCorolla (toPalloVec t) := by
  ext idx; refine Fin.cases (by simp) (fun j ↦ ?_) idx
  rw [PalloVec.val_cast_apply, PalloVec.val_underCorolla_succ]
  let idx₀ : Fin (.nil △ t).numNodes :=
    j.succ.cast (by simp : (corolla.under t).numNodes = t.numNodes + 1).symm
  change (toPalloVec (.nil △ t)).1 idx₀ = (toPalloVec t).1 j
  rw [toPalloVec_node_apply_gt .nil t (by change 0 + 1 ≤ j.1 + 1; omega)]
  exact congrArg (toPalloVec t).1 (Fin.ext (by change j.1 + 1 - 1 = j.1; omega))

/-- **Björner–Wachs evaluation on right combs**: for every `1 ≤ n`,
`tamariMu (rightComb n) = (-1 : ℤ) ^ (n - 1)`. -/
theorem tamariMu_rightComb (n : ℕ) (hn : 1 ≤ n) :
    tamariMu (rightComb n) = (-1 : ℤ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [tamariMu_eq_palloMu, ← OrderIso.mu_map (PalloVec.cast (numNodes_rightComb (m + 1))),
    OrderIso.map_top, toPalloVec_rightComb, PalloVec.mu_bot_top]; rfl

/-- **Björner–Wachs evaluation on over-prime trees**: `tamariMu (corolla.under t)` equals
`(-1 : ℤ) ^ t.numNodes` if `t` is a right comb, and `0` otherwise. -/
theorem tamariMu_corolla_under (t : BinaryTree Unit) :
    tamariMu (corolla.under t) =
      if t = rightComb t.numNodes then (-1 : ℤ) ^ t.numNodes else 0 := by
  rw [tamariMu_eq_palloMu,
    ← OrderIso.mu_map (PalloVec.cast (by simp : (corolla.under t).numNodes = t.numNodes + 1)),
    OrderIso.map_top, toPalloVec_corolla_under]
  split_ifs with ht
  · rw [toPalloVec_eq_bot_iff.mpr ht, PalloVec.underCorolla_bot, PalloVec.mu_bot_top]
  · exact PalloVec.mu_underCorolla_top_eq_zero (fun hbot ↦ ht (toPalloVec_eq_bot_iff.mp hbot))

/-- Explicit recursive evaluation of `BinaryTree.tamariMu` on root graftings `l △ r`. -/
theorem tamariMu_node (l r : BinaryTree Unit) :
    tamariMu (l △ r) =
      if r = rightComb r.numNodes then tamariMu l * (-1 : ℤ) ^ r.numNodes else 0 := by
  rw [node_eq_over_corolla_under, tamariMu_over, tamariMu_corolla_under]; split_ifs <;> simp

/-- **Zero-sum cancellation over `treesOfNumNodesEq n`**: for every `2 ≤ n`, the Tamari Möbius
values sum to `0` over all `n`-node planar binary trees. -/
theorem sum_tamariMu_treesOfNumNodesEq (n : ℕ) (hn : 2 ≤ n) :
    ∑ t : treesOfNumNodesEq n, tamariMu t.1 = 0 := by
  have : Nontrivial (PalloVec n) := PalloVec.nontrivial_of_two_le hn
  have hne : (⊥ : treesOfNumNodesEq n) ≠ ⊤ := fun h ↦
    (bot_ne_top : (⊥ : PalloVec n) ≠ ⊤) (by simpa using congrArg (treesOrderIsoPalloVec n) h)
  have hsum := IncidenceAlgebra.sum_Icc_mu_left (𝕜 := ℤ) (⊥ : treesOfNumNodesEq n) ⊤
  rw [ite_eq_right hne, Finset.Icc_bot_top] at hsum
  simpa [tamariMu_eq_mu_treesOfNumNodesEq] using hsum

/-! ### Low-rank evaluation witnesses (`n = 1, 2, 3`) -/

/-- Low-rank witness (`n = 1`): `tamariMu (rightComb 1) = 1`. -/
theorem tamariMu_rightComb_one : tamariMu (rightComb 1) = 1 := by
  simpa using tamariMu_rightComb 1 (by omega)

/-- Low-rank witness (`n = 2`): `tamariMu (rightComb 2) = -1`. -/
theorem tamariMu_rightComb_two : tamariMu (rightComb 2) = -1 := by
  simpa using tamariMu_rightComb 2 (by omega)

/-- Low-rank witness (`n = 3`): `tamariMu (rightComb 3) = 1`. -/
theorem tamariMu_rightComb_three : tamariMu (rightComb 3) = 1 := by
  simpa using tamariMu_rightComb 3 (by omega)

/-- Low-rank vanishing witness (`n = 3`): `tamariMu (corolla.under (leftComb 2)) = 0`. -/
theorem tamariMu_corolla_under_leftComb_two : tamariMu (corolla.under (leftComb 2)) = 0 := by
  rw [tamariMu_corolla_under, numNodes_leftComb, ite_eq_right (by decide)]

/-- Low-rank multiplicative witness (`n = 3`): `tamariMu (corolla △ corolla) = -1`. -/
theorem tamariMu_corolla_node_corolla : tamariMu (corolla △ corolla) = -1 := by
  rw [tamariMu_node, numNodes_corolla, ite_eq_left rightComb_one.symm, tamariMu_corolla]; norm_num

end BinaryTree
