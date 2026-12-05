module

public import PaperLib.AlgebraicGeometry.Enumerative.PfaffianDegree
public import PaperLib.Combinatorics.Enumerative.PPartition
public import PaperLib.Combinatorics.Young.SkewDecomposition
public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
public import Mathlib.Algebra.Polynomial.Reverse

import PaperLib.Combinatorics.Derangements.Excedance
import PaperLib.Combinatorics.Derangements.MajorIndex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Hom.Basic
import TauCeti.Combinatorics.Young.Corner
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.HookLength.Basic
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.Combinatorics.Young.StandardTableau.Basic
import TauCeti.Combinatorics.Young.StandardTableau.Corner
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.Combinatorics.Young.StandardTableau.Skew
import TauCeti.Combinatorics.Young.Tableau

/-!
# Standard and Skew Young Tableaux, Poset Linear Extensions, and Major-Index Symmetries

This module builds an exact enumerative and order-theoretic bridge between standard and skew
standard Young tableaux (`TauCeti.StandardYoungTableau`, `TauCeti.SkewStandardYoungTableau`) and
Stanley's poset linear extensions and major-index polynomials (`Order.LinExt`, `Order.LinExt.fin`,
`Order.linExtMajPoly`). All results are proved under standard Lean axioms.

## Main declarations

- **Poset transport**: `linExtOrderIsoCongr`, `linExtOrderDual`, `linExtMajPoly_orderIso`,
  `linExtMajPoly_orderDual_reversal`.
- **Tableau–linear-extension bijections**: `sytEquivYoungPosetLinExt`,
  `skewSytEquivSkewPosetLinExt`, `card_linExt_youngCells_eq_standardCount`,
  `card_linExt_skewCells_eq_skewStandardCount`, `sytEquivYoungPosetLinExt_botEquiv`,
  `toSemistandard_skewSytEquivSkewPosetLinExt_symm`.
- **Descents, major index & conjugation**: `sytDescentSet`, `sytAscentSet`, `sytDescentCount`,
  `sytMajorIndex`, `sytColReadingPerm`, `transposeEquiv_descentComplement`,
  `sytDescentCount_transpose`, `sytMajorIndex_transpose_add`, and skew analogues.
- **Major-index polynomials**: `linExtMajPoly_transpose`, `linExtMajPoly_transpose_reversal`,
  `linExtMajPoly_rectangle_palindromic`, `sytMajPoly`, `sytMajorIndexPoly`,
  `sytMajPoly_transpose_reversal`, `sytMajorIndexPoly_transpose_reversal`.
- **Special shapes & witnesses**: `singleRowCellsOrderIso`, `singleColCellsOrderIso`,
  `linExtMajPoly_singleRow`, `linExtMajPoly_singleCol`, `hookDiagram`, `sytHookDiagramEquivSubset`,
  `standardCount_hookDiagram`, `prod_hookLength_staircase`, `standardCount_staircase`,
  `sytMajorIndexPoly_staircase_palindromic`, and concrete positive/negative witnesses.
-/

public section

namespace Combinatorics.YoungTableauPPartInterop

open Polynomial

/-! ### Private helpers: `Polynomial.reflect`, column-reverse ranking, and casts -/

private theorem reflect_sum_X_pow {ι : Type*} (s : Finset ι) (f : ι → ℕ) (N : ℕ)
    (hf : ∀ a ∈ s, f a ≤ N) :
    (∑ a ∈ s, (Polynomial.X : Polynomial ℤ) ^ f a).reflect N =
      ∑ a ∈ s, (Polynomial.X : Polynomial ℤ) ^ (N - f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.reflect_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.reflect_add, Polynomial.reflect_monomial,
      Polynomial.revAt_le (hf a (Finset.mem_insert_self a s)),
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)), Finset.sum_insert ha]

private theorem eval_one_sum_X_pow {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ a ∈ s, (Polynomial.X : Polynomial ℤ) ^ f a).eval 1 = (s.card : ℤ) := by
  change (Polynomial.evalRingHom (1 : ℤ)) (∑ a ∈ s, Polynomial.X ^ f a) = (s.card : ℤ)
  rw [map_sum]; simp

private def colRevLt (c d : ℕ × ℕ) : Prop := c.2 < d.2 ∨ (c.2 = d.2 ∧ d.1 < c.1)

private instance instDecidableColRevLt (c d : ℕ × ℕ) : Decidable (colRevLt c d) :=
  inferInstanceAs (Decidable (c.2 < d.2 ∨ (c.2 = d.2 ∧ d.1 < c.1)))

private theorem colRevLt_trichotomy (a b : ℕ × ℕ) : a = b ∨ colRevLt a b ∨ colRevLt b a := by
  unfold colRevLt; rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
  rcases lt_trichotomy a₂ b₂ with h | rfl | h
  · exact Or.inr (Or.inl (Or.inl h))
  · rcases lt_trichotomy a₁ b₁ with h₁ | rfl | h₁
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, h₁⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inr ⟨rfl, h₁⟩))
  · exact Or.inr (Or.inr (Or.inl h))

private def colRevRank (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : ℕ :=
  (s.filter fun d ↦ colRevLt d c).card

private theorem colRevRank_lt_card {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∈ s) :
    colRevRank s c < s.card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ by
    have hmem := (Finset.mem_filter.mp (heq.symm ▸ hc)).2; unfold colRevLt at hmem; omega⟩)

private theorem colRevRank_lt_of_lt {s : Finset (ℕ × ℕ)} {c d : ℕ × ℕ}
    (hc : c ∈ s) (hcd : colRevLt c d) : colRevRank s c < colRevRank s d :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun e he ↦ by
    rw [Finset.mem_filter] at he ⊢; refine ⟨he.1, ?_⟩; unfold colRevLt at *; omega, fun heq ↦ by
    have hbad := (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨hc, hcd⟩)).2
    unfold colRevLt at hbad; omega⟩)

private noncomputable def colRevEquiv (s : Finset (ℕ × ℕ)) : ↥s ≃ Fin s.card :=
  Equiv.ofBijective (fun c : ↥s ↦ ⟨colRevRank s c.1, colRevRank_lt_card c.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ by
      have hval : colRevRank s a.1 = colRevRank s b.1 := congrArg Fin.val hab
      rcases colRevLt_trichotomy a.1 b.1 with h | h | h
      · exact Subtype.ext h
      · exact absurd (colRevRank_lt_of_lt a.2 h) (by omega)
      · exact absurd (colRevRank_lt_of_lt b.2 h) (by omega), by simp⟩)

private theorem colRevEquiv_lt_iff {s : Finset (ℕ × ℕ)} (a b : ↥s) :
    colRevEquiv s a < colRevEquiv s b ↔ colRevLt a.1 b.1 := by
  change colRevRank s a.1 < colRevRank s b.1 ↔ colRevLt a.1 b.1
  refine ⟨fun hlt ↦ ?_, colRevRank_lt_of_lt a.2⟩
  rcases colRevLt_trichotomy a.1 b.1 with h | h | h
  · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
  · exact h
  · exact absurd (lt_trans hlt (colRevRank_lt_of_lt b.2 h)) (lt_irrefl _)

private theorem colRev_lt_iff_row {s : Finset (ℕ × ℕ)} {a b : ↥s}
    (hdich : a.1.1 < b.1.1 ↔ ¬ a.1.2 < b.1.2) :
    a.1.1 < b.1.1 ↔ colRevEquiv s b < colRevEquiv s a := by
  rw [colRevEquiv_lt_iff]; unfold colRevLt
  refine ⟨fun hrow ↦ (lt_or_eq_of_le (not_lt.mp (hdich.mp hrow))).imp id (fun h ↦ ⟨h, hrow⟩), ?_⟩
  rintro (hcol | ⟨_, hrow⟩)
  · exact hdich.mpr (by omega)
  · exact hrow

private theorem colRev_lt_iff_col {s : Finset (ℕ × ℕ)} {a b : ↥s}
    (hdich : a.1.1 < b.1.1 ↔ ¬ a.1.2 < b.1.2) :
    a.1.2 < b.1.2 ↔ colRevEquiv s a < colRevEquiv s b := by
  rw [colRevEquiv_lt_iff]; unfold colRevLt
  refine ⟨Or.inl, ?_⟩
  rintro (hcol | ⟨hcol, hrow⟩)
  · exact hcol
  · have := hdich.mpr (by omega); omega

private theorem perm_cast_descentCount {m n : ℕ} (h : m = n) (σ : Equiv.Perm (Fin m)) :
    ((finCongr h).permCongr σ).descentCount = σ.descentCount := by
  subst h; rw [show (finCongr rfl).permCongr σ = σ from by ext i; rfl]

private theorem perm_cast_majorIndex {m n : ℕ} (h : m = n) (σ : Equiv.Perm (Fin m)) :
    ((finCongr h).permCongr σ).majorIndex = σ.majorIndex := by
  subst h; rw [show (finCongr rfl).permCongr σ = σ from by ext i; rfl]

private theorem linExt_ext {P : Type*} [PartialOrder P] [Fintype P]
    {π₁ π₂ : Order.LinExt P} (h : ∀ x : P, (π₁ x : ℕ) = (π₂ x : ℕ)) : π₁ = π₂ := by
  cases π₁; cases π₂; congr 1; ext x; exact h x

/-! ### Section 1: Poset Isomorphisms, Order Duality, and Linear Extension Transport -/

/-- Transporting a poset linear extension along an order isomorphism `e : P ≃o Q`. -/
def linExtOrderIsoCongr {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (e : P ≃o Q) : Order.LinExt P ≃ Order.LinExt Q where
  toFun π :=
    { toEquiv := e.symm.toEquiv.trans (π.toEquiv.trans (finCongr (Fintype.card_congr e.toEquiv)))
      strictMono' := fun _ _ hxy ↦ show (π (e.symm _) : ℕ) < (π (e.symm _) : ℕ) from
        π.strictMono (e.symm.strictMono hxy) }
  invFun σ :=
    { toEquiv := e.toEquiv.trans (σ.toEquiv.trans (finCongr (Fintype.card_congr e.toEquiv).symm))
      strictMono' := fun _ _ hxy ↦ show (σ (e _) : ℕ) < (σ (e _) : ℕ) from
        σ.strictMono (e.strictMono hxy) }
  left_inv _ := linExt_ext fun _ ↦ by simp
  right_inv _ := linExt_ext fun _ ↦ by simp

@[simp] theorem linExtOrderIsoCongr_apply_val {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (e : P ≃o Q) (π : Order.LinExt P) (q : Q) :
    (linExtOrderIsoCongr e π q : ℕ) = (π (e.symm q) : ℕ) := by rfl

@[simp] theorem linExtOrderIsoCongr_symm_apply_val {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (e : P ≃o Q) (σ : Order.LinExt Q) (p : P) :
    ((linExtOrderIsoCongr e).symm σ p : ℕ) = (σ (e p) : ℕ) := by rfl

/-- Relative permutations are invariant under transport along an order isomorphism `e : P ≃o Q`. -/
theorem relPerm_linExtOrderIsoCongr {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (e : P ≃o Q) (π σ : Order.LinExt P) :
    (linExtOrderIsoCongr e π).relPerm (linExtOrderIsoCongr e σ) =
      (finCongr (Fintype.card_congr e.toEquiv)).permCongr (π.relPerm σ) := by
  ext i; simp only [Order.LinExt.relPerm_apply, Equiv.permCongr_apply, finCongr_symm,
    finCongr_apply, Fin.val_cast]
  have hsymm : e.symm ((linExtOrderIsoCongr e σ).toEquiv.symm i) =
      σ.toEquiv.symm (Fin.cast (Fintype.card_congr e.toEquiv).symm i) := by
    apply e.injective; simp only [OrderIso.apply_symm_apply]
    change (e.symm.toEquiv.trans
      (σ.toEquiv.trans (finCongr (Fintype.card_congr e.toEquiv)))).symm i = _; simp
  change (π (e.symm ((linExtOrderIsoCongr e σ).toEquiv.symm i)) : ℕ) = _; rw [hsymm]

/-- `Order.linExtMajPoly` is invariant under poset order isomorphisms. -/
theorem linExtMajPoly_orderIso {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (e : P ≃o Q) (πP : Order.LinExt P) (πQ : Order.LinExt Q)
    (i : ℕ) : Order.linExtMajPoly πQ i = Order.linExtMajPoly πP i := by
  rw [Order.linExtMajPoly_eq πQ (linExtOrderIsoCongr e πP),
    Order.linExtMajPoly_def, Order.linExtMajPoly_def]
  refine Finset.sum_nbij' (fun σ ↦ (linExtOrderIsoCongr e).symm σ)
    (fun σ ↦ linExtOrderIsoCongr e σ) ?_ ?_ (fun _ _ ↦ Equiv.apply_symm_apply _ _)
    (fun _ _ ↦ Equiv.symm_apply_apply _ _) ?_
  · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    have hrel := relPerm_linExtOrderIsoCongr e πP ((linExtOrderIsoCongr e).symm σ)
    rw [Equiv.apply_symm_apply] at hrel; rwa [hrel, perm_cast_descentCount] at hσ
  · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rwa [relPerm_linExtOrderIsoCongr, perm_cast_descentCount]
  · intro σ _
    have hrel := relPerm_linExtOrderIsoCongr e πP ((linExtOrderIsoCongr e).symm σ)
    rw [Equiv.apply_symm_apply] at hrel; rw [hrel, perm_cast_majorIndex]

/-- Label reversal `k ↦ Fin.rev k` bijects linear extensions of `P` with those of `Pᵒᵈ`. -/
def linExtOrderDual {P : Type*} [PartialOrder P] [Fintype P] :
    Order.LinExt P ≃ Order.LinExt Pᵒᵈ where
  toFun π :=
    { toEquiv := (OrderDual.ofDual.trans π.toEquiv).trans
        (Fin.revPerm.trans (finCongr (Fintype.card_orderDual P).symm))
      strictMono' := fun x y hxy ↦
        show (Fin.rev (π (OrderDual.ofDual x)) : ℕ) < (Fin.rev (π (OrderDual.ofDual y)) : ℕ) from
          Fin.rev_lt_rev.mpr (π.strictMono (OrderDual.ofDual_lt_ofDual.mpr hxy)) }
  invFun σ :=
    { toEquiv := (OrderDual.toDual.trans σ.toEquiv).trans
        ((finCongr (Fintype.card_orderDual P)).trans Fin.revPerm)
      strictMono' := fun x y hxy ↦
        show (Fin.rev (Fin.cast (Fintype.card_orderDual P) (σ (OrderDual.toDual x))) : ℕ) <
          (Fin.rev (Fin.cast (Fintype.card_orderDual P) (σ (OrderDual.toDual y))) : ℕ) from
          Fin.rev_lt_rev.mpr (show (σ (OrderDual.toDual y) : ℕ) < (σ (OrderDual.toDual x) : ℕ) from
            σ.strictMono (OrderDual.toDual_lt_toDual.mpr hxy)) }
  left_inv π := linExt_ext fun x ↦ by
    change (Fin.rev (Fin.cast (Fintype.card_orderDual P)
      (Fin.cast (Fintype.card_orderDual P).symm (Fin.rev (π x)))) : ℕ) = (π x : ℕ); simp
  right_inv σ := linExt_ext fun x ↦ by
    change (Fin.cast (Fintype.card_orderDual P).symm
      (Fin.rev (Fin.rev (Fin.cast (Fintype.card_orderDual P) (σ x)))) : ℕ) = (σ x : ℕ); simp

/-- Evaluation formula for `linExtOrderDual` on the dual poset `Pᵒᵈ`. -/
theorem linExtOrderDual_apply_val {P : Type*} [PartialOrder P] [Fintype P]
    (π : Order.LinExt P) (x : Pᵒᵈ) :
    (linExtOrderDual π x : ℕ) = Fintype.card P - 1 - (π (OrderDual.ofDual x) : ℕ) := by
  change (Fin.rev (π (OrderDual.ofDual x)) : ℕ) = _; rw [Fin.val_rev]; omega

@[simp] theorem linExtOrderDual_symm_apply_val {P : Type*} [PartialOrder P] [Fintype P]
    (σ : Order.LinExt Pᵒᵈ) (x : P) :
    (linExtOrderDual.symm σ x : ℕ) = Fintype.card P - 1 - (σ (OrderDual.toDual x) : ℕ) := by
  change (Fin.rev (Fin.cast (Fintype.card_orderDual P) (σ (OrderDual.toDual x))) : ℕ) = _
  rw [Fin.val_rev, Fin.val_cast]; omega

/-- Order duality conjugates relative permutations by `Fin.revPerm`. -/
theorem relPerm_linExtOrderDual {P : Type*} [PartialOrder P] [Fintype P]
    (π σ : Order.LinExt P) :
    (linExtOrderDual π).relPerm (linExtOrderDual σ) =
      (finCongr (Fintype.card_orderDual P).symm).permCongr
        (Fin.revPerm * π.relPerm σ * Fin.revPerm) := by
  ext i; simp only [Order.LinExt.relPerm_apply, Equiv.permCongr_apply, finCongr_symm,
    Equiv.Perm.coe_mul, Function.comp_apply, finCongr_apply, Fin.val_cast]
  have hsymm : OrderDual.ofDual ((linExtOrderDual σ).toEquiv.symm i) =
      σ.toEquiv.symm (Fin.rev (Fin.cast (Fintype.card_orderDual P) i)) := by rfl
  change (linExtOrderDual π ((linExtOrderDual σ).toEquiv.symm i) : ℕ) =
    (Fin.rev (π (σ.toEquiv.symm (Fin.rev (Fin.cast (Fintype.card_orderDual P) i)))) : ℕ)
  rw [linExtOrderDual_apply_val, hsymm, Fin.val_rev]; omega

/-- Order duality reverses `Order.linExtMajPoly` around degree `|P| * i`. -/
theorem linExtMajPoly_orderDual_reversal {P : Type*} [PartialOrder P] [Fintype P]
    (π : Order.LinExt P) (πDual : Order.LinExt Pᵒᵈ) (i : ℕ) :
    Order.linExtMajPoly πDual i = (Order.linExtMajPoly π i).reflect (Fintype.card P * i) := by
  rw [Order.linExtMajPoly_eq πDual (linExtOrderDual π),
    Order.linExtMajPoly_def, Order.linExtMajPoly_def, reflect_sum_X_pow]
  · refine Finset.sum_nbij' (fun σ ↦ linExtOrderDual.symm σ) (fun σ ↦ linExtOrderDual σ)
      ?_ ?_ (fun _ _ ↦ Equiv.apply_symm_apply _ _) (fun _ _ ↦ Equiv.symm_apply_apply _ _) ?_
    · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have hrel := relPerm_linExtOrderDual π (linExtOrderDual.symm σ)
      rw [Equiv.apply_symm_apply] at hrel
      rwa [hrel, perm_cast_descentCount, Equiv.Perm.descentCount_revPerm_mul_revPerm] at hσ
    · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rwa [relPerm_linExtOrderDual, perm_cast_descentCount,
        Equiv.Perm.descentCount_revPerm_mul_revPerm]
    · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hrel := relPerm_linExtOrderDual π (linExtOrderDual.symm σ)
      rw [Equiv.apply_symm_apply] at hrel
      rw [hrel, perm_cast_descentCount, Equiv.Perm.descentCount_revPerm_mul_revPerm] at hσ
      rw [hrel, perm_cast_majorIndex]
      have hadd := Equiv.Perm.majorIndex_revPerm_conj_add (π.relPerm (linExtOrderDual.symm σ))
      rw [hσ] at hadd; congr 1; omega
  · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hadd := Equiv.Perm.majorIndex_revPerm_conj_add (π.relPerm σ); rw [hσ] at hadd; omega

/-- Coordinate swap `(i, j) ↦ (j, i)` as an order isomorphism `↥μ.cells ≃o ↥μ.transpose.cells`. -/
def cellTransposeOrderIso (μ : YoungDiagram) : ↥μ.cells ≃o ↥μ.transpose.cells where
  toFun c := ⟨c.1.swap, (YoungDiagram.mem_cells _).mpr (by
    rw [YoungDiagram.mem_transpose, Prod.swap_swap]; exact (YoungDiagram.mem_cells _).mp c.2)⟩
  invFun c := ⟨c.1.swap, (YoungDiagram.mem_cells _).mpr
    (YoungDiagram.mem_transpose.mp ((YoungDiagram.mem_cells _).mp c.2))⟩
  left_inv c := Subtype.ext (Prod.swap_swap c.1)
  right_inv c := Subtype.ext (Prod.swap_swap c.1)
  map_rel_iff' := by intro _ _; exact and_comm

@[simp] theorem cellTransposeOrderIso_apply_val (μ : YoungDiagram) (c : ↥μ.cells) :
    (cellTransposeOrderIso μ c).1 = c.1.swap := by rfl

@[simp] theorem cellTransposeOrderIso_symm_apply_val (μ : YoungDiagram) (c : ↥μ.transpose.cells) :
    ((cellTransposeOrderIso μ).symm c).1 = c.1.swap := by rfl

/-- Coordinate swap `(i, j) ↦ (j, i)` as an order isomorphism between skew cell posets. -/
def skewCellTransposeOrderIso (inner outer : YoungDiagram) :
    {c : ℕ × ℕ // c ∈ outer.cells \ inner.cells} ≃o
      {c : ℕ × ℕ // c ∈ outer.transpose.cells \ inner.transpose.cells} where
  toFun c := ⟨c.1.swap, by
    simpa only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
      Prod.swap_swap] using c.2⟩
  invFun c := ⟨c.1.swap, by
    simpa only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_transpose] using c.2⟩
  left_inv c := Subtype.ext (Prod.swap_swap c.1)
  right_inv c := Subtype.ext (Prod.swap_swap c.1)
  map_rel_iff' := by intro _ _; exact and_comm

@[simp] theorem skewCellTransposeOrderIso_apply_val (inner outer : YoungDiagram)
    (c : {c : ℕ × ℕ // c ∈ outer.cells \ inner.cells}) :
    (skewCellTransposeOrderIso inner outer c).1 = c.1.swap := by rfl

/-- Order isomorphism identifying `outer.cells \ (⊥ : YoungDiagram).cells` with `outer.cells`. -/
def botSkewCellOrderIso (outer : YoungDiagram) :
    {c : ℕ × ℕ // c ∈ outer.cells \ (⊥ : YoungDiagram).cells} ≃o ↥outer.cells where
  toFun c := ⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩
  invFun c := ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, by simp⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by intro _ _; rfl

/-! ### Section 2: Standard and Skew Young Tableaux ↔ Poset Linear Extensions -/

private theorem syt_strictMono {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ)
    {a b : ↥μ.cells} (hab : a < b) : T a < T b := by
  rcases Prod.le_def.mp hab.le with ⟨hi, hj⟩
  have hne : a.1 ≠ b.1 := fun heq ↦ hab.ne (Subtype.ext heq)
  have hbm : b.1 ∈ μ := (YoungDiagram.mem_cells _).mp b.2
  by_cases hi_lt : a.1.1 < b.1.1
  · by_cases hj_lt : a.1.2 < b.1.2
    · exact lt_trans (T.row_strict hj_lt (μ.up_left_mem hi le_rfl hbm)) (T.col_strict hi_lt hbm)
    · have haeq : a = ⟨(a.1.1, b.1.2), (YoungDiagram.mem_cells _).mpr
          (μ.up_left_mem hi le_rfl hbm)⟩ :=
        Subtype.ext (Prod.ext rfl (le_antisymm hj (not_lt.mp hj_lt)))
      rw [haeq]; exact T.col_strict hi_lt hbm
  · have hieq : a.1.1 = b.1.1 := le_antisymm hi (not_lt.mp hi_lt)
    have haeq : a = ⟨(b.1.1, a.1.2), (YoungDiagram.mem_cells _).mpr
        (μ.up_left_mem le_rfl hj hbm)⟩ := Subtype.ext (Prod.ext hieq rfl)
    rw [haeq]; exact T.row_strict (lt_of_le_of_ne hj fun hjeq ↦ hne (Prod.ext hieq hjeq)) hbm

private theorem skewSyt_strictMono {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer)
    {a b : {c : ℕ × ℕ // c ∈ outer.cells \ inner.cells}} (hab : a < b) : T a < T b := by
  rcases Prod.le_def.mp hab.le with ⟨hi, hj⟩
  have hne : a.1 ≠ b.1 := fun heq ↦ hab.ne (Subtype.ext heq)
  have ha_mem := Finset.mem_sdiff.mp a.2; have hb_mem := Finset.mem_sdiff.mp b.2
  by_cases hi_lt : a.1.1 < b.1.1
  · by_cases hj_lt : a.1.2 < b.1.2
    · let mid : {c : ℕ × ℕ // c ∈ outer.cells \ inner.cells} := ⟨(a.1.1, b.1.2),
        Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr
          (outer.up_left_mem hi le_rfl ((YoungDiagram.mem_cells _).mp hb_mem.1)),
          fun h ↦ ha_mem.2 ((YoungDiagram.mem_cells _).mpr
            (inner.up_left_mem le_rfl hj ((YoungDiagram.mem_cells _).mp h)))⟩⟩
      exact lt_trans (T.row_strict a mid rfl hj_lt) (T.col_strict mid b rfl hi_lt)
    · exact T.col_strict a b (le_antisymm hj (not_lt.mp hj_lt)) hi_lt
  · have hieq : a.1.1 = b.1.1 := le_antisymm hi (not_lt.mp hi_lt)
    exact T.row_strict a b hieq (lt_of_le_of_ne hj fun hjeq ↦ hne (Prod.ext hieq hjeq))

/-- Exact bijection between standard Young tableaux of shape `μ` and linear extensions of
`↥μ.cells`. -/
def sytEquivYoungPosetLinExt (μ : YoungDiagram) :
    TauCeti.StandardYoungTableau μ ≃ Order.LinExt ↥μ.cells where
  toFun T := { toEquiv := T.toTableau.trans (finCongr (Fintype.card_coe μ.cells).symm)
               strictMono' := fun _ _ hab ↦ show (T _ : ℕ) < (T _ : ℕ) from syt_strictMono T hab }
  invFun π :=
    { toTableau := π.toEquiv.trans (finCongr (Fintype.card_coe μ.cells))
      row_strict' := fun {i j₁ j₂} hj _ ↦ show (π ⟨(i, j₁), _⟩ : ℕ) < (π ⟨(i, j₂), _⟩ : ℕ) from
        π.strictMono (Subtype.mk_lt_mk.mpr (Prod.mk_lt_mk_iff_right.mpr hj))
      col_strict' := fun {i₁ i₂ j} hi _ ↦ show (π ⟨(i₁, j), _⟩ : ℕ) < (π ⟨(i₂, j), _⟩ : ℕ) from
        π.strictMono (Subtype.mk_lt_mk.mpr (Prod.mk_lt_mk_iff_left.mpr hi)) }
  left_inv _ := TauCeti.StandardYoungTableau.ext fun _ ↦ Fin.ext rfl
  right_inv _ := linExt_ext fun _ ↦ rfl

@[simp] theorem sytEquivYoungPosetLinExt_apply_val (μ : YoungDiagram)
    (T : TauCeti.StandardYoungTableau μ) (c : ↥μ.cells) :
    (sytEquivYoungPosetLinExt μ T c : ℕ) = (T c : ℕ) := by rfl

@[simp] theorem sytEquivYoungPosetLinExt_symm_apply_val (μ : YoungDiagram)
    (π : Order.LinExt ↥μ.cells) (c : ↥μ.cells) :
    ((sytEquivYoungPosetLinExt μ).symm π c : ℕ) = (π c : ℕ) := by rfl

/-- `sytEquivYoungPosetLinExt` intertwines Young conjugation with cell-transpose transport. -/
theorem sytEquivYoungPosetLinExt_transpose (μ : YoungDiagram)
    (T : TauCeti.StandardYoungTableau μ) :
    sytEquivYoungPosetLinExt μ.transpose (TauCeti.StandardYoungTableau.transposeEquiv μ T) =
      linExtOrderIsoCongr (cellTransposeOrderIso μ) (sytEquivYoungPosetLinExt μ T) :=
  linExt_ext fun _ ↦ by
    rw [sytEquivYoungPosetLinExt_apply_val, linExtOrderIsoCongr_apply_val,
      sytEquivYoungPosetLinExt_apply_val, TauCeti.StandardYoungTableau.transposeEquiv_apply,
      TauCeti.StandardYoungTableau.transpose_apply_val]; rfl

/-- The number of linear extensions of `↥μ.cells` equals `TauCeti.standardCount μ`. -/
theorem card_linExt_youngCells_eq_standardCount (μ : YoungDiagram) :
    Fintype.card (Order.LinExt ↥μ.cells) = TauCeti.standardCount μ := by
  rw [TauCeti.standardCount_def]; exact Fintype.card_congr (sytEquivYoungPosetLinExt μ).symm

private theorem card_skewCells_eq_sub {inner outer : YoungDiagram} (h : inner ≤ outer) :
    Fintype.card {c : ℕ × ℕ // c ∈ outer.cells \ inner.cells} = outer.card - inner.card := by
  rw [Fintype.card_coe, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr h)]

/-- Exact bijection between skew standard Young tableaux of shape `outer / inner` (`inner ≤ outer`)
and linear extensions of the skew cell poset `outer.cells \ inner.cells`. -/
def skewSytEquivSkewPosetLinExt {inner outer : YoungDiagram} (h : inner ≤ outer) :
    TauCeti.SkewStandardYoungTableau inner outer ≃
      Order.LinExt {c : ℕ × ℕ // c ∈ outer.cells \ inner.cells} where
  toFun T :=
    { toEquiv := T.labeling.trans (finCongr (card_skewCells_eq_sub h).symm)
      strictMono' := fun _ _ hab ↦ show (T _ : ℕ) < (T _ : ℕ) from skewSyt_strictMono T hab }
  invFun π :=
    { le := h
      labeling := π.toEquiv.trans (finCongr (card_skewCells_eq_sub h))
      row_strict' := fun a b hi hj ↦ show (π a : ℕ) < (π b : ℕ) from
        π.strictMono (Subtype.mk_lt_mk.mpr (Prod.lt_iff.mpr (Or.inr ⟨le_of_eq hi, hj⟩)))
      col_strict' := fun a b hj hi ↦ show (π a : ℕ) < (π b : ℕ) from
        π.strictMono (Subtype.mk_lt_mk.mpr (Prod.lt_iff.mpr (Or.inl ⟨hi, le_of_eq hj⟩))) }
  left_inv _ := TauCeti.SkewStandardYoungTableau.ext fun _ ↦ Fin.ext rfl
  right_inv _ := linExt_ext fun _ ↦ rfl

@[simp] theorem skewSytEquivSkewPosetLinExt_apply_val {inner outer : YoungDiagram}
    (h : inner ≤ outer) (T : TauCeti.SkewStandardYoungTableau inner outer)
    (c : {c : ℕ × ℕ // c ∈ outer.cells \ inner.cells}) :
    (skewSytEquivSkewPosetLinExt h T c : ℕ) = (T c : ℕ) := by rfl

@[simp] theorem skewSytEquivSkewPosetLinExt_symm_apply_val {inner outer : YoungDiagram}
    (h : inner ≤ outer) (π : Order.LinExt {c : ℕ × ℕ // c ∈ outer.cells \ inner.cells})
    (c : {c : ℕ × ℕ // c ∈ outer.cells \ inner.cells}) :
    ((skewSytEquivSkewPosetLinExt h).symm π c : ℕ) = (π c : ℕ) := by rfl

/-- `skewSytEquivSkewPosetLinExt` intertwines skew conjugation with skew cell-transpose. -/
theorem skewSytEquivSkewPosetLinExt_transpose {inner outer : YoungDiagram} (h : inner ≤ outer)
    (T : TauCeti.SkewStandardYoungTableau inner outer) :
    skewSytEquivSkewPosetLinExt (YoungDiagram.transpose_mono h)
        (TauCeti.SkewStandardYoungTableau.transposeEquiv inner outer T) =
      linExtOrderIsoCongr (skewCellTransposeOrderIso inner outer)
        (skewSytEquivSkewPosetLinExt h T) :=
  linExt_ext fun _ ↦ by
    rw [skewSytEquivSkewPosetLinExt_apply_val, linExtOrderIsoCongr_apply_val,
      skewSytEquivSkewPosetLinExt_apply_val, TauCeti.SkewStandardYoungTableau.transposeEquiv_apply,
      TauCeti.SkewStandardYoungTableau.transpose_apply_val]; rfl

/-- Number of linear extensions of `outer.cells \ inner.cells` equals `inner.skewStandardCount`. -/
theorem card_linExt_skewCells_eq_skewStandardCount {inner outer : YoungDiagram}
    (h : inner ≤ outer) :
    Fintype.card (Order.LinExt {c : ℕ × ℕ // c ∈ outer.cells \ inner.cells}) =
      inner.skewStandardCount outer := by
  rw [YoungDiagram.skewStandardCount_def]
  exact Fintype.card_congr (skewSytEquivSkewPosetLinExt h).symm

/-- Compatibility with `TauCeti.SkewStandardYoungTableau.botEquiv`. -/
theorem sytEquivYoungPosetLinExt_botEquiv (outer : YoungDiagram)
    (T : TauCeti.SkewStandardYoungTableau ⊥ outer) :
    sytEquivYoungPosetLinExt outer (TauCeti.SkewStandardYoungTableau.botEquiv outer T) =
      linExtOrderIsoCongr (botSkewCellOrderIso outer)
        (skewSytEquivSkewPosetLinExt (bot_le : (⊥ : YoungDiagram) ≤ outer) T) :=
  linExt_ext fun _ ↦ by
    rw [sytEquivYoungPosetLinExt_apply_val, linExtOrderIsoCongr_apply_val,
      skewSytEquivSkewPosetLinExt_apply_val, TauCeti.SkewStandardYoungTableau.botEquiv_apply_val]
    rfl

/-- Entry formula for the semistandard skew tableau obtained from a skew-poset linear extension. -/
theorem toSemistandard_skewSytEquivSkewPosetLinExt_symm {inner outer : YoungDiagram}
    (h : inner ≤ outer) (π : Order.LinExt {c : ℕ × ℕ // c ∈ outer.cells \ inner.cells})
    (i j : ℕ) :
    ((skewSytEquivSkewPosetLinExt h).symm π).toSemistandard i j =
      if hmem : (i, j) ∈ outer.cells \ inner.cells then (π ⟨(i, j), hmem⟩ : ℕ) else 0 := by
  split_ifs with hmem
  · exact TauCeti.SkewStandardYoungTableau.toSemistandard_apply _ ⟨(i, j), hmem⟩
  · exact TauCeti.SkewSemistandardYoungTableau.zeros_of_notMem_sdiff _ hmem

/-- Content of the semistandard skew tableau obtained from a skew-poset linear extension. -/
theorem content_toSemistandard_skewSytEquivSkewPosetLinExt_symm {inner outer : YoungDiagram}
    (h : inner ≤ outer) (π : Order.LinExt {c : ℕ × ℕ // c ∈ outer.cells \ inner.cells})
    (k : ℕ) :
    ((skewSytEquivSkewPosetLinExt h).symm π).toSemistandard.content k =
      if k < outer.card - inner.card then 1 else 0 :=
  TauCeti.SkewStandardYoungTableau.content_toSemistandard _ k

/-! ### Section 3: Descent Sets, Major Index, Reading Permutations & Conjugation Complementation -/

private theorem syt_row_lt_iff_not_col_lt {μ : YoungDiagram}
    (T : TauCeti.StandardYoungTableau μ) (i : Fin μ.card) (hi : (i : ℕ) + 1 < μ.card) :
    (T.toTableau.symm i).1.1 < (T.toTableau.symm ⟨(i : ℕ) + 1, hi⟩).1.1 ↔
      ¬ ((T.toTableau.symm i).1.2 < (T.toTableau.symm ⟨(i : ℕ) + 1, hi⟩).1.2) := by
  set a := T.toTableau.symm i; set b := T.toTableau.symm ⟨(i : ℕ) + 1, hi⟩
  have hTa : T a = i := by rw [← TauCeti.StandardYoungTableau.toTableau_apply]; simp [a]
  have hTb : T b = ⟨(i : ℕ) + 1, hi⟩ := by
    rw [← TauCeti.StandardYoungTableau.toTableau_apply]; simp [b]
  refine ⟨fun hrow hcol ↦ ?_, fun hncol ↦ ?_⟩
  · have hbm : b.1 ∈ μ := (YoungDiagram.mem_cells _).mp b.2
    have hmid : (a.1.1, b.1.2) ∈ μ := μ.up_left_mem hrow.le le_rfl hbm
    have h1 : (T a : ℕ) < (T ⟨(a.1.1, b.1.2), (YoungDiagram.mem_cells _).mpr hmid⟩ : ℕ) :=
      T.row_strict hcol hmid
    have h2 : (T ⟨(a.1.1, b.1.2), (YoungDiagram.mem_cells _).mpr hmid⟩ : ℕ) < (T b : ℕ) :=
      T.col_strict hrow hbm
    rw [hTa] at h1; rw [hTb] at h2; dsimp at h1 h2; omega
  · by_contra hnrow; rcases lt_or_eq_of_le (Subtype.mk_le_mk.mpr (Prod.le_def.mpr
        ⟨not_lt.mp hnrow, not_lt.mp hncol⟩) : b ≤ a) with hlt | heq
    · have hTlt : (T b : ℕ) < (T a : ℕ) := syt_strictMono T hlt
      rw [hTa, hTb] at hTlt; dsimp at hTlt; omega
    · have hval := congrArg Fin.val (hTb ▸ hTa ▸ congrArg T heq); dsimp at hval; omega

private theorem skewSyt_row_lt_iff_not_col_lt {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer)
    (i : Fin (outer.card - inner.card)) (hi : (i : ℕ) + 1 < outer.card - inner.card) :
    (T.labeling.symm i).1.1 < (T.labeling.symm ⟨(i : ℕ) + 1, hi⟩).1.1 ↔
      ¬ ((T.labeling.symm i).1.2 < (T.labeling.symm ⟨(i : ℕ) + 1, hi⟩).1.2) := by
  set a := T.labeling.symm i; set b := T.labeling.symm ⟨(i : ℕ) + 1, hi⟩
  have hTa : T a = i := by rw [← TauCeti.SkewStandardYoungTableau.labeling_apply]; simp [a]
  have hTb : T b = ⟨(i : ℕ) + 1, hi⟩ := by
    rw [← TauCeti.SkewStandardYoungTableau.labeling_apply]; simp [b]
  refine ⟨fun hrow hcol ↦ ?_, fun hncol ↦ ?_⟩
  · have ha_mem := Finset.mem_sdiff.mp a.2; have hb_mem := Finset.mem_sdiff.mp b.2
    let mid : {c : ℕ × ℕ // c ∈ outer.cells \ inner.cells} := ⟨(a.1.1, b.1.2),
      Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr
        (outer.up_left_mem hrow.le le_rfl ((YoungDiagram.mem_cells _).mp hb_mem.1)),
        fun h ↦ ha_mem.2 ((YoungDiagram.mem_cells _).mpr
          (inner.up_left_mem le_rfl hcol.le ((YoungDiagram.mem_cells _).mp h)))⟩⟩
    have h1 : (T a : ℕ) < (T mid : ℕ) := T.row_strict a mid rfl hcol
    have h2 : (T mid : ℕ) < (T b : ℕ) := T.col_strict mid b rfl hrow
    rw [hTa] at h1; rw [hTb] at h2; dsimp at h1 h2; omega
  · by_contra hnrow; rcases lt_or_eq_of_le (Subtype.mk_le_mk.mpr (Prod.le_def.mpr
        ⟨not_lt.mp hnrow, not_lt.mp hncol⟩) : b ≤ a) with hlt | heq
    · have hTlt : (T b : ℕ) < (T a : ℕ) := skewSyt_strictMono T hlt
      rw [hTa, hTb] at hTlt; dsimp at hTlt; omega
    · have hval := congrArg Fin.val (hTb ▸ hTa ▸ congrArg T heq); dsimp at hval; omega

/-- Descent set of a standard Young tableau `T`: labels `i` with `i + 1` in a strictly lower row. -/
def sytDescentSet {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) : Finset (Fin μ.card) :=
  Finset.univ.filter fun i : Fin μ.card ↦
    ∃ h : (i : ℕ) + 1 < μ.card, (T.toTableau.symm i).1.1 < (T.toTableau.symm ⟨(i : ℕ) + 1, h⟩).1.1

theorem sytDescentSet_def {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) :
    sytDescentSet T = Finset.univ.filter fun i : Fin μ.card ↦ ∃ h : (i : ℕ) + 1 < μ.card,
      (T.toTableau.symm i).1.1 < (T.toTableau.symm ⟨(i : ℕ) + 1, h⟩).1.1 := by rfl

@[simp, grind =] theorem mem_sytDescentSet_iff {μ : YoungDiagram}
    (T : TauCeti.StandardYoungTableau μ) (i : Fin μ.card) : i ∈ sytDescentSet T ↔
      ∃ h : (i : ℕ) + 1 < μ.card,
        (T.toTableau.symm i).1.1 < (T.toTableau.symm ⟨(i : ℕ) + 1, h⟩).1.1 := by
  simp [sytDescentSet_def]

/-- Ascent set of a standard Young tableau `T`: labels `i` with `i + 1` in a strictly larger col. -/
def sytAscentSet {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) : Finset (Fin μ.card) :=
  Finset.univ.filter fun i : Fin μ.card ↦
    ∃ h : (i : ℕ) + 1 < μ.card, (T.toTableau.symm i).1.2 < (T.toTableau.symm ⟨(i : ℕ) + 1, h⟩).1.2

theorem sytAscentSet_def {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) :
    sytAscentSet T = Finset.univ.filter fun i : Fin μ.card ↦ ∃ h : (i : ℕ) + 1 < μ.card,
      (T.toTableau.symm i).1.2 < (T.toTableau.symm ⟨(i : ℕ) + 1, h⟩).1.2 := by rfl

@[simp, grind =] theorem mem_sytAscentSet_iff {μ : YoungDiagram}
    (T : TauCeti.StandardYoungTableau μ) (i : Fin μ.card) : i ∈ sytAscentSet T ↔
      ∃ h : (i : ℕ) + 1 < μ.card,
        (T.toTableau.symm i).1.2 < (T.toTableau.symm ⟨(i : ℕ) + 1, h⟩).1.2 := by
  simp [sytAscentSet_def]

/-- Number of descents of a standard Young tableau `T`. -/
def sytDescentCount {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) : ℕ :=
  (sytDescentSet T).card

theorem sytDescentCount_def {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) :
    sytDescentCount T = (sytDescentSet T).card := by rfl

/-- Major index of a standard Young tableau `T`: `∑ i ∈ sytDescentSet T, (i + 1)`. -/
def sytMajorIndex {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) : ℕ :=
  ∑ i ∈ sytDescentSet T, ((i : ℕ) + 1)

theorem sytMajorIndex_def {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) :
    sytMajorIndex T = ∑ i ∈ sytDescentSet T, ((i : ℕ) + 1) := by rfl

/-- Inverse column-reading permutation of a standard Young tableau `T`. -/
noncomputable def sytColReadingPerm {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) :
    Equiv.Perm (Fin μ.card) := T.toTableau.symm.trans (colRevEquiv μ.cells)

/-- The descent set of `T` equals the descent set of its inverse column-reading permutation. -/
theorem sytDescentSet_eq_colReadingPerm {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) :
    sytDescentSet T = (sytColReadingPerm T).descentSet := by
  ext i; rw [mem_sytDescentSet_iff, Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
  exact exists_congr fun hi ↦ colRev_lt_iff_row (syt_row_lt_iff_not_col_lt T i hi)

/-- The ascent set of `T` equals the ascent set of its inverse column-reading permutation. -/
theorem sytAscentSet_eq_colReadingPerm {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) :
    sytAscentSet T = (sytColReadingPerm T).ascentSet := by
  ext i; rw [mem_sytAscentSet_iff, Equiv.Perm.mem_ascentSet_iff, Equiv.Perm.isAscentAt_iff]
  exact exists_congr fun hi ↦ colRev_lt_iff_col (syt_row_lt_iff_not_col_lt T i hi)

/-- The descent count of `T` equals the descent count of `sytColReadingPerm T`. -/
theorem sytDescentCount_eq_colReadingPerm {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) :
    sytDescentCount T = (sytColReadingPerm T).descentCount := by
  rw [sytDescentCount_def, Equiv.Perm.descentCount_def, sytDescentSet_eq_colReadingPerm]

/-- The major index of `T` equals the major index of `sytColReadingPerm T`. -/
theorem sytMajorIndex_eq_colReadingPerm {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) :
    sytMajorIndex T = (sytColReadingPerm T).majorIndex := by
  rw [sytMajorIndex_def, Equiv.Perm.majorIndex_def, sytDescentSet_eq_colReadingPerm]

/-- The descent and ascent sets of a standard Young tableau are disjoint. -/
theorem disjoint_sytDescentSet_sytAscentSet {μ : YoungDiagram}
    (T : TauCeti.StandardYoungTableau μ) : Disjoint (sytDescentSet T) (sytAscentSet T) := by
  rw [sytDescentSet_eq_colReadingPerm, sytAscentSet_eq_colReadingPerm]
  exact Equiv.Perm.disjoint_descentSet_ascentSet _

private theorem syt_transpose_symm_val {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ)
    (k : Fin μ.transpose.card) :
    (T.transpose.toTableau.symm k).1 = (T.toTableau.symm (Fin.cast μ.card_transpose k)).1.swap := by
  set c := T.transpose.toTableau.symm k
  have h1 : (T.transpose c : ℕ) = (k : ℕ) := by
    rw [← TauCeti.StandardYoungTableau.toTableau_apply]; simp [c]
  rw [TauCeti.StandardYoungTableau.transpose_apply_val] at h1
  have hmem : c.1.swap ∈ μ.cells := (YoungDiagram.mem_cells _).mpr
    (YoungDiagram.mem_transpose.mp ((YoungDiagram.mem_cells _).mp c.2))
  have h2 : T.toTableau ⟨c.1.swap, hmem⟩ = Fin.cast μ.card_transpose k := by
    rw [TauCeti.StandardYoungTableau.toTableau_apply]; exact Fin.ext h1
  have h3 : (⟨c.1.swap, hmem⟩ : ↥μ.cells) = T.toTableau.symm (Fin.cast μ.card_transpose k) := by
    rw [← h2, Equiv.symm_apply_apply]
  simpa only [Prod.swap_swap] using congrArg (fun x : ↥μ.cells ↦ x.1.swap) h3

/-- Conjugating a standard Young tableau exchanges its descent set and ascent set. -/
theorem sytDescentSet_transpose {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) :
    sytDescentSet (TauCeti.StandardYoungTableau.transposeEquiv μ T) =
      (sytAscentSet T).map (finCongr μ.card_transpose.symm).toEmbedding := by
  ext i; rw [mem_sytDescentSet_iff, Finset.mem_map]; constructor
  · rintro ⟨hi, hrow⟩
    refine ⟨Fin.cast μ.card_transpose i, (mem_sytAscentSet_iff T _).mpr
      ⟨by simpa [μ.card_transpose] using hi, ?_⟩, by simp⟩
    rwa [TauCeti.StandardYoungTableau.transposeEquiv_apply, syt_transpose_symm_val,
      syt_transpose_symm_val] at hrow
  · rintro ⟨j, hj, rfl⟩; rcases (mem_sytAscentSet_iff T j).mp hj with ⟨hj, hcol⟩
    refine ⟨by simpa [μ.card_transpose] using hj, ?_⟩
    rw [TauCeti.StandardYoungTableau.transposeEquiv_apply, syt_transpose_symm_val,
      syt_transpose_symm_val]; exact hcol

/-- **Descent-set complementation under Young conjugation**: for every non-final label `i`, `i` is
a descent of `transposeEquiv μ T` iff the corresponding label is not a descent of `T`. -/
theorem transposeEquiv_descentComplement {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ)
    (i : Fin μ.transpose.card) (hi : (i : ℕ) + 1 < μ.transpose.card) :
    i ∈ sytDescentSet (TauCeti.StandardYoungTableau.transposeEquiv μ T) ↔
      Fin.cast μ.card_transpose i ∉ sytDescentSet T := by
  have hi' : (Fin.cast μ.card_transpose i : ℕ) + 1 < μ.card := by simpa [μ.card_transpose] using hi
  rw [sytDescentSet_transpose, Finset.mem_map_equiv, mem_sytAscentSet_iff, mem_sytDescentSet_iff]
  simp only [finCongr_symm, finCongr_apply]
  refine ⟨fun ⟨_, hcol⟩ ⟨_, hrow⟩ ↦ (syt_row_lt_iff_not_col_lt T _ hi').mp hrow hcol,
    fun hnot ↦ ⟨hi', by_contra fun hncol ↦
      hnot ⟨hi', (syt_row_lt_iff_not_col_lt T _ hi').mpr hncol⟩⟩⟩

/-- Young conjugation complements the descent count: `des(Tᵀ) + des(T) = |μ| - 1`. -/
theorem sytDescentCount_transpose {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) :
    sytDescentCount (TauCeti.StandardYoungTableau.transposeEquiv μ T) + sytDescentCount T =
      μ.card - 1 := by
  rw [sytDescentCount_def, sytDescentSet_transpose, Finset.card_map,
    sytAscentSet_eq_colReadingPerm, sytDescentCount_eq_colReadingPerm, add_comm]
  exact Equiv.Perm.descentCount_add_ascentCount (sytColReadingPerm T)

/-- Young conjugation reflects the major index: `maj(Tᵀ) + maj(T) = choose |μ| 2`. -/
theorem sytMajorIndex_transpose_add {μ : YoungDiagram} (T : TauCeti.StandardYoungTableau μ) :
    sytMajorIndex (TauCeti.StandardYoungTableau.transposeEquiv μ T) + sytMajorIndex T =
      μ.card.choose 2 := by
  rw [sytMajorIndex_def, sytDescentSet_transpose, Finset.sum_map, sytMajorIndex_eq_colReadingPerm]
  have hsum : (∑ x ∈ sytAscentSet T, (((finCongr μ.card_transpose.symm).toEmbedding x : ℕ) + 1)) =
      (sytColReadingPerm T).ascentIndexSum := by
    rw [Equiv.Perm.ascentIndexSum_def, sytAscentSet_eq_colReadingPerm]; rfl
  rw [hsum, add_comm]; exact Equiv.Perm.majorIndex_add_ascentIndexSum (sytColReadingPerm T)

/-- Cell-count preservation for skew shapes under transposition. -/
theorem skewCard_transpose (inner outer : YoungDiagram) :
    outer.transpose.card - inner.transpose.card = outer.card - inner.card := by
  rw [YoungDiagram.card_transpose, YoungDiagram.card_transpose]

/-- Descent set of a skew standard Young tableau `T`. -/
def skewSytDescentSet {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) : Finset (Fin (outer.card - inner.card)) :=
  Finset.univ.filter fun i : Fin (outer.card - inner.card) ↦
    ∃ h : (i : ℕ) + 1 < outer.card - inner.card,
      (T.labeling.symm i).1.1 < (T.labeling.symm ⟨(i : ℕ) + 1, h⟩).1.1

theorem skewSytDescentSet_def {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) :
    skewSytDescentSet T = Finset.univ.filter fun i : Fin (outer.card - inner.card) ↦
      ∃ h : (i : ℕ) + 1 < outer.card - inner.card,
        (T.labeling.symm i).1.1 < (T.labeling.symm ⟨(i : ℕ) + 1, h⟩).1.1 := by rfl

@[simp, grind =] theorem mem_skewSytDescentSet_iff {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) (i : Fin (outer.card - inner.card)) :
    i ∈ skewSytDescentSet T ↔ ∃ h : (i : ℕ) + 1 < outer.card - inner.card,
      (T.labeling.symm i).1.1 < (T.labeling.symm ⟨(i : ℕ) + 1, h⟩).1.1 := by
  simp [skewSytDescentSet_def]

/-- Ascent set of a skew standard Young tableau `T`. -/
def skewSytAscentSet {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) : Finset (Fin (outer.card - inner.card)) :=
  Finset.univ.filter fun i : Fin (outer.card - inner.card) ↦
    ∃ h : (i : ℕ) + 1 < outer.card - inner.card,
      (T.labeling.symm i).1.2 < (T.labeling.symm ⟨(i : ℕ) + 1, h⟩).1.2

theorem skewSytAscentSet_def {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) :
    skewSytAscentSet T = Finset.univ.filter fun i : Fin (outer.card - inner.card) ↦
      ∃ h : (i : ℕ) + 1 < outer.card - inner.card,
        (T.labeling.symm i).1.2 < (T.labeling.symm ⟨(i : ℕ) + 1, h⟩).1.2 := by rfl

@[simp, grind =] theorem mem_skewSytAscentSet_iff {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) (i : Fin (outer.card - inner.card)) :
    i ∈ skewSytAscentSet T ↔ ∃ h : (i : ℕ) + 1 < outer.card - inner.card,
      (T.labeling.symm i).1.2 < (T.labeling.symm ⟨(i : ℕ) + 1, h⟩).1.2 := by
  simp [skewSytAscentSet_def]

/-- Number of descents of a skew standard Young tableau `T`. -/
def skewSytDescentCount {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) : ℕ := (skewSytDescentSet T).card

theorem skewSytDescentCount_def {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) :
    skewSytDescentCount T = (skewSytDescentSet T).card := by rfl

/-- Major index of a skew standard Young tableau `T`. -/
def skewSytMajorIndex {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) : ℕ :=
  ∑ i ∈ skewSytDescentSet T, ((i : ℕ) + 1)

theorem skewSytMajorIndex_def {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) :
    skewSytMajorIndex T = ∑ i ∈ skewSytDescentSet T, ((i : ℕ) + 1) := by rfl

/-- Inverse column-reading permutation of a skew standard Young tableau. -/
noncomputable def skewSytColReadingPerm {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) :
    Equiv.Perm (Fin (outer.card - inner.card)) :=
  (T.labeling.symm.trans (colRevEquiv (outer.cells \ inner.cells))).trans
    (finCongr (by rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr T.le)]))

/-- The descent set of a skew SYT equals that of `skewSytColReadingPerm T`. -/
theorem skewSytDescentSet_eq_colReadingPerm {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) :
    skewSytDescentSet T = (skewSytColReadingPerm T).descentSet := by
  ext i; rw [mem_skewSytDescentSet_iff, Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
  exact exists_congr fun hi ↦ colRev_lt_iff_row (skewSyt_row_lt_iff_not_col_lt T i hi)

/-- The ascent set of a skew SYT equals that of `skewSytColReadingPerm T`. -/
theorem skewSytAscentSet_eq_colReadingPerm {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) :
    skewSytAscentSet T = (skewSytColReadingPerm T).ascentSet := by
  ext i; rw [mem_skewSytAscentSet_iff, Equiv.Perm.mem_ascentSet_iff, Equiv.Perm.isAscentAt_iff]
  exact exists_congr fun hi ↦ colRev_lt_iff_col (skewSyt_row_lt_iff_not_col_lt T i hi)

/-- The descent count of a skew SYT equals that of `skewSytColReadingPerm T`. -/
theorem skewSytDescentCount_eq_colReadingPerm {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) :
    skewSytDescentCount T = (skewSytColReadingPerm T).descentCount := by
  rw [skewSytDescentCount_def, Equiv.Perm.descentCount_def, skewSytDescentSet_eq_colReadingPerm]

/-- The major index of a skew SYT equals that of `skewSytColReadingPerm T`. -/
theorem skewSytMajorIndex_eq_colReadingPerm {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) :
    skewSytMajorIndex T = (skewSytColReadingPerm T).majorIndex := by
  rw [skewSytMajorIndex_def, Equiv.Perm.majorIndex_def, skewSytDescentSet_eq_colReadingPerm]

private theorem skew_transpose_labeling_symm_fst {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer)
    (k : Fin (outer.transpose.card - inner.transpose.card)) :
    (T.transpose.labeling.symm k).1 =
      (T.labeling.symm (Fin.cast (skewCard_transpose inner outer) k)).1.swap := by
  set c := T.transpose.labeling.symm k
  have h1 : (T.transpose c : ℕ) = (k : ℕ) := by
    rw [← TauCeti.SkewStandardYoungTableau.labeling_apply]; simp [c]
  rw [TauCeti.SkewStandardYoungTableau.transpose_apply_val] at h1
  have hmem : c.1.swap ∈ outer.cells \ inner.cells := by
    simpa only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_transpose] using c.2
  have h2 : T.labeling ⟨c.1.swap, hmem⟩ = Fin.cast (skewCard_transpose inner outer) k := by
    rw [TauCeti.SkewStandardYoungTableau.labeling_apply]; exact Fin.ext h1
  have h3 : (⟨c.1.swap, hmem⟩ : ↥(outer.cells \ inner.cells)) =
      T.labeling.symm (Fin.cast (skewCard_transpose inner outer) k) := by
    rw [← h2, Equiv.symm_apply_apply]
  simpa only [Prod.swap_swap] using
    congrArg (fun x : ↥(outer.cells \ inner.cells) ↦ x.1.swap) h3

/-- Skew Young conjugation exchanges descent and ascent sets. -/
theorem skewSytDescentSet_transpose {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) :
    skewSytDescentSet (TauCeti.SkewStandardYoungTableau.transposeEquiv inner outer T) =
      (skewSytAscentSet T).map (finCongr (skewCard_transpose inner outer).symm).toEmbedding := by
  ext i; rw [mem_skewSytDescentSet_iff, Finset.mem_map]; constructor
  · rintro ⟨hi, hrow⟩
    refine ⟨Fin.cast (skewCard_transpose inner outer) i, (mem_skewSytAscentSet_iff T _).mpr
      ⟨by simpa [skewCard_transpose] using hi, ?_⟩, by simp⟩
    rwa [TauCeti.SkewStandardYoungTableau.transposeEquiv_apply,
      skew_transpose_labeling_symm_fst, skew_transpose_labeling_symm_fst] at hrow
  · rintro ⟨j, hj, rfl⟩; rcases (mem_skewSytAscentSet_iff T j).mp hj with ⟨hj, hcol⟩
    refine ⟨by simpa [skewCard_transpose] using hj, ?_⟩
    rw [TauCeti.SkewStandardYoungTableau.transposeEquiv_apply,
      skew_transpose_labeling_symm_fst, skew_transpose_labeling_symm_fst]; exact hcol

/-- Descent-set complementation under skew Young conjugation. -/
theorem skewTransposeEquiv_descentComplement {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer)
    (i : Fin (outer.transpose.card - inner.transpose.card))
    (hi : (i : ℕ) + 1 < outer.transpose.card - inner.transpose.card) :
    i ∈ skewSytDescentSet (TauCeti.SkewStandardYoungTableau.transposeEquiv inner outer T) ↔
      Fin.cast (skewCard_transpose inner outer) i ∉ skewSytDescentSet T := by
  have hi' : (Fin.cast (skewCard_transpose inner outer) i : ℕ) + 1 < outer.card - inner.card := by
    simpa [skewCard_transpose] using hi
  rw [skewSytDescentSet_transpose, Finset.mem_map_equiv, mem_skewSytAscentSet_iff,
    mem_skewSytDescentSet_iff]
  simp only [finCongr_symm, finCongr_apply]
  refine ⟨fun ⟨_, hcol⟩ ⟨_, hrow⟩ ↦ (skewSyt_row_lt_iff_not_col_lt T _ hi').mp hrow hcol,
    fun hnot ↦ ⟨hi', by_contra fun hncol ↦
      hnot ⟨hi', (skewSyt_row_lt_iff_not_col_lt T _ hi').mpr hncol⟩⟩⟩

/-- Skew Young conjugation complements the descent count: `des(Tᵀ) + des(T) = |λ/ν| - 1`. -/
theorem skewSytDescentCount_transpose {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) :
    skewSytDescentCount (TauCeti.SkewStandardYoungTableau.transposeEquiv inner outer T) +
        skewSytDescentCount T = outer.card - inner.card - 1 := by
  rw [skewSytDescentCount_def, skewSytDescentSet_transpose, Finset.card_map,
    skewSytAscentSet_eq_colReadingPerm, skewSytDescentCount_eq_colReadingPerm, add_comm]
  exact Equiv.Perm.descentCount_add_ascentCount (skewSytColReadingPerm T)

/-- Skew Young conjugation reflects the major index: `maj(Tᵀ) + maj(T) = choose |λ/ν| 2`. -/
theorem skewSytMajorIndex_transpose_add {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) :
    skewSytMajorIndex (TauCeti.SkewStandardYoungTableau.transposeEquiv inner outer T) +
        skewSytMajorIndex T = (outer.card - inner.card).choose 2 := by
  rw [skewSytMajorIndex_def, skewSytDescentSet_transpose, Finset.sum_map,
    skewSytMajorIndex_eq_colReadingPerm]
  have hsum : (∑ x ∈ skewSytAscentSet T,
      (((finCongr (skewCard_transpose inner outer).symm).toEmbedding x : ℕ) + 1)) =
      (skewSytColReadingPerm T).ascentIndexSum := by
    rw [Equiv.Perm.ascentIndexSum_def, skewSytAscentSet_eq_colReadingPerm]; rfl
  rw [hsum, add_comm]; exact Equiv.Perm.majorIndex_add_ascentIndexSum (skewSytColReadingPerm T)

/-! ### Section 4: Major-Index Polynomials and `q`-Reversal Symmetries -/

/-- `Order.linExtMajPoly` of a Young diagram cell poset is invariant under Young transposition. -/
theorem linExtMajPoly_transpose (μ : YoungDiagram) (π : Order.LinExt ↥μ.cells)
    (π' : Order.LinExt ↥μ.transpose.cells) (i : ℕ) :
    Order.linExtMajPoly π' i = Order.linExtMajPoly π i :=
  linExtMajPoly_orderIso (cellTransposeOrderIso μ) π π' i

/-- **Young transpose–dual `q`-reversal symmetry for `Order.linExtMajPoly`**: for any linear
extensions `π` of `↥μ.cells` and `πDual` of `(↥μ.transpose.cells)ᵒᵈ`, the `i`-th major-index
polynomial reverses around degree `μ.card * i`. -/
theorem linExtMajPoly_transpose_reversal (μ : YoungDiagram) (π : Order.LinExt ↥μ.cells)
    (πDual : Order.LinExt (OrderDual ↥μ.transpose.cells)) (i : ℕ) :
    Order.linExtMajPoly πDual i = (Order.linExtMajPoly π i).reflect (μ.card * i) := by
  have hrev := linExtMajPoly_orderDual_reversal
    (linExtOrderIsoCongr (cellTransposeOrderIso μ) π) πDual i
  have hc : Fintype.card ↥μ.transpose.cells = μ.card := by
    rw [Fintype.card_coe]; exact YoungDiagram.card_transpose μ
  rw [hrev, linExtMajPoly_transpose μ π, hc]

private def rectangleOrderDualIso (r c : ℕ) :
    ↥(YoungDiagram.rectangle r c).cells ≃o OrderDual ↥(YoungDiagram.rectangle r c).cells where
  toFun x := OrderDual.toDual ⟨(r - 1 - x.1.1, c - 1 - x.1.2), (YoungDiagram.mem_cells _).mpr
    (YoungDiagram.mem_rectangle_iff.mpr (by
      have := YoungDiagram.mem_rectangle_iff.mp ((YoungDiagram.mem_cells _).mp x.2); omega))⟩
  invFun y := ⟨(r - 1 - (OrderDual.ofDual y).1.1, c - 1 - (OrderDual.ofDual y).1.2),
    (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_rectangle_iff.mpr (by
      have := YoungDiagram.mem_rectangle_iff.mp
        ((YoungDiagram.mem_cells _).mp (OrderDual.ofDual y).2); omega))⟩
  left_inv x := by
    have hx := YoungDiagram.mem_rectangle_iff.mp ((YoungDiagram.mem_cells _).mp x.2)
    apply Subtype.ext; apply Prod.ext <;> simp only [OrderDual.ofDual_toDual] <;> omega
  right_inv y := by
    have hy := YoungDiagram.mem_rectangle_iff.mp
      ((YoungDiagram.mem_cells _).mp (OrderDual.ofDual y).2)
    apply OrderDual.ofDual.injective; apply Subtype.ext
    apply Prod.ext <;> simp only [OrderDual.ofDual_toDual] <;> omega
  map_rel_iff' := by
    intro a b
    have ha := YoungDiagram.mem_rectangle_iff.mp ((YoungDiagram.mem_cells _).mp a.2)
    have hb := YoungDiagram.mem_rectangle_iff.mp ((YoungDiagram.mem_cells _).mp b.2)
    change (r - 1 - b.1.1 ≤ r - 1 - a.1.1 ∧ c - 1 - b.1.2 ≤ c - 1 - a.1.2) ↔
      (a.1.1 ≤ b.1.1 ∧ a.1.2 ≤ b.1.2); omega

/-- Every descent-stratified `Order.linExtMajPoly` of a rectangle is palindromic around
`r * c * i`. -/
theorem linExtMajPoly_rectangle_palindromic (r c : ℕ)
    (π : Order.LinExt ↥(YoungDiagram.rectangle r c).cells) (i : ℕ) :
    (Order.linExtMajPoly π i).reflect (r * c * i) = Order.linExtMajPoly π i := by
  have h1 := linExtMajPoly_orderIso (rectangleOrderDualIso r c) π (linExtOrderDual π) i
  have h2 := linExtMajPoly_orderDual_reversal π (linExtOrderDual π) i
  have hc : Fintype.card ↥(YoungDiagram.rectangle r c).cells = r * c := by
    rw [Fintype.card_coe]; exact YoungDiagram.card_rectangle r c
  rw [h1, hc] at h2; exact h2.symm

/-- Descent-stratified tableau major-index polynomial `∑_{T ∈ SYT(μ), des(T) = i} X^{maj(T)}`. -/
noncomputable def sytMajPoly (μ : YoungDiagram) (i : ℕ) : Polynomial ℤ :=
  ∑ T ∈ Finset.univ.filter (fun T : TauCeti.StandardYoungTableau μ ↦ sytDescentCount T = i),
    (Polynomial.X : Polynomial ℤ) ^ sytMajorIndex T

theorem sytMajPoly_def (μ : YoungDiagram) (i : ℕ) : sytMajPoly μ i =
    ∑ T ∈ Finset.univ.filter (fun T : TauCeti.StandardYoungTableau μ ↦ sytDescentCount T = i),
      (Polynomial.X : Polynomial ℤ) ^ sytMajorIndex T := by rfl

/-- Evaluating `sytMajPoly μ i` at `1` counts standard Young tableaux of shape `μ` with `i`
descents. -/
theorem sytMajPoly_eval_one (μ : YoungDiagram) (i : ℕ) :
    (sytMajPoly μ i).eval 1 = ((Finset.univ.filter (fun T : TauCeti.StandardYoungTableau μ ↦
      sytDescentCount T = i)).card : ℤ) := eval_one_sum_X_pow _ _

/-- Total tableau major-index polynomial `∑_{T ∈ SYT(μ)} X^{maj(T)}`. -/
noncomputable def sytMajorIndexPoly (μ : YoungDiagram) : Polynomial ℤ :=
  ∑ T : TauCeti.StandardYoungTableau μ, (Polynomial.X : Polynomial ℤ) ^ sytMajorIndex T

theorem sytMajorIndexPoly_def (μ : YoungDiagram) : sytMajorIndexPoly μ =
    ∑ T : TauCeti.StandardYoungTableau μ, (Polynomial.X : Polynomial ℤ) ^ sytMajorIndex T := by rfl

/-- Evaluating `sytMajorIndexPoly μ` at `1` equals `TauCeti.standardCount μ`. -/
theorem sytMajorIndexPoly_eval_one (μ : YoungDiagram) :
    (sytMajorIndexPoly μ).eval 1 = (TauCeti.standardCount μ : ℤ) := by
  rw [sytMajorIndexPoly_def, eval_one_sum_X_pow, Finset.card_univ, TauCeti.standardCount_def]

/-- Conjugation reverses the descent-stratified tableau major-index polynomial. -/
theorem sytMajPoly_transpose_reversal {μ : YoungDiagram} (hμ : 0 < μ.card)
    {i : ℕ} (hi : i < μ.card) :
    sytMajPoly μ.transpose (μ.card - 1 - i) = (sytMajPoly μ i).reflect (μ.card.choose 2) := by
  rw [sytMajPoly_def, sytMajPoly_def, reflect_sum_X_pow]
  · refine Finset.sum_nbij' (fun T ↦ (TauCeti.StandardYoungTableau.transposeEquiv μ).symm T)
      (fun T ↦ TauCeti.StandardYoungTableau.transposeEquiv μ T) ?_ ?_
      (fun _ _ ↦ Equiv.apply_symm_apply _ _) (fun _ _ ↦ Equiv.symm_apply_apply _ _) ?_
    · intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      have hadd := sytDescentCount_transpose
        ((TauCeti.StandardYoungTableau.transposeEquiv μ).symm T)
      rw [Equiv.apply_symm_apply, hT] at hadd; omega
    · intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      have hadd := sytDescentCount_transpose T; rw [hT] at hadd; omega
    · intro T _
      have hadd := sytMajorIndex_transpose_add
        ((TauCeti.StandardYoungTableau.transposeEquiv μ).symm T)
      rw [Equiv.apply_symm_apply] at hadd; congr 1; omega
  · intro T _; rw [sytMajorIndex_eq_colReadingPerm]; exact Equiv.Perm.majorIndex_le_choose_two _

/-- Conjugation reverses the total tableau major-index polynomial around `choose μ.card 2`. -/
theorem sytMajorIndexPoly_transpose_reversal (μ : YoungDiagram) :
    sytMajorIndexPoly μ.transpose = (sytMajorIndexPoly μ).reflect (μ.card.choose 2) := by
  rw [sytMajorIndexPoly_def, sytMajorIndexPoly_def, reflect_sum_X_pow]
  · refine Fintype.sum_equiv (TauCeti.StandardYoungTableau.transposeEquiv μ).symm _ _ fun T ↦ ?_
    have hadd := sytMajorIndex_transpose_add
      ((TauCeti.StandardYoungTableau.transposeEquiv μ).symm T)
    rw [Equiv.apply_symm_apply] at hadd; congr 1; omega
  · intro T _; rw [sytMajorIndex_eq_colReadingPerm]; exact Equiv.Perm.majorIndex_le_choose_two _

/-! ### Section 5: `Order.LinExt.fin` Bridges for Single-Row and Single-Column Diagrams -/

/-- Order isomorphism between a single-row Young diagram (`μ.colLen 0 ≤ 1`) and `Fin μ.card`. -/
def singleRowCellsOrderIso (μ : YoungDiagram) (h : μ.colLen 0 ≤ 1) : ↥μ.cells ≃o Fin μ.card where
  toFun c := ⟨c.1.2, by
    rcases c with ⟨⟨i, j⟩, hc⟩; rw [YoungDiagram.card_eq_rowLen_of_colLen_le_one h]
    have hm := (YoungDiagram.mem_cells _).mp hc
    have hi : i < μ.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le j) hm)
    have hi0 : i = 0 := by omega
    subst hi0; exact YoungDiagram.mem_iff_lt_rowLen.mp hm⟩
  invFun k := ⟨(0, k.1), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr
    (by rw [← YoungDiagram.card_eq_rowLen_of_colLen_le_one h]; exact k.2))⟩
  left_inv c := by
    rcases c with ⟨⟨i, j⟩, hc⟩; have hi : i < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
      (μ.up_left_mem le_rfl (Nat.zero_le j) ((YoungDiagram.mem_cells _).mp hc))
    exact Subtype.ext (Prod.ext (by dsimp only; omega) rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' := by
    rintro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩
    have ha : i₁ < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
      (μ.up_left_mem le_rfl (Nat.zero_le j₁) ((YoungDiagram.mem_cells _).mp h₁))
    have hb : i₂ < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
      (μ.up_left_mem le_rfl (Nat.zero_le j₂) ((YoungDiagram.mem_cells _).mp h₂))
    change j₁ ≤ j₂ ↔ i₁ ≤ i₂ ∧ j₁ ≤ j₂; omega

/-- Order isomorphism between a single-column Young diagram (`μ.rowLen 0 ≤ 1`) and `Fin μ.card`. -/
def singleColCellsOrderIso (μ : YoungDiagram) (h : μ.rowLen 0 ≤ 1) : ↥μ.cells ≃o Fin μ.card :=
  (cellTransposeOrderIso μ).trans
    ((singleRowCellsOrderIso μ.transpose (by rwa [YoungDiagram.colLen_transpose])).trans
      ⟨finCongr μ.card_transpose, Iff.rfl⟩)

private theorem linExt_fin_val (n : ℕ) (π : Order.LinExt (Fin n)) (k : Fin n) :
    (π k : ℕ) = (k : ℕ) := by
  have hle : ∀ x : Fin n, (x : ℕ) ≤ (π x : ℕ) := fun x ↦
    (show StrictMono (fun y : Fin n ↦ Fin.cast (Fintype.card_fin n) (π y)) from
      fun _ _ hab ↦ show (π _ : ℕ) < (π _ : ℕ) from π.strictMono hab).id_le x
  have hsum : ∑ x : Fin n, (π x : ℕ) = ∑ x : Fin n, (x : ℕ) :=
    Fintype.sum_equiv (π.toEquiv.trans (finCongr (Fintype.card_fin n))) _ _ fun _ ↦ rfl
  exact ((Finset.sum_eq_sum_iff_of_le (fun x _ ↦ hle x)).mp hsum.symm k (Finset.mem_univ k)).symm

private theorem linExt_fin_unique (n : ℕ) (π : Order.LinExt (Fin n)) : π = Order.LinExt.fin n :=
  linExt_ext fun k ↦ by rw [linExt_fin_val n π k, linExt_fin_val n (Order.LinExt.fin n) k]

/-- Every linear extension of a single-row diagram equals the transport of `Order.LinExt.fin`. -/
theorem linExt_singleRow_eq_fin {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1)
    (π : Order.LinExt ↥μ.cells) :
    π = (linExtOrderIsoCongr (singleRowCellsOrderIso μ h)).symm (Order.LinExt.fin μ.card) :=
  (Equiv.eq_symm_apply _).mpr (linExt_fin_unique μ.card _)

/-- Every linear extension of a single-column diagram equals the transport of `Order.LinExt.fin`. -/
theorem linExt_singleCol_eq_fin {μ : YoungDiagram} (h : μ.rowLen 0 ≤ 1)
    (π : Order.LinExt ↥μ.cells) :
    π = (linExtOrderIsoCongr (singleColCellsOrderIso μ h)).symm (Order.LinExt.fin μ.card) :=
  (Equiv.eq_symm_apply _).mpr (linExt_fin_unique μ.card _)

/-- For `Fin n`, `Order.linExtMajPoly (Order.LinExt.fin n) i` is `1` at `i = 0` and `0` else. -/
theorem linExtMajPoly_fin (n i : ℕ) :
    Order.linExtMajPoly (Order.LinExt.fin n) i = if i = 0 then 1 else 0 := by
  rw [Order.linExtMajPoly_def]
  have huniv : (Finset.univ : Finset (Order.LinExt (Fin n))) = {Order.LinExt.fin n} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact linExt_fin_unique n σ
  rw [huniv, Finset.filter_singleton, Order.LinExt.relPerm_self, Equiv.Perm.descentCount_perm_one]
  rcases eq_or_ne i 0 with rfl | hi
  · simp [Order.LinExt.relPerm_self]
  · simp [hi, Ne.symm]

/-- `Order.linExtMajPoly` for any single-row diagram is `1` at `i = 0` and `0` otherwise. -/
theorem linExtMajPoly_singleRow {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1)
    (π : Order.LinExt ↥μ.cells) (i : ℕ) : Order.linExtMajPoly π i = if i = 0 then 1 else 0 := by
  rw [linExtMajPoly_orderIso (singleRowCellsOrderIso μ h).symm (Order.LinExt.fin μ.card) π i,
    linExtMajPoly_fin]

/-- `Order.linExtMajPoly` for any single-column diagram is `1` at `i = 0` and `0` otherwise. -/
theorem linExtMajPoly_singleCol {μ : YoungDiagram} (h : μ.rowLen 0 ≤ 1)
    (π : Order.LinExt ↥μ.cells) (i : ℕ) : Order.linExtMajPoly π i = if i = 0 then 1 else 0 := by
  rw [linExtMajPoly_orderIso (singleColCellsOrderIso μ h).symm (Order.LinExt.fin μ.card) π i,
    linExtMajPoly_fin]

/-! ### Section 6: Hook Shapes, Staircase Shapes, and Concrete Witnesses -/

/-- The hook Young diagram `(a, 1^b)` consisting of first row of length `a` and `b + 1` rows
when `1 ≤ a` (and empty when `a = 0`). -/
def hookDiagram (a b : ℕ) : YoungDiagram where
  cells := (Finset.range (b + 1) ×ˢ Finset.range a).filter fun c ↦ c.1 = 0 ∨ c.2 = 0
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi, hj⟩ hmem
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_range] at hmem ⊢
    exact ⟨⟨Nat.lt_of_le_of_lt hi hmem.1.1, Nat.lt_of_le_of_lt hj hmem.1.2⟩,
      hmem.2.elim (fun h ↦ Or.inl (Nat.le_zero.mp (h ▸ hi)))
        (fun h ↦ Or.inr (Nat.le_zero.mp (h ▸ hj)))⟩

/-- Definitional cell expansion of `hookDiagram`. -/
theorem hookDiagram_def (a b : ℕ) :
    (hookDiagram a b).cells =
      (Finset.range (b + 1) ×ˢ Finset.range a).filter fun c ↦ c.1 = 0 ∨ c.2 = 0 := by rfl

/-- Membership characterization for `hookDiagram`. -/
@[simp, grind =] theorem mem_hookDiagram {a b : ℕ} {c : ℕ × ℕ} :
    c ∈ hookDiagram a b ↔ c.1 < b + 1 ∧ c.2 < a ∧ (c.1 = 0 ∨ c.2 = 0) := by
  rw [← YoungDiagram.mem_cells, hookDiagram_def]; simp [and_assoc]

/-- Transposing `hookDiagram (a + 1) b` swaps arm and leg parameters. -/
theorem hookDiagram_transpose (a b : ℕ) :
    (hookDiagram (a + 1) b).transpose = hookDiagram (b + 1) a := by
  ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, mem_hookDiagram]; tauto

/-- Cell count of the nonempty hook diagram `hookDiagram (a + 1) b`. -/
@[simp] theorem card_hookDiagram_succ (a b : ℕ) : (hookDiagram (a + 1) b).card = a + b + 1 := by
  have hcells : (hookDiagram (a + 1) b).cells =
      (Finset.range (a + 1)).image (fun j ↦ (0, j)) ∪
        (Finset.range b).image (fun i ↦ (i + 1, 0)) := by
    ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, mem_hookDiagram, Finset.mem_union,
      Finset.mem_image, Finset.mem_range]; constructor
    · rintro ⟨hi, hj, rfl | rfl⟩
      · exact Or.inl ⟨j, hj, rfl⟩
      · rcases i with _ | i <;> [exact Or.inl ⟨0, hj, rfl⟩; exact Or.inr ⟨i, by omega, rfl⟩]
    · rintro (⟨k, hk, hp⟩ | ⟨k, hk, hp⟩) <;> rcases Prod.mk.inj hp with ⟨rfl, rfl⟩ <;> omega
  have hdisj : Disjoint ((Finset.range (a + 1)).image (fun j ↦ (0, j)))
      ((Finset.range b).image (fun i ↦ (i + 1, 0))) := Finset.disjoint_left.mpr fun c h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, hp⟩; exact Nat.succ_ne_zero _ (Prod.mk.inj hp).1
  rw [YoungDiagram.card, hcells, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.succ.inj (Prod.mk.inj h).1),
    Finset.card_range, Finset.card_range]; omega

private theorem syt_zero_zero_eq_zero {μ : YoungDiagram} (h : (0, 0) ∈ μ)
    (T : TauCeti.StandardYoungTableau μ) :
    (T ⟨(0, 0), (YoungDiagram.mem_cells _).mpr h⟩ : ℕ) = 0 := by
  have hpos : 0 < μ.card := Finset.card_pos.mpr ⟨(0, 0), (YoungDiagram.mem_cells _).mpr h⟩
  set c0 := T.toTableau.symm ⟨0, hpos⟩
  have hTc0 : (T c0 : ℕ) = 0 := by rw [← TauCeti.StandardYoungTableau.toTableau_apply]; simp [c0]
  by_cases heq : c0.1 = (0, 0)
  · have : c0 = ⟨(0, 0), (YoungDiagram.mem_cells _).mpr h⟩ := Subtype.ext heq; rw [← this, hTc0]
  · have hTlt : (T ⟨(0, 0), (YoungDiagram.mem_cells _).mpr h⟩ : ℕ) < (T c0 : ℕ) :=
      syt_strictMono T (lt_of_le_of_ne (Subtype.mk_le_mk.mpr (Prod.le_def.mpr
        ⟨Nat.zero_le _, Nat.zero_le _⟩)) (fun h' ↦ heq (congrArg Subtype.val h').symm))
    omega

private theorem hook_zero_mem (a b : ℕ) : (0, 0) ∈ hookDiagram (a + 1) b :=
  mem_hookDiagram.mpr ⟨Nat.zero_lt_succ b, Nat.zero_lt_succ a, Or.inl rfl⟩

private theorem hook_arm_mem (a b : ℕ) (j : Fin a) :
    (0, j.1 + 1) ∈ hookDiagram (a + 1) b :=
  mem_hookDiagram.mpr ⟨Nat.zero_lt_succ b, by omega, Or.inl rfl⟩

private theorem hook_leg_mem (a b : ℕ) (i : Fin b) :
    (i.1 + 1, 0) ∈ hookDiagram (a + 1) b :=
  mem_hookDiagram.mpr ⟨by omega, Nat.zero_lt_succ a, Or.inr rfl⟩

private def hookArmEmb {a b : ℕ}
    (T : TauCeti.StandardYoungTableau (hookDiagram (a + 1) b)) :
    Fin a ↪o Fin (a + b) := OrderEmbedding.ofStrictMono
  (fun j ↦ let c : ↥(hookDiagram (a + 1) b).cells :=
      ⟨(0, j.1 + 1), (YoungDiagram.mem_cells _).mpr (hook_arm_mem a b j)⟩
    ⟨(T c : ℕ) - 1, by
      have hlt := Nat.lt_of_lt_of_eq (T c).2 (card_hookDiagram_succ a b)
      have h0 := syt_zero_zero_eq_zero (hook_zero_mem a b) T
      have hgt : (T ⟨(0, 0), _⟩ : ℕ) < (T c : ℕ) :=
        T.row_strict (Nat.zero_lt_succ j.1) (hook_arm_mem a b j)
      omega⟩)
  (fun j₁ j₂ hj ↦ Fin.mk_lt_mk.mpr (by
    have h0 := syt_zero_zero_eq_zero (hook_zero_mem a b) T
    have h1 : (T ⟨(0, 0), _⟩ : ℕ) < (T ⟨(0, j₁.1 + 1), _⟩ : ℕ) :=
      T.row_strict (Nat.zero_lt_succ j₁.1) (hook_arm_mem a b j₁)
    have h2 : (T ⟨(0, j₁.1 + 1), _⟩ : ℕ) < (T ⟨(0, j₂.1 + 1), _⟩ : ℕ) :=
      T.row_strict (Nat.succ_lt_succ hj) (hook_arm_mem a b j₂)
    omega))

private def hookLegEmb {a b : ℕ}
    (T : TauCeti.StandardYoungTableau (hookDiagram (a + 1) b)) :
    Fin b ↪o Fin (a + b) := OrderEmbedding.ofStrictMono
  (fun i ↦ let c : ↥(hookDiagram (a + 1) b).cells :=
      ⟨(i.1 + 1, 0), (YoungDiagram.mem_cells _).mpr (hook_leg_mem a b i)⟩
    ⟨(T c : ℕ) - 1, by
      have hlt := Nat.lt_of_lt_of_eq (T c).2 (card_hookDiagram_succ a b)
      have h0 := syt_zero_zero_eq_zero (hook_zero_mem a b) T
      have hgt : (T ⟨(0, 0), _⟩ : ℕ) < (T c : ℕ) :=
        T.col_strict (Nat.zero_lt_succ i.1) (hook_leg_mem a b i)
      omega⟩)
  (fun i₁ i₂ hi ↦ Fin.mk_lt_mk.mpr (by
    have h0 := syt_zero_zero_eq_zero (hook_zero_mem a b) T
    have h1 : (T ⟨(0, 0), _⟩ : ℕ) < (T ⟨(i₁.1 + 1, 0), _⟩ : ℕ) :=
      T.col_strict (Nat.zero_lt_succ i₁.1) (hook_leg_mem a b i₁)
    have h2 : (T ⟨(i₁.1 + 1, 0), _⟩ : ℕ) < (T ⟨(i₂.1 + 1, 0), _⟩ : ℕ) :=
      T.col_strict (Nat.succ_lt_succ hi) (hook_leg_mem a b i₂)
    omega))

private theorem hookLegEmb_mem_compl {a b : ℕ}
    (T : TauCeti.StandardYoungTableau (hookDiagram (a + 1) b)) (i : Fin b) :
    hookLegEmb T i ∈ ((Finset.univ : Finset (Fin a)).image (hookArmEmb T))ᶜ := by
  rw [Finset.mem_compl, Finset.mem_image]; rintro ⟨j, _, hj⟩
  have hval : (T ⟨(0, j.1 + 1), (YoungDiagram.mem_cells _).mpr (hook_arm_mem a b j)⟩ : ℕ) - 1 =
      (T ⟨(i.1 + 1, 0), (YoungDiagram.mem_cells _).mpr (hook_leg_mem a b i)⟩ : ℕ) - 1 :=
    congrArg Fin.val hj
  have h0 := syt_zero_zero_eq_zero (hook_zero_mem a b) T
  have h1 : (T ⟨(0, 0), _⟩ : ℕ) < (T ⟨(0, j.1 + 1), _⟩ : ℕ) :=
    T.row_strict (Nat.zero_lt_succ j.1) (hook_arm_mem a b j)
  have h2 : (T ⟨(0, 0), _⟩ : ℕ) < (T ⟨(i.1 + 1, 0), _⟩ : ℕ) :=
    T.col_strict (Nat.zero_lt_succ i.1) (hook_leg_mem a b i)
  have hEq : T ⟨(0, j.1 + 1), (YoungDiagram.mem_cells _).mpr (hook_arm_mem a b j)⟩ =
      T ⟨(i.1 + 1, 0), (YoungDiagram.mem_cells _).mpr (hook_leg_mem a b i)⟩ := Fin.ext (by omega)
  have hceq := Prod.mk.inj (congrArg Subtype.val (T.injective hEq)); dsimp only at hceq; omega

private noncomputable def hookFill {a b : ℕ} (s : {s : Finset (Fin (a + b)) // s.card = a})
    (c : ↥(hookDiagram (a + 1) b).cells) :
    Fin (hookDiagram (a + 1) b).card :=
  let hsc : s.1ᶜ.card = b := by rw [Finset.card_compl, Fintype.card_fin, s.2]; omega
  if h0 : c.1 = (0, 0) then ⟨0, by rw [card_hookDiagram_succ]; omega⟩
  else if hr : c.1.1 = 0 then
    have hc := mem_hookDiagram.mp ((YoungDiagram.mem_cells _).mp c.2)
    have hjpos : 0 < c.1.2 := by by_contra h; exact h0 (Prod.ext hr (by omega))
    let v := s.1.orderEmbOfFin s.2 ⟨c.1.2 - 1, by omega⟩
    ⟨(v : ℕ) + 1, by rw [card_hookDiagram_succ]; have := v.2; omega⟩
  else
    have hc := mem_hookDiagram.mp ((YoungDiagram.mem_cells _).mp c.2)
    let v := s.1ᶜ.orderEmbOfFin hsc ⟨c.1.1 - 1, by omega⟩
    ⟨(v : ℕ) + 1, by rw [card_hookDiagram_succ]; have := v.2; omega⟩

private theorem arm_ne_leg_val {a b : ℕ} (s : {s : Finset (Fin (a + b)) // s.card = a})
    (hsc : s.1ᶜ.card = b) (i : Fin a) (j : Fin b) :
    (s.1.orderEmbOfFin s.2 i : ℕ) ≠ (s.1ᶜ.orderEmbOfFin hsc j : ℕ) := fun h ↦
  (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem s.1ᶜ hsc j))
    ((Fin.ext h : s.1.orderEmbOfFin s.2 i = s.1ᶜ.orderEmbOfFin hsc j) ▸
      Finset.orderEmbOfFin_mem s.1 s.2 i)

private theorem hookFill_injective {a b : ℕ} (s : {s : Finset (Fin (a + b)) // s.card = a}) :
    Function.Injective (hookFill s) := by
  have hsc : s.1ᶜ.card = b := by rw [Finset.card_compl, Fintype.card_fin, s.2]; omega
  intro c₁ c₂ hEq; have hval := congrArg Fin.val hEq
  have hc₁ := mem_hookDiagram.mp ((YoungDiagram.mem_cells _).mp c₁.2)
  have hc₂ := mem_hookDiagram.mp ((YoungDiagram.mem_cells _).mp c₂.2)
  by_cases h10 : c₁.1 = (0, 0) <;> by_cases h20 : c₂.1 = (0, 0)
  · exact Subtype.ext (h10.trans h20.symm)
  · simp only [hookFill, h10, h20, ↓reduceDIte] at hval; split_ifs at hval
  · simp only [hookFill, h10, h20, ↓reduceDIte] at hval; split_ifs at hval
  · by_cases h1r : c₁.1.1 = 0 <;> by_cases h2r : c₂.1.1 = 0 <;>
      simp only [hookFill, h10, h20, h1r, h2r, ↓reduceDIte] at hval
    · have hj₁ : 0 < c₁.1.2 := by by_contra h; exact h10 (Prod.ext h1r (by omega))
      have hj₂ : 0 < c₂.1.2 := by by_contra h; exact h20 (Prod.ext h2r (by omega))
      have hidx := congrArg Fin.val ((s.1.orderEmbOfFin s.2).injective
        (Fin.ext (by omega) : s.1.orderEmbOfFin s.2 ⟨c₁.1.2 - 1, by omega⟩ =
          s.1.orderEmbOfFin s.2 ⟨c₂.1.2 - 1, by omega⟩))
      exact Subtype.ext (Prod.ext (by omega) (by dsimp at hidx; omega))
    · have hj₁ : 0 < c₁.1.2 := by by_contra h; exact h10 (Prod.ext h1r (by omega))
      exact absurd (by omega) (arm_ne_leg_val s hsc ⟨c₁.1.2 - 1, by omega⟩ ⟨c₂.1.1 - 1, by omega⟩)
    · have hj₂ : 0 < c₂.1.2 := by by_contra h; exact h20 (Prod.ext h2r (by omega))
      exact absurd (by omega) (arm_ne_leg_val s hsc ⟨c₂.1.2 - 1, by omega⟩ ⟨c₁.1.1 - 1, by omega⟩)
    · have hidx := congrArg Fin.val ((s.1ᶜ.orderEmbOfFin hsc).injective
        (Fin.ext (by omega) : s.1ᶜ.orderEmbOfFin hsc ⟨c₁.1.1 - 1, by omega⟩ =
          s.1ᶜ.orderEmbOfFin hsc ⟨c₂.1.1 - 1, by omega⟩))
      exact Subtype.ext (Prod.ext (by dsimp at hidx; omega) (by omega))

private noncomputable def hookTableau {a b : ℕ}
    (s : {s : Finset (Fin (a + b)) // s.card = a}) :
    TauCeti.StandardYoungTableau (hookDiagram (a + 1) b) where
  toTableau := Equiv.ofBijective (hookFill s)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hookFill_injective s, by simp⟩)
  row_strict' := fun {i j₁ j₂} hj hcell ↦ by
    have hc := mem_hookDiagram.mp hcell
    have hi0 : i = 0 := by rcases hc.2.2 with h | h <;> omega
    subst hi0; have hj₂0 : (0, j₂) ≠ (0, 0) := fun h ↦ by have := (Prod.mk.inj h).2; omega
    change (hookFill s ⟨(0, j₁), _⟩ : ℕ) < (hookFill s ⟨(0, j₂), _⟩ : ℕ)
    by_cases hj₁0 : (0, j₁) = (0, 0)
    · simp [hookFill, hj₁0, hj₂0]
    · have hj₁pos : 0 < j₁ := by by_contra h0; exact hj₁0 (Prod.ext rfl (by omega))
      simp only [hookFill, hj₁0, hj₂0, ↓reduceDIte]
      exact Nat.succ_lt_succ ((s.1.orderEmbOfFin s.2).strictMono (Fin.mk_lt_mk.mpr (by omega)))
  col_strict' := fun {i₁ i₂ j} hi hcell ↦ by
    have hc := mem_hookDiagram.mp hcell
    have hj0 : j = 0 := by rcases hc.2.2 with h | h <;> omega
    subst hj0; have hi₂0 : (i₂, 0) ≠ (0, 0) := fun h ↦ by have := (Prod.mk.inj h).1; omega
    have hi₂r : i₂ ≠ 0 := by omega
    change (hookFill s ⟨(i₁, 0), _⟩ : ℕ) < (hookFill s ⟨(i₂, 0), _⟩ : ℕ)
    by_cases hi₁0 : (i₁, 0) = (0, 0)
    · simp [hookFill, hi₁0, hi₂0, hi₂r]
    · have hi₁r : i₁ ≠ 0 := fun h ↦ hi₁0 (Prod.ext h rfl)
      simp only [hookFill, hi₁0, hi₂0, hi₁r, hi₂r, ↓reduceDIte]
      have hsc : s.1ᶜ.card = b := by rw [Finset.card_compl, Fintype.card_fin, s.2]; omega
      exact Nat.succ_lt_succ ((s.1ᶜ.orderEmbOfFin hsc).strictMono (Fin.mk_lt_mk.mpr (by omega)))

/-- Explicit bijection between standard Young tableaux of hook shape `(a + 1, 1^b)` and
`a`-element subsets of `Fin (a + b)` (recording shifted arm labels). -/
noncomputable def sytHookDiagramEquivSubset (a b : ℕ) :
    TauCeti.StandardYoungTableau (hookDiagram (a + 1) b) ≃
      {s : Finset (Fin (a + b)) // s.card = a} where
  toFun T := ⟨Finset.univ.image (hookArmEmb T), by
    rw [Finset.card_image_of_injective _ (hookArmEmb T).injective, Finset.card_fin]⟩
  invFun := hookTableau
  left_inv T := by
    refine TauCeti.StandardYoungTableau.ext fun c ↦ Fin.ext ?_
    set s : Finset (Fin (a + b)) := Finset.univ.image (hookArmEmb T)
    have hs : s.card = a := by
      rw [Finset.card_image_of_injective _ (hookArmEmb T).injective, Finset.card_fin]
    have hsc : sᶜ.card = b := by rw [Finset.card_compl, Fintype.card_fin, hs]; omega
    have harm : s.orderEmbOfFin hs = hookArmEmb T := (Finset.orderEmbOfFin_unique' hs
      (fun j ↦ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)).symm
    have hleg : sᶜ.orderEmbOfFin hsc = hookLegEmb T :=
      (Finset.orderEmbOfFin_unique' hsc (hookLegEmb_mem_compl T)).symm
    have h0 := syt_zero_zero_eq_zero (hook_zero_mem a b) T
    have hc := mem_hookDiagram.mp ((YoungDiagram.mem_cells _).mp c.2)
    change (hookFill ⟨s, hs⟩ c : ℕ) = (T c : ℕ)
    by_cases hc0 : c.1 = (0, 0)
    · simp only [hookFill, hc0, ↓reduceDIte]
      have : c = ⟨(0, 0), (YoungDiagram.mem_cells _).mpr (hook_zero_mem a b)⟩ := Subtype.ext hc0
      rw [this, h0]
    · by_cases hcr : c.1.1 = 0 <;> simp only [hookFill, hc0, hcr, ↓reduceDIte]
      · have hjpos : 0 < c.1.2 := by by_contra h; exact hc0 (Prod.ext hcr (by omega))
        have hce : c = ⟨(0, (c.1.2 - 1) + 1),
            (YoungDiagram.mem_cells _).mpr (hook_arm_mem a b ⟨c.1.2 - 1, by omega⟩)⟩ :=
          Subtype.ext (Prod.ext hcr (by dsimp; omega))
        have hval := congrArg (fun e : Fin a ↪o Fin (a + b) ↦ (e ⟨c.1.2 - 1, by omega⟩ : ℕ)) harm
        have hgt : (T ⟨(0, 0), _⟩ : ℕ) < (T ⟨(0, (c.1.2 - 1) + 1), _⟩ : ℕ) :=
          T.row_strict (Nat.zero_lt_succ _) (hook_arm_mem a b ⟨c.1.2 - 1, by omega⟩)
        change (s.orderEmbOfFin hs ⟨c.1.2 - 1, by omega⟩ : ℕ) + 1 = (T c : ℕ)
        rw [hval]; change (T ⟨(0, (c.1.2 - 1) + 1), _⟩ : ℕ) - 1 + 1 = (T c : ℕ)
        rw [← hce] at hgt ⊢; omega
      · have hc2 : c.1.2 = 0 := by rcases hc.2.2 with h | h <;> omega
        have hce : c = ⟨((c.1.1 - 1) + 1, 0),
            (YoungDiagram.mem_cells _).mpr (hook_leg_mem a b ⟨c.1.1 - 1, by omega⟩)⟩ :=
          Subtype.ext (Prod.ext (by dsimp; omega) hc2)
        have hval := congrArg (fun e : Fin b ↪o Fin (a + b) ↦ (e ⟨c.1.1 - 1, by omega⟩ : ℕ)) hleg
        have hgt : (T ⟨(0, 0), _⟩ : ℕ) < (T ⟨((c.1.1 - 1) + 1, 0), _⟩ : ℕ) :=
          T.col_strict (Nat.zero_lt_succ _) (hook_leg_mem a b ⟨c.1.1 - 1, by omega⟩)
        change (sᶜ.orderEmbOfFin hsc ⟨c.1.1 - 1, by omega⟩ : ℕ) + 1 = (T c : ℕ)
        rw [hval]; change (T ⟨((c.1.1 - 1) + 1, 0), _⟩ : ℕ) - 1 + 1 = (T c : ℕ)
        rw [← hce] at hgt ⊢; omega
  right_inv s := by
    have hArm : ∀ j : Fin a, hookArmEmb (hookTableau s) j = s.1.orderEmbOfFin s.2 j := fun j ↦ by
      apply Fin.ext
      have hj0 : (0, j.1 + 1) ≠ (0, 0) := fun h ↦ Nat.succ_ne_zero _ (Prod.mk.inj h).2
      change ((hookFill s ⟨(0, j.1 + 1), _⟩ : ℕ) - 1) = (s.1.orderEmbOfFin s.2 j : ℕ)
      simp [hookFill, hj0]
    apply Subtype.ext; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨j, rfl⟩; rw [hArm j]; exact Finset.orderEmbOfFin_mem s.1 s.2 j
    · intro hx; rcases (Finset.range_orderEmbOfFin s.1 s.2 ▸ hx :
        x ∈ Set.range (s.1.orderEmbOfFin s.2)) with ⟨j, rfl⟩; exact ⟨j, hArm j⟩

/-- **Hook-shape standard Young tableau count**: `standardCount (hookDiagram (a + 1) b)` equals
`(a + b).choose a`. -/
theorem standardCount_hookDiagram (a b : ℕ) :
    TauCeti.standardCount (hookDiagram (a + 1) b) = (a + b).choose a := by
  rw [TauCeti.standardCount_def, Fintype.card_congr (sytHookDiagramEquivSubset a b)]
  refine (Fintype.card_congr (α := {s : Finset (Fin (a + b)) // s.card = a})
    (β := (Finset.powersetCard a (Finset.univ : Finset (Fin (a + b)))))
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }).trans ?_
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

/-- Number of linear extensions of a hook Young diagram cell poset. -/
theorem card_linExt_hookDiagram (a b : ℕ) :
    Fintype.card (Order.LinExt ↥(hookDiagram (a + 1) b).cells) = (a + b).choose a :=
  (card_linExt_youngCells_eq_standardCount _).trans (standardCount_hookDiagram a b)

/-- Closed product formula for the hook lengths of `YoungDiagram.staircase p`. -/
theorem prod_hookLength_staircase (p : ℕ) :
    ∏ c ∈ (YoungDiagram.staircase p).cells, (YoungDiagram.staircase p).hookLength c =
      ∏ k ∈ Finset.range p, (2 * k + 1) ^ (p - k) := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun c : ℕ × ℕ ↦ c.1 + c.2) (t := Finset.range p)
    (fun c hc ↦ Finset.mem_range.mpr
      (YoungDiagram.mem_staircase_iff.mp ((YoungDiagram.mem_cells _).mp hc)))]
  have hinner : ∀ s ∈ Finset.range p,
      ∏ c ∈ (YoungDiagram.staircase p).cells with c.1 + c.2 = s,
        (YoungDiagram.staircase p).hookLength c = (2 * (p - 1 - s) + 1) ^ (s + 1) := by
    intro s hs; rw [Finset.mem_range] at hs
    rw [Finset.prod_congr rfl (g := fun _ ↦ 2 * (p - 1 - s) + 1) (fun c hc ↦ by
      rcases Finset.mem_filter.mp hc with ⟨hcm, hsum⟩
      rw [YoungDiagram.hookLength_staircase ((YoungDiagram.mem_cells _).mp hcm)]; omega),
      Finset.prod_const]
    have heq : (YoungDiagram.staircase p).cells.filter (fun c ↦ c.1 + c.2 = s) =
        (Finset.range (s + 1)).image fun i ↦ (i, s - i) := by
      ext ⟨i, j⟩; simp only [Finset.mem_filter, YoungDiagram.mem_cells,
        YoungDiagram.mem_staircase_iff, Finset.mem_image, Finset.mem_range]; constructor
      · rintro ⟨_, hij⟩; exact ⟨i, by omega, Prod.ext rfl (by omega)⟩
      · rintro ⟨k, hk, hp⟩; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact ⟨by omega, by omega⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_range]
  rw [Finset.prod_congr rfl hinner, ← Finset.prod_range_reflect (fun k ↦ (2 * k + 1) ^ (p - k)) p]
  exact Finset.prod_congr rfl fun s hs ↦ by rw [Finset.mem_range] at hs; congr 1; omega

/-- **Thrall's staircase SYT multiplicative identity**. -/
theorem standardCount_staircase_mul_prod_odd (p : ℕ) :
    TauCeti.standardCount (YoungDiagram.staircase p) *
        ∏ k ∈ Finset.range p, (2 * k + 1) ^ (p - k) = ((p + 1).choose 2).factorial := by
  rw [← prod_hookLength_staircase p, ← YoungDiagram.card_staircase_eq_choose p]
  exact TauCeti.standardCount_mul_prod_hookLength (YoungDiagram.staircase p)

/-- **Thrall's staircase SYT formula** as an exact natural-number quotient. -/
theorem standardCount_staircase (p : ℕ) :
    TauCeti.standardCount (YoungDiagram.staircase p) =
      ((p + 1).choose 2).factorial / ∏ k ∈ Finset.range p, (2 * k + 1) ^ (p - k) := by
  rw [← prod_hookLength_staircase p, ← YoungDiagram.card_staircase_eq_choose p]
  exact TauCeti.standardCount_eq_factorial_div_prod_hookLength (YoungDiagram.staircase p)

/-- Every staircase Young diagram has a palindromic total tableau major-index polynomial. -/
theorem sytMajorIndexPoly_staircase_palindromic (p : ℕ) :
    (sytMajorIndexPoly (YoungDiagram.staircase p)).reflect
        ((YoungDiagram.staircase p).card.choose 2) =
      sytMajorIndexPoly (YoungDiagram.staircase p) := by
  rw [← sytMajorIndexPoly_transpose_reversal, YoungDiagram.staircase_transpose]

/-! ### Concrete Non-Degenerate Positive and Negative Witnesses -/

/-- Positive and negative witness on `(2, 1)`, `(3, 2, 1)`, `(3, 1)`, and `hookDiagram 3 2`. -/
theorem staircase_hook_witness :
    TauCeti.standardCount (YoungDiagram.staircase 2) = 2 ∧
      TauCeti.standardCount (YoungDiagram.staircase 3) = 16 ∧
      TauCeti.standardCount (hookDiagram 3 1) = 3 ∧
      TauCeti.standardCount (hookDiagram 3 2) = 6 ∧
      TauCeti.standardCount (hookDiagram 3 2) ≠ TauCeti.standardCount (hookDiagram 3 1) := by
  rw [standardCount_staircase 2, standardCount_staircase 3,
    standardCount_hookDiagram 2 1, standardCount_hookDiagram 2 2]; decide

/-- Positive and negative witness on `(2, 1)` (`staircase 2`): `Order.linExtMajPoly` differs
strictly from its transpose–dual reversal at `i = 1`, with `X^2` versus `X`. -/
theorem linExtMajPoly_twoOne_witness :
    ∃ (π : Order.LinExt ↥(YoungDiagram.staircase 2).cells)
      (πDual : Order.LinExt (OrderDual ↥(YoungDiagram.staircase 2).transpose.cells)),
      Order.linExtMajPoly π 0 = 1 ∧ Order.linExtMajPoly π 1 = Polynomial.X ^ 2 ∧
        Order.linExtMajPoly πDual 1 = Polynomial.X ∧
        Order.linExtMajPoly πDual 1 ≠ Order.linExtMajPoly π 1 := by
  open TauCeti.StandardYoungTableau YoungDiagram in
  let μ := staircase 2
  let π := sytEquivYoungPosetLinExt μ (rowSuperstandard μ)
  let σ := sytEquivYoungPosetLinExt μ (colSuperstandard μ)
  have hπσ : π ≠ σ := fun h ↦ rowSuperstandard_ne_colSuperstandard
    (by rw [rowLen_staircase]; decide) (by rw [colLen_staircase]; decide)
    ((sytEquivYoungPosetLinExt μ).injective h)
  have huniv : (Finset.univ : Finset (Order.LinExt ↥μ.cells)) = {π, σ} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_pair hπσ, Finset.card_univ, card_linExt_youngCells_eq_standardCount,
        standardCount_staircase 2]; decide)).symm
  have hcardμ : Fintype.card ↥μ.cells = 3 := by rw [Fintype.card_coe]; exact card_staircase 2
  have hdes_σ : (π.relPerm σ).descentCount = 1 ∧ (π.relPerm σ).majorIndex = 2 := by
    let mkC : (p : ℕ × ℕ) → p.1 + p.2 < 2 → ↥μ.cells := fun p h ↦
      ⟨p, (mem_cells _).mpr (mem_staircase_iff.mpr h)⟩
    let c00 := mkC (0, 0) (by decide); let c01 := mkC (0, 1) (by decide)
    let c10 := mkC (1, 0) (by decide)
    have hπv : (π c00 : ℕ) = 0 ∧ (π c01 : ℕ) = 1 ∧ (π c10 : ℕ) = 2 := by
      simp [π, μ, c00, c01, c10, mkC, rowSuperstandard_apply_val, readingIndex_def]
    have hσv : (σ c00 : ℕ) = 0 ∧ (σ c10 : ℕ) = 1 ∧ (σ c01 : ℕ) = 2 := by
      simp [σ, μ, c00, c01, c10, mkC, colSuperstandard_apply_val, readingIndex_def]
    have hw_val : ∀ k : Fin (Fintype.card ↥μ.cells),
        (π.relPerm σ k : ℕ) = if (k : ℕ) = 0 then 0 else if (k : ℕ) = 1 then 2 else 1 := by
      intro k; rw [Order.LinExt.relPerm_apply]; have hk3 : (k : ℕ) < 3 := hcardμ ▸ k.2
      have hsy : ∀ c : ↥μ.cells, (σ c : ℕ) = (k : ℕ) → σ.toEquiv.symm k = c := fun c h ↦
        σ.toEquiv.injective (by simp only [Equiv.apply_symm_apply]; exact Fin.ext h.symm)
      rcases (by omega : (k : ℕ) = 0 ∨ (k : ℕ) = 1 ∨ (k : ℕ) = 2) with h | h | h
      · rw [hsy c00 (by rw [hσv.1, h]), hπv.1]; simp [h]
      · rw [hsy c10 (by rw [hσv.2.1, h]), hπv.2.2]; simp [h]
      · rw [hsy c01 (by rw [hσv.2.2, h]), hπv.2.1]; simp [h]
    have hset : (π.relPerm σ).descentSet = {⟨1, by omega⟩} := by
      ext j; rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff, Finset.mem_singleton]
      have hj3 : (j : ℕ) < 3 := hcardμ ▸ j.2; constructor
      · rintro ⟨hj1, hlt⟩
        have hlt' : (π.relPerm σ ⟨(j : ℕ) + 1, hj1⟩ : ℕ) < (π.relPerm σ j : ℕ) := hlt
        rw [hw_val, hw_val] at hlt'; apply Fin.ext; dsimp at hlt' ⊢; split_ifs at hlt' <;> omega
      · rintro rfl; refine ⟨by dsimp; omega, ?_⟩
        change (π.relPerm σ ⟨2, by omega⟩ : ℕ) < (π.relPerm σ ⟨1, by omega⟩ : ℕ)
        rw [hw_val, hw_val]; simp
    rw [Equiv.Perm.descentCount_def, Equiv.Perm.majorIndex_def, hset]; simp
  have hW0 : Order.linExtMajPoly π 0 = 1 := by
    rw [Order.linExtMajPoly_def, huniv]
    simp [Finset.filter_insert, Finset.filter_singleton, Order.LinExt.relPerm_self, hdes_σ.1]
  have hW1 : Order.linExtMajPoly π 1 = Polynomial.X ^ 2 := by
    rw [Order.linExtMajPoly_def, huniv]
    simp [Finset.filter_insert, Finset.filter_singleton, Order.LinExt.relPerm_self,
      hdes_σ.1, hdes_σ.2]
  let πDual := linExtOrderDual (linExtOrderIsoCongr (cellTransposeOrderIso μ) π)
  have hW1Dual : Order.linExtMajPoly πDual 1 = Polynomial.X := by
    rw [linExtMajPoly_transpose_reversal μ π πDual 1, hW1]
    have hc : μ.card * 1 = 3 := by rw [card_staircase 2]
    rw [hc, Polynomial.reflect_monomial, Polynomial.revAt_le (by omega)]; norm_num
  refine ⟨π, πDual, hW0, hW1, hW1Dual, ?_⟩
  rw [hW1, hW1Dual]; intro heq
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) heq; simp at hcoeff

/-- Positive and negative witness on the skew shape `(4, 3, 2) / (2, 1, 1)` of size `5`. -/
theorem skew_fourThreeTwo_witness :
    let inner := YoungDiagram.ofRowLens [2, 1, 1] (by decide)
    let outer := YoungDiagram.ofRowLens [4, 3, 2] (by decide)
    inner ≤ outer ∧ (0, 2) ∈ outer.cells \ inner.cells ∧ (0, 0) ∉ outer.cells \ inner.cells ∧
      Fintype.card (Order.LinExt {c : ℕ × ℕ // c ∈ outer.cells \ inner.cells}) =
        inner.skewStandardCount outer ∧ 0 < inner.skewStandardCount outer ∧
      ∃ T : TauCeti.SkewStandardYoungTableau inner outer,
        skewSytDescentCount (TauCeti.SkewStandardYoungTableau.transposeEquiv inner outer T) +
          skewSytDescentCount T = 4 ∧
        skewSytMajorIndex (TauCeti.SkewStandardYoungTableau.transposeEquiv inner outer T) +
          skewSytMajorIndex T = 10 := by
  intro inner outer
  have hle : inner ≤ outer := fun c hc ↦ (YoungDiagram.mem_cells _).mp
    (by have hc' : c ∈ inner.cells := (YoungDiagram.mem_cells _).mpr hc; revert c; decide)
  have hcard_in : inner.card = 4 := by decide
  have hcard_out : outer.card = 9 := by decide
  refine ⟨hle, by decide, by decide, card_linExt_skewCells_eq_skewStandardCount hle,
    YoungDiagram.skewStandardCount_pos_iff.mpr hle,
    YoungDiagram.rowSuperstandardSkew hle, ?_, ?_⟩
  · rw [skewSytDescentCount_transpose, hcard_out, hcard_in]
  · rw [skewSytMajorIndex_transpose_add, hcard_out, hcard_in]; decide

end Combinatorics.YoungTableauPPartInterop
