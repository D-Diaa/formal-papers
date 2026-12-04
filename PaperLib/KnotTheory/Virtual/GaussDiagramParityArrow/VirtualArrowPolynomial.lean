/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Virtual.GaussDiagramParityArrow.ArrowTangleTransfer
public import PaperLib.KnotTheory.Virtual.GaussDiagramParityArrow.VirtualParityArrow
public import Mathlib.Algebra.MvPolynomial.Eval

import PaperLib.KnotTheory.Virtual.GaussDiagramParityArrow.ArrowInvariantInvariance
import PaperLib.KnotTheory.Virtual.GaussDiagramParityArrow.ArrowReidemeisterMoves
import PaperLib.KnotTheory.Virtual.GaussDiagramParityArrow.VirtualArrowInvariant
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Iterate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Virtual Knot Invariants: Index Polynomial, Manturov Parity, and Arrow Polynomial

This module synthesizes three invariants on `1`-component closed-circle Gauss diagrams modulo
closed-`S¹` Reidemeister equivalence, proved unconditionally under standard Lean axioms:

1. **Henrich--Turaev Index Polynomial and Kauffman Odd Writhe**
   (`PaperLib.KnotTheory.Virtual.henrichTuraev_oddWrithe_virtualInv`): closed-`S¹` invariance,
   specializations `W_D(1) = 0` and `W_D(-1) = -2 w_odd(D)` on well-formed diagrams, mirror and
   orientation-reversal symmetries, and separation of the virtual trefoil `K_{3.1}` from both its
   mirror image and the unknot `∅`.
2. **Manturov Gaussian Parity Projection Functor**
   (`PaperLib.KnotTheory.Virtual.manturovGaussianParity_projectionFunctor`): verification of all
   five Manturov parity axioms for `gaussianParity`, functorial invariance of the parity projection
   `Π(D)` under closed-`S¹` Reidemeister equivalence, and vanishing on `∅` and `K_{3.1}`.
3. **Dye--Kauffman--Miyazawa Arrow Polynomial and Kishino Knot**
   (`PaperLib.KnotTheory.Virtual.arrowPoly_eq_of_closedCircleReidemeisterEquiv`,
   `PaperLib.KnotTheory.Virtual.jonesBracketSpecialization`,
   `PaperLib.KnotTheory.Virtual.arrowPoly_virtualTrefoilDiagram`,
   `PaperLib.KnotTheory.Virtual.jonesBracketSpecialization_virtualTrefoilDiagram`,
   `PaperLib.KnotTheory.Virtual.kishinoDiagram`,
   `PaperLib.KnotTheory.Virtual.dyeKauffmanMiyazawa_arrowPoly_kishino`): closed-`S¹` invariance of
   `arrowPoly`, its Kauffman bracket specialization `J_D(A)` matching `A⁻⁴ + A⁻⁶ - A⁻¹⁰` on
   `K_{3.1}`, and nontrivial detection of the Kishino knot despite vanishing odd writhe, index
   polynomial, and Kauffman bracket specialization.

## Main definitions

* `PaperLib.KnotTheory.Virtual.jonesBracketSpecialization`: normalized Kauffman bracket
  specialization `J_D(A) = ⟨D⟩_A|_{K_c = 1} ∈ ℤ[A, A⁻¹]`.
* `PaperLib.KnotTheory.Virtual.kishinoDiagram`: closed `1`-component Gauss diagram of the Kishino
  virtual knot.

## Main results

* `PaperLib.KnotTheory.Virtual.henrichTuraev_oddWrithe_virtualInv`: invariance, evaluations,
  symmetries, and virtual trefoil separation for the Henrich--Turaev index polynomial and odd
  writhe.
* `PaperLib.KnotTheory.Virtual.manturovGaussianParity_projectionFunctor`: Manturov's five parity
  axioms and closed-`S¹` functoriality of the parity projection `Π(D)`.
* `PaperLib.KnotTheory.Virtual.arrowPoly_eq_of_closedCircleReidemeisterEquiv`: closed-`S¹`
  Reidemeister invariance of `arrowPoly`.
* `PaperLib.KnotTheory.Virtual.jonesBracketSpecialization_def`,
  `PaperLib.KnotTheory.Virtual.jonesBracketSpecialization_eq_of_closedCircleReidemeisterEquiv`,
  `PaperLib.KnotTheory.Virtual.jonesBracketSpecialization_empty`: defining formula, invariance, and
  normalization of `jonesBracketSpecialization`.
* `PaperLib.KnotTheory.Virtual.arrowPoly_virtualTrefoilDiagram`,
  `PaperLib.KnotTheory.Virtual.jonesBracketSpecialization_virtualTrefoilDiagram`: exact arrow
  polynomial `A⁻⁴ + (A⁻⁶ - A⁻¹⁰) K₁` and bracket `A⁻⁴ + A⁻⁶ - A⁻¹⁰` on `K_{3.1}`.
* `PaperLib.KnotTheory.Virtual.kishinoDiagram_def`,
  `PaperLib.KnotTheory.Virtual.dyeKauffmanMiyazawa_arrowPoly_kishino`: vanishing of odd writhe,
  index polynomial, and bracket specialization alongside nontrivial arrow polynomial and
  unknot separation for the Kishino knot.

## References

* A. Henrich, *A sequence of degree one Vassiliev invariants for virtual knots*, J. Knot Theory
  Ramifications **19** (2010), no. 4, 461–487.
* V. Turaev, *Virtual strings*, Ann. Inst. Fourier (Grenoble) **54** (2004), no. 7, 2455–2525.
* L. H. Kauffman, *Virtual knot theory*, European J. Combin. **20** (1999), no. 7, 663–690.
* L. H. Kauffman, *A self-linking invariant of virtual knots*, Fund. Math. **184** (2004), 135–158.
* V. O. Manturov, *Parity in knot theory*, Mat. Sb. **201** (2010), no. 5, 65–110; English
  transl. in Sb. Math. **201** (2010), 693–733.
* H. A. Dye and L. H. Kauffman, *Virtual crossing number and the arrow polynomial*, J. Knot Theory
  Ramifications **18** (2009), no. 10, 1335–1356.
* Y. Miyazawa, *A multi-variable polynomial invariant for virtual knots and links*, J. Knot Theory
  Ramifications **17** (2008), no. 11, 1311–1326.
* T. Kishino and S. Satoh, *A note on non-classical virtual knots*, J. Knot Theory Ramifications
  **13** (2004), no. 7, 845–856.

## Tags

virtual knot, Gauss diagram, index polynomial, odd writhe, Manturov parity, arrow polynomial,
Kauffman bracket, Kishino knot
-/

public section

namespace PaperLib.KnotTheory.Virtual

open _root_.KnotTheory _root_.KnotTheory.Virtual

/-! ### Part 1: Henrich--Turaev Index Polynomial Package -/

private lemma not_closedCircleReidemeisterEquiv_of_indexPoly_eval_neg_one_ne
    {D₁ D₂ : GaussDiagram 1}
    (hne : LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) (indexPoly D₁) ≠
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) (indexPoly D₂)) :
    ¬ClosedCircleReidemeisterEquiv D₁ D₂ := fun heq ↦
  hne (congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1))
    (indexPoly_eq_of_closedCircleReidemeisterEquiv heq))

/-- Closed-`S¹` Reidemeister invariance, specializations, mirror/reversal symmetries, and
virtual trefoil separation for the Henrich--Turaev index polynomial and odd writhe. -/
theorem henrichTuraev_oddWrithe_virtualInv :
    (∀ {D D' : GaussDiagram 1}, ClosedCircleReidemeisterEquiv D D' →
      indexPoly D = indexPoly D') ∧
    (∀ D : GaussDiagram 1, LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (indexPoly D) = 0) ∧
    (∀ {D : GaussDiagram 1}, D.IsWellFormed →
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) (indexPoly D) = -2 * oddParityWrithe D) ∧
    (∀ D : GaussDiagram 1,
      indexPoly (mirrorDiagram D) = -LaurentPolynomial.invert (indexPoly D)) ∧
    (∀ {D : GaussDiagram 1}, D.IsWellFormed →
      indexPoly (reverseDiagram D) = LaurentPolynomial.invert (indexPoly D)) ∧
    indexPoly virtualTrefoilDiagram =
      LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 ∧
    ¬ClosedCircleReidemeisterEquiv virtualTrefoilDiagram (mirrorDiagram virtualTrefoilDiagram) ∧
    ¬ClosedCircleReidemeisterEquiv virtualTrefoilDiagram ∅ := by
  -- Step 1: Evaluate the crossing indices and index polynomial of the virtual trefoil.
  have hvt : indexPoly virtualTrefoilDiagram =
      LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 := by
    let a₀ : GaussArrow 1 := ⟨0, 0, 0, 2, true⟩
    let a₁ : GaussArrow 1 := ⟨0, 1, 0, 3, true⟩
    have ha_ne : a₀ ≠ a₁ := by decide
    have hvt_ins : virtualTrefoilDiagram = insert a₀ (insert a₁ ∅) := rfl
    have ha₀_not : a₀ ∉ insert a₁ (∅ : GaussDiagram 1) := by simp [ha_ne]
    have ha₁_not : a₁ ∉ (∅ : GaussDiagram 1) := by simp
    have hi₀ : crossingIndex a₀ virtualTrefoilDiagram = 1 := by
      rw [hvt_ins, crossingIndex_def, Finset.erase_insert ha₀_not, Finset.sum_insert ha₁_not,
        Finset.sum_empty, add_zero, inForwardArc_def, inForwardArc_def]
      decide
    have hi₁ : crossingIndex a₁ virtualTrefoilDiagram = -1 := by
      rw [hvt_ins, crossingIndex_def, Finset.erase_insert_of_ne ha_ne,
        Finset.erase_insert ha₁_not, Finset.sum_insert (Finset.notMem_empty a₀),
        Finset.sum_empty, add_zero, inForwardArc_def, inForwardArc_def]
      decide
    rw [indexPoly_def, hvt_ins, Finset.sum_insert ha₀_not, Finset.sum_insert ha₁_not,
      Finset.sum_empty, add_zero, ← hvt_ins, hi₀, hi₁]
    simp only [a₀, a₁, GaussArrow.signInt_def, ↓reduceIte, one_zsmul]
    ring
  -- Step 2: Separate the virtual trefoil from its mirror and from `∅` at `T = -1`.
  have heval_vt : LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) (indexPoly virtualTrefoilDiagram) =
      -4 := by
    rw [hvt]
    simp only [map_sub, map_add, LaurentPolynomial.eval₂_T, map_ofNat]
    norm_num
  have hnot_mirror : ¬ClosedCircleReidemeisterEquiv virtualTrefoilDiagram
      (mirrorDiagram virtualTrefoilDiagram) := by
    have hm : indexPoly (mirrorDiagram virtualTrefoilDiagram) =
        -(LaurentPolynomial.T (-1) + LaurentPolynomial.T 1 - 2) := by
      rw [indexPoly_mirrorDiagram, hvt, map_sub, map_add, LaurentPolynomial.invert_T,
        LaurentPolynomial.invert_T, neg_neg, map_ofNat]
    refine not_closedCircleReidemeisterEquiv_of_indexPoly_eval_neg_one_ne ?_
    rw [heval_vt, hm]
    simp only [map_neg, map_sub, map_add, LaurentPolynomial.eval₂_T, map_ofNat]
    norm_num
  have hnot_unknot : ¬ClosedCircleReidemeisterEquiv virtualTrefoilDiagram ∅ := by
    refine not_closedCircleReidemeisterEquiv_of_indexPoly_eval_neg_one_ne ?_
    rw [heval_vt, indexPoly_empty, map_zero]
    norm_num
  exact ⟨fun h ↦ indexPoly_eq_of_closedCircleReidemeisterEquiv h, eval_one_indexPoly,
    fun hD ↦ eval_neg_one_indexPoly hD, indexPoly_mirrorDiagram,
    fun hD ↦ indexPoly_reverseDiagram hD, hvt, hnot_mirror, hnot_unknot⟩

/-! ### Part 2: Manturov's Gaussian Parity Projection Functor -/

/-- Manturov's Gaussian parity axioms and functoriality of the parity projection `Π(D)` modulo
closed-`S¹` Reidemeister equivalence. -/
theorem manturovGaussianParity_projectionFunctor :
    IsManturovParity gaussianParity ∧
    (∀ {D D' : GaussDiagram 1}, ClosedCircleReidemeisterEquiv D D' →
      ClosedCircleReidemeisterEquiv (parityProjection D) (parityProjection D')) ∧
    parityProjection (∅ : GaussDiagram 1) = ∅ ∧
    parityProjection virtualTrefoilDiagram = ∅ := by
  refine ⟨isManturovParity_gaussianParity,
    fun h ↦ parityProjection_eqv_of_closedCircleReidemeisterEquiv h, parityProjection_empty, ?_⟩
  have hvt :
      virtualTrefoilDiagram = ({⟨0, 0, 0, 2, true⟩, ⟨0, 1, 0, 3, true⟩} : GaussDiagram 1) := rfl
  rw [parityProjection_def, hvt]
  ext a
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
    iff_false, not_and]
  rintro (rfl | rfl) <;> simp only [gaussianParity_def] <;> decide

/-! ### Part 3: Arrow Polynomial Invariance and Kauffman Bracket Specialization -/

/-- Closed-`S¹` Reidemeister invariance of the Dye--Kauffman--Miyazawa arrow polynomial
`arrowPoly`. -/
theorem arrowPoly_eq_of_closedCircleReidemeisterEquiv {D D' : GaussDiagram 1}
    (h : ClosedCircleReidemeisterEquiv D D') : arrowPoly D = arrowPoly D' := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | ofBased hb =>
    induction hb with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | omega1 h₁ => exact (arrowPoly_omega1 h₁).symm
    | omega2 h₂ => exact (arrowPoly_omega2 h₂).symm
    | omega3 h₃ => exact arrowPoly_omega3 h₃
    | reparam hf => exact (arrowPoly_reparamDiagram hf _).symm
  | cyclicShift hsh => exact (arrowPoly_cyclicBasepointShift hsh).symm

/-- Normalized Kauffman bracket polynomial `⟨D⟩_A|_{K_c = 1} ∈ ℤ[A, A⁻¹]` obtained by
specializing every arrow variable `K_c` to `1`. -/
noncomputable def jonesBracketSpecialization (D : GaussDiagram 1) : LaurentPolynomial ℤ :=
  MvPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (fun _ ↦ 1) (arrowPoly D)

/-- Definitional formula for `jonesBracketSpecialization D`. -/
lemma jonesBracketSpecialization_def (D : GaussDiagram 1) :
    jonesBracketSpecialization D =
      MvPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (fun _ ↦ 1) (arrowPoly D) := by
  rfl

/-- Closed-`S¹` Reidemeister invariance of `jonesBracketSpecialization`. -/
theorem jonesBracketSpecialization_eq_of_closedCircleReidemeisterEquiv {D D' : GaussDiagram 1}
    (h : ClosedCircleReidemeisterEquiv D D') :
    jonesBracketSpecialization D = jonesBracketSpecialization D' := by
  rw [jonesBracketSpecialization_def, jonesBracketSpecialization_def,
    arrowPoly_eq_of_closedCircleReidemeisterEquiv h]

/-- The Kauffman bracket specialization of the empty diagram `∅` is `1`. -/
@[simp]
theorem jonesBracketSpecialization_empty : jonesBracketSpecialization ∅ = 1 := by
  rw [jonesBracketSpecialization_def, arrowPoly_empty, MvPolynomial.eval₂_one]

/-! ### Part 4: Computable Evaluation Helpers and Virtual Trefoil Calculation -/

private lemma prod_map_arrowVar_le_two (l : List ℕ) (hle : l.all (· ≤ 2) = true) :
    (l.map arrowVar).prod = arrowVar 1 ^ l.count 1 * arrowVar 2 ^ l.count 2 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hle
    have hxs := ih hle.2
    rw [List.map_cons, List.prod_cons, hxs, List.count_cons, List.count_cons]
    have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hx with rfl | rfl | rfl
    · simp [arrowVar_zero]
    · simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, OfNat.one_ne_ofNat]
      rw [pow_succ]; ring
    · simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, OfNat.ofNat_ne_one]
      rw [pow_succ]; ring

-- Structural recursion avoids `List.pwFilter` kernel depth limits during `decide` on `Fin 16`.
private def listDedup {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then listDedup xs else x :: listDedup xs

private def localOrbitNodes {n : ℕ} (φ : Fin n → Fin n) (x : Fin n) : List (Fin n) :=
  listDedup (List.iterate φ x n)

private def localCompNodes {n : ℕ} (fα fβ : Fin n → Fin n) (x : Fin n) : List (Fin n) :=
  List.iterate (fα ∘ fβ) x n ++ List.iterate (fα ∘ fβ) (fβ x) n

private def localCanonReps {n : ℕ} (fα fβ : Fin n → Fin n) : List (Fin n) :=
  (List.finRange n).filter fun x ↦ (localCompNodes fα fβ x).all fun y ↦ x ≤ y

private def localEvalLoop {n : ℕ} (fα fβ : Fin n → Fin n) (w : Fin n → ℤ) : List ℕ :=
  (localCanonReps fα fβ).map fun x ↦ ((localOrbitNodes (fα ∘ fβ) x).map w).sum.natAbs / 2

private def loopMatchSpec (l : List ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  l.all (· ≤ 2) && (l.length - 1 == e.1) && (l.count 1 == e.2.1) && (l.count 2 == e.2.2)

private lemma loopMatchSpec_spec {l : List ℕ} {e : ℕ × ℕ × ℕ} (h : loopMatchSpec l e = true) :
    l.all (· ≤ 2) = true ∧ l.length - 1 = e.1 ∧ l.count 1 = e.2.1 ∧ l.count 2 = e.2.2 := by
  simpa [loopMatchSpec, Bool.and_eq_true, beq_iff_eq, and_assoc] using h

private lemma mem_listDedup {α : Type*} [DecidableEq α] (l : List α) (u : α) :
    u ∈ listDedup l ↔ u ∈ l := by
  induction l with
  | nil => simp [listDedup]
  | cons x xs ih =>
    rw [listDedup]
    split_ifs with hx
    · exact ih.trans ⟨fun h ↦ .tail _ h, fun h ↦ (List.mem_cons.mp h).elim (· ▸ hx) id⟩
    · simp [List.mem_cons, ih]

private lemma nodup_listDedup {α : Type*} [DecidableEq α] (l : List α) :
    (listDedup l).Nodup := by
  induction l with
  | nil => simp [listDedup]
  | cons x xs ih =>
    rw [listDedup]
    split_ifs with hx
    · exact ih
    · exact List.nodup_cons.mpr ⟨fun h ↦ hx ((mem_listDedup xs x).mp h), ih⟩

private lemma toFinset_listIterate {n : ℕ} (α β : Equiv.Perm (Fin n)) (fα fβ : Fin n → Fin n)
    (hα_fun : ∀ x, α x = fα x) (hβ_fun : ∀ x, β x = fβ x) (x : Fin n) :
    (List.iterate (fα ∘ fβ) x n).toFinset = permOrbit (α * β) x := by
  have hpow : ∀ m, (fα ∘ fβ)^[m] x = ((α * β) ^ m) x := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, hα_fun, hβ_fun]
      rfl
  rw [permOrbit_def, Fintype.card_fin]
  ext u
  simp only [List.mem_toFinset, List.mem_iterate, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨m, hm, h⟩ ↦ ⟨m, hm, (hpow m).symm.trans h.symm⟩,
    fun ⟨m, hm, h⟩ ↦ ⟨m, hm, h.symm.trans (hpow m).symm⟩⟩

private lemma toFinset_localOrbitNodes {n : ℕ} (α β : Equiv.Perm (Fin n))
    (fα fβ : Fin n → Fin n) (hα_fun : ∀ x, α x = fα x) (hβ_fun : ∀ x, β x = fβ x)
    (x : Fin n) :
    (localOrbitNodes (fα ∘ fβ) x).toFinset = permOrbit (α * β) x := by
  rw [← toFinset_listIterate α β fα fβ hα_fun hβ_fun x]
  ext u
  simp only [List.mem_toFinset, localOrbitNodes, mem_listDedup]

private lemma toFinset_localCompNodes {n : ℕ} (α β : Equiv.Perm (Fin n))
    (fα fβ : Fin n → Fin n) (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x)
    (hα_fun : ∀ x, α x = fα x) (hβ_fun : ∀ x, β x = fβ x) (x : Fin n) :
    (localCompNodes fα fβ x).toFinset = compSet α β x := by
  dsimp only [localCompNodes]
  rw [List.toFinset_append, toFinset_listIterate α β fα fβ hα_fun hβ_fun,
    toFinset_listIterate α β fα fβ hα_fun hβ_fun, ← hβ_fun]
  ext y
  rw [Finset.mem_union, ← mem_compSet_iff hα hβ]

private lemma mem_localCanonReps_iff {n : ℕ} (α β : Equiv.Perm (Fin n))
    (fα fβ : Fin n → Fin n) (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x)
    (hα_fun : ∀ x, α x = fα x) (hβ_fun : ∀ x, β x = fβ x) (x : Fin n) :
    x ∈ localCanonReps fα fβ ↔ ∀ y ∈ compSet α β x, x ≤ y := by
  dsimp only [localCanonReps]
  rw [List.mem_filter, List.all_eq_true]
  simp only [List.mem_finRange, true_and, decide_eq_true_eq]
  have hiff : ∀ y, y ∈ localCompNodes fα fβ x ↔ y ∈ compSet α β x := fun y ↦ by
    rw [← List.mem_toFinset, toFinset_localCompNodes α β fα fβ hα hβ hα_fun hβ_fun]
  exact ⟨fun h y hy ↦ h y ((hiff y).mpr hy), fun h y hy ↦ h y ((hiff y).mp hy)⟩

private lemma loopTerm_eq_of_localEvalLoop {n : ℕ} {α β : Equiv.Perm (Fin n)}
    {fα fβ : Fin n → Fin n} (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x)
    (hα_fun : ∀ x, α x = fα x) (hβ_fun : ∀ x, β x = fβ x)
    {w : Fin n → ℤ} (hw : ∀ x, w (α x) = -w x) :
    loopTerm α β w =
      MvPolynomial.C (arrowLoopVal ^ ((localEvalLoop fα fβ w).length - 1)) *
        ((localEvalLoop fα fβ w).map arrowVar).prod := by
  have hnodup : (localCanonReps fα fβ).Nodup := (List.nodup_finRange n).filter _
  have hinj : Set.InjOn (compSet α β) (localCanonReps fα fβ).toFinset := by
    intro x hx y hy heq
    rw [Finset.mem_coe, List.mem_toFinset,
      mem_localCanonReps_iff α β fα fβ hα hβ hα_fun hβ_fun] at hx hy
    exact le_antisymm (hx y (heq.symm ▸ mem_compSet_self α β y))
      (hy x (heq ▸ mem_compSet_self α β x))
  have himg : (localCanonReps fα fβ).toFinset.image (compSet α β) = loopComps α β := by
    rw [loopComps_def]; ext K
    simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_univ, true_and]
    refine ⟨fun ⟨x, _, hK⟩ ↦ ⟨x, hK⟩, ?_⟩
    rintro ⟨u, rfl⟩
    have hne : (compSet α β u).Nonempty := ⟨u, mem_compSet_self α β u⟩
    let m := (compSet α β u).min' hne
    have hcomp_eq : compSet α β m = compSet α β u :=
      compSet_eq_of_mem hα hβ (Finset.min'_mem _ hne)
    refine ⟨m, (mem_localCanonReps_iff α β fα fβ hα hβ hα_fun hβ_fun m).mpr fun y hy ↦ ?_,
      hcomp_eq⟩
    rw [hcomp_eq] at hy
    exact Finset.min'_le _ y hy
  have hcard : (loopComps α β).card = (localEvalLoop fα fβ w).length := by
    rw [← himg, Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnodup]
    simp [localEvalLoop]
  have hprod : (∏ K ∈ loopComps α β, arrowVar (loopCuspAbs α β w K / 2)) =
      ((localEvalLoop fα fβ w).map arrowVar).prod := by
    rw [← himg, Finset.prod_image (fun _ ha _ hb h ↦ hinj ha hb h), List.prod_toFinset _ hnodup]
    simp only [localEvalLoop, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ ↦ ?_
    rw [loopCuspAbs_compSet hα hβ hw x,
      ← toFinset_localOrbitNodes α β fα fβ hα_fun hβ_fun x]
    change arrowVar (((localOrbitNodes (fα ∘ fβ) x).toFinset.sum w).natAbs / 2) = _
    dsimp only [localOrbitNodes]
    rw [List.sum_toFinset w (nodup_listDedup _)]
    rfl
  rw [loopTerm_def, hcard, hprod]

private lemma loopTerm_diagram_eq_localEvalLoop {D : GaussDiagram 1} (hD : D.IsWellFormed)
    {n : ℕ} (e : (↥D × Bool × Bool) ≃ Fin n) (σ : D → Bool)
    (fα fβ : Fin n → Fin n) (wf : Fin n → ℤ)
    (hα_inv : ∀ x, fα (fα x) = x) (hβ_inv : ∀ x, fβ (fβ x) = x)
    (hα_eq : ∀ z, e (diagramAlpha D σ z) = fα (e z))
    (hβ_eq : ∀ z, e (diagramBeta hD z) = fβ (e z))
    (hw_eq : ∀ z, wf (e z) = diagramWeight D σ z) :
    loopTerm (diagramAlpha D σ) (diagramBeta hD) (diagramWeight D σ) =
      MvPolynomial.C (arrowLoopVal ^ ((localEvalLoop fα fβ wf).length - 1)) *
        ((localEvalLoop fα fβ wf).map arrowVar).prod := by
  let αF : Equiv.Perm (Fin n) := ⟨fα, fα, hα_inv, hα_inv⟩
  let βF : Equiv.Perm (Fin n) := ⟨fβ, fβ, hβ_inv, hβ_inv⟩
  have hw_inv : ∀ x, wf (αF x) = -wf x := fun x ↦ by
    have hz : e.symm (αF x) = diagramAlpha D σ (e.symm x) := by
      apply e.injective
      rw [e.apply_symm_apply, hα_eq, e.apply_symm_apply]
      rfl
    rw [← e.apply_symm_apply (αF x), hw_eq, hz, diagramWeight_alpha, ← hw_eq, e.apply_symm_apply]
  rw [loopTerm_congr_equiv e (α₂ := αF) (β₂ := βF) hα_eq hβ_eq hw_eq]
  exact loopTerm_eq_of_localEvalLoop hα_inv hβ_inv (fun _ ↦ rfl) (fun _ ↦ rfl) hw_inv

private lemma arrowVar_one : arrowVar 1 = MvPolynomial.X (1 : ℕ+) :=
  arrowVar_of_pos (by decide : 0 < 1)

private lemma arrowVar_two : arrowVar 2 = MvPolynomial.X (2 : ℕ+) :=
  arrowVar_of_pos (by decide : 0 < 2)

private lemma sort_eq_of_nodup_pairwise {S : Finset ℕ} {L : List ℕ}
    (hpw : L.Pairwise (· ≤ ·)) (hnd : L.Nodup) (hmem : ∀ x, x ∈ S ↔ x ∈ L) :
    S.sort (· ≤ ·) = L := by
  apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ le_antisymm h1 h2)
    (S.pairwise_sort (· ≤ ·)) hpw
  exact (List.perm_ext_iff_of_nodup (S.sort_nodup (· ≤ ·)) hnd).mpr
    fun x ↦ by rw [Finset.mem_sort, hmem]

private lemma posEquiv_symm_cycNext {D : GaussDiagram 1} (hD : D.IsWellFormed)
    {L : List ℕ} (hsort : (componentPositions D 0).sort (· ≤ ·) = L)
    {a a' : ↥D} {ih ih' : Bool}
    (heq : endptPos (a'.1, ih') = cycNext L (endptPos (a.1, ih))) :
    (posEquiv hD).symm ⟨cycNext ((componentPositions D 0).sort (· ≤ ·))
      (endptPos (a.1, ih)), (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem
        ((Finset.mem_sort (· ≤ ·)).mpr (endptPos_mem_componentPositions a ih)))⟩ =
      (a', ih') := by
  rw [posEquiv_symm_eq_iff]
  change endptPos (a'.1, ih') = ↑(⟨cycNext ((componentPositions D 0).sort (· ≤ ·))
    (endptPos (a.1, ih)), _⟩ : ↥(componentPositions D 0))
  simp only [hsort, heq]

private lemma posEquiv_symm_cycPrev {D : GaussDiagram 1} (hD : D.IsWellFormed)
    {L : List ℕ} (hsort : (componentPositions D 0).sort (· ≤ ·) = L)
    {a a' : ↥D} {ih ih' : Bool}
    (heq : endptPos (a'.1, ih') = cycPrev L (endptPos (a.1, ih))) :
    (posEquiv hD).symm ⟨cycPrev ((componentPositions D 0).sort (· ≤ ·))
      (endptPos (a.1, ih)), (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem
        ((Finset.mem_sort (· ≤ ·)).mpr (endptPos_mem_componentPositions a ih)))⟩ =
      (a', ih') := by
  rw [posEquiv_symm_eq_iff]
  change endptPos (a'.1, ih') = ↑(⟨cycPrev ((componentPositions D 0).sort (· ≤ ·))
    (endptPos (a.1, ih)), _⟩ : ↥(componentPositions D 0))
  simp only [hsort, heq]

private lemma cycNext_listRange {n : ℕ} (p : Fin n) :
    cycNext (List.range n) p.1 = if p.1 + 1 = n then 0 else p.1 + 1 := by
  have hmem : (p.1, if p.1 + 1 = n then 0 else p.1 + 1) ∈
      (List.range n).zip ((List.range n).rotate 1) := by
    rw [List.mem_iff_getElem]
    refine ⟨p.1, by simp [p.isLt], ?_⟩
    simp only [List.getElem_zip, List.getElem_rotate, List.getElem_range, List.length_range]
    refine Prod.ext rfl ?_
    have hp : p.1 < n := p.isLt
    by_cases h : p.1 + 1 = n <;> [simp [h]; simp [h, Nat.mod_eq_of_lt (by omega : p.1 + 1 < n)]]
  exact cycNext_eq_of_mem_zip List.nodup_range hmem

private lemma cycPrev_listRange {n : ℕ} (p : Fin n) :
    cycPrev (List.range n) p.1 = if p.1 = 0 then n - 1 else p.1 - 1 := by
  have hmem : (if p.1 = 0 then n - 1 else p.1 - 1, p.1) ∈
      (List.range n).zip ((List.range n).rotate 1) := by
    let idx := if p.1 = 0 then n - 1 else p.1 - 1
    have hidx : idx < n := by
      have hp : p.1 < n := p.isLt
      dsimp only [idx]; split_ifs <;> omega
    rw [List.mem_iff_getElem]
    refine ⟨idx, by simp [hidx], ?_⟩
    simp only [List.getElem_zip, List.getElem_rotate, List.getElem_range, List.length_range]
    refine Prod.ext rfl ?_
    have hp : p.1 < n := p.isLt
    dsimp only [idx]
    split_ifs with h0
    · have h1 : n - 1 + 1 = n := by omega
      rw [h1, Nat.mod_self, h0]
    · have h1 : p.1 - 1 + 1 = p.1 := by omega
      rw [h1, Nat.mod_eq_of_lt hp]
  exact cycPrev_eq_of_mem_zip List.nodup_range hmem

private def diagEnc {m : ℕ} (p : Fin m × Bool × Bool) : Fin (4 * m) :=
  ⟨p.1.1 * 4 + (if p.2.1 then 2 else 0) + (if p.2.2 then 1 else 0), by
    have := p.1.isLt; cases p.2.1 <;> cases p.2.2 <;> simp <;> omega⟩

private def diagDec {m : ℕ} (x : Fin (4 * m)) : Fin m × Bool × Bool :=
  let i : Fin m := ⟨x.1 / 4, Nat.div_lt_of_lt_mul (by have := x.isLt; omega)⟩
  let r := x.1 % 4
  (i, decide (2 ≤ r), decide (r = 1 ∨ r = 3))

private lemma diagDec_diagEnc {m : ℕ} (p : Fin m × Bool × Bool) :
    diagDec (diagEnc p) = p := by
  rcases p with ⟨i, ih, d⟩
  dsimp only [diagDec, diagEnc]
  have h0 : i.1 * 4 % 4 = 0 := Nat.mul_mod_left i.1 4
  have h1 : (i.1 * 4 + 1) % 4 = 1 := by
    rw [add_comm, Nat.add_mul_mod_self_right]
  have h2 : (i.1 * 4 + 2) % 4 = 2 := by
    rw [add_comm, Nat.add_mul_mod_self_right]
  have h3 : (i.1 * 4 + 2 + 1) % 4 = 3 := by
    rw [add_assoc, add_comm, Nat.add_mul_mod_self_right]; decide
  ext
  · cases ih <;> cases d <;> simp <;> omega
  · cases ih <;> cases d <;>
      simp only [↓reduceIte, Bool.false_eq_true, add_zero, h0, h1, h2, h3] <;> decide
  · cases ih <;> cases d <;>
      simp only [↓reduceIte, Bool.false_eq_true, add_zero, h0, h1, h2, h3] <;> decide

private lemma diagEnc_diagDec {m : ℕ} (x : Fin (4 * m)) :
    diagEnc (diagDec x) = x := by
  dsimp only [diagEnc, diagDec]
  have hdiv : x.1 / 4 * 4 + x.1 % 4 = x.1 := by
    rw [mul_comm]; exact Nat.div_add_mod x.1 4
  have hlt : x.1 % 4 < 4 := Nat.mod_lt x.1 (by decide)
  ext
  simp only
  rcases (show x.1 % 4 = 0 ∨ x.1 % 4 = 1 ∨ x.1 % 4 = 2 ∨ x.1 % 4 = 3 by omega) with
    h | h | h | h <;> simp [h] <;> omega

private def diagBetaFin {m : ℕ}
    (endPos : Fin m → Bool → Fin (2 * m)) (posFin : Fin (2 * m) → Fin m × Bool)
    (x : Fin (4 * m)) : Fin (4 * m) :=
  let (i, ih, d) := diagDec x
  let p := endPos i ih
  let q : Fin (2 * m) :=
    ⟨if d then (if p.1 + 1 = 2 * m then 0 else p.1 + 1)
      else (if p.1 = 0 then 2 * m - 1 else p.1 - 1),
      by have := p.isLt; split_ifs <;> omega⟩
  let pr := posFin q
  diagEnc (pr.1, pr.2, !d)

private def diagAlphaFin {m : ℕ}
    (arr : Fin m → GaussArrow 1) (σ : Fin m → Bool) (x : Fin (4 * m)) : Fin (4 * m) :=
  let (i, ih, d) := diagDec x
  diagEnc (i, !ih, if σ i == (arr i).isPositive then !d else d)

private lemma diagAlphaFin_involutive {m : ℕ}
    (arr : Fin m → GaussArrow 1) (σ : Fin m → Bool) (x : Fin (4 * m)) :
    diagAlphaFin arr σ (diagAlphaFin arr σ x) = x := by
  dsimp only [diagAlphaFin]
  rw [diagDec_diagEnc]
  dsimp only
  split_ifs <;> simp [Bool.not_not, diagEnc_diagDec]

private def diagWeightFin {m : ℕ}
    (arr : Fin m → GaussArrow 1) (σ : Fin m → Bool) (x : Fin (4 * m)) : ℤ :=
  let (i, ih, d) := diagDec x
  let a := arr i
  if σ i == a.isPositive then 0
  else (if ih then 1 else -1) * a.signInt * (if d then -1 else 1)

private lemma arrowStateTerm_diag_eq {D : GaussDiagram 1} (hD : D.IsWellFormed)
    {m : ℕ} (arr : Fin m → GaussArrow 1) (harr_mem : ∀ i, arr i ∈ D)
    (eD : ↥D ≃ Fin m) (heD : ∀ i, eD ⟨arr i, harr_mem i⟩ = i)
    (endPos : Fin m → Bool → Fin (2 * m)) (posFin : Fin (2 * m) → Fin m × Bool)
    (hend : ∀ i ih, endptPos (arr i, ih) = (endPos i ih).1)
    (hpos_inv : ∀ p : Fin (2 * m), endPos (posFin p).1 (posFin p).2 = p)
    (hsort : (componentPositions D 0).sort (· ≤ ·) = List.range (2 * m))
    (hβ_inv : ∀ x, diagBetaFin endPos posFin (diagBetaFin endPos posFin x) = x)
    (σ : Fin m → Bool) (expSpec : ℕ × ℕ × ℕ)
    (hmatch : loopMatchSpec (localEvalLoop (diagAlphaFin arr σ) (diagBetaFin endPos posFin)
      (diagWeightFin arr σ)) expSpec = true) :
    arrowStateTerm hD (fun a ↦ σ (eD a)) =
      MvPolynomial.C ((∏ i : Fin m, aBool (σ i)) * arrowLoopVal ^ expSpec.1) *
        (arrowVar 1 ^ expSpec.2.1 * arrowVar 2 ^ expSpec.2.2) := by
  let sub : Fin m → ↥D := fun i ↦ ⟨arr i, harr_mem i⟩
  have hsymm (i : Fin m) : eD.symm i = sub i := by
    apply eD.injective; simp [heD, sub]
  let eFin : (Fin m × Bool × Bool) ≃ Fin (4 * m) :=
    ⟨diagEnc, diagDec, diagDec_diagEnc, diagEnc_diagDec⟩
  let e : (↥D × Bool × Bool) ≃ Fin (4 * m) := (Equiv.prodCongr eD (Equiv.refl _)).trans eFin
  -- Step 1: Transport `diagramBeta`, `diagramAlpha`, and `diagramWeight` across `e`.
  have hβ_eq : ∀ z, e (diagramBeta hD z) = diagBetaFin endPos posFin (e z) := by
    rintro ⟨a, ih, d⟩
    obtain ⟨i, rfl⟩ := eD.symm.surjective a
    rw [hsymm i]
    cases d
    · let p := endPos i ih
      let q : Fin (2 * m) := ⟨if p.1 = 0 then 2 * m - 1 else p.1 - 1,
        by have := p.isLt; split_ifs <;> omega⟩
      let pr := posFin q
      have heq : endptPos ((sub pr.1).1, pr.2) =
          cycPrev (List.range (2 * m)) (endptPos ((sub i).1, ih)) := by
        change endptPos (arr pr.1, pr.2) = cycPrev (List.range (2 * m)) (endptPos (arr i, ih))
        rw [hend, hpos_inv q, hend, cycPrev_listRange]
      rw [diagramBeta_false, posEquiv_symm_cycPrev hD hsort (a' := sub pr.1) (ih' := pr.2) heq]
      simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
        id_eq, sub, heD, eFin, Equiv.coe_fn_mk]
      dsimp only [diagBetaFin]
      rw [diagDec_diagEnc (i, ih, false)]
      rfl
    · let p := endPos i ih
      let q : Fin (2 * m) := ⟨if p.1 + 1 = 2 * m then 0 else p.1 + 1,
        by have := p.isLt; split_ifs <;> omega⟩
      let pr := posFin q
      have heq : endptPos ((sub pr.1).1, pr.2) =
          cycNext (List.range (2 * m)) (endptPos ((sub i).1, ih)) := by
        change endptPos (arr pr.1, pr.2) = cycNext (List.range (2 * m)) (endptPos (arr i, ih))
        rw [hend, hpos_inv q, hend, cycNext_listRange]
      rw [diagramBeta_true, posEquiv_symm_cycNext hD hsort (a' := sub pr.1) (ih' := pr.2) heq]
      simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
        id_eq, sub, heD, eFin, Equiv.coe_fn_mk]
      dsimp only [diagBetaFin]
      rw [diagDec_diagEnc (i, ih, true)]
      rfl
  have hα_eq : ∀ z, e (diagramAlpha D (fun a ↦ σ (eD a)) z) = diagAlphaFin arr σ (e z) := by
    rintro ⟨a, ih, d⟩
    obtain ⟨i, rfl⟩ := eD.symm.surjective a
    rw [hsymm i]
    rw [diagramAlpha_apply]
    simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
      id_eq, sub, heD, eFin, Equiv.coe_fn_mk]
    dsimp only [diagAlphaFin]
    rw [diagDec_diagEnc (i, ih, d)]
  have hw_eq : ∀ z, diagWeightFin arr σ (e z) = diagramWeight D (fun a ↦ σ (eD a)) z := by
    rintro ⟨a, ih, d⟩
    obtain ⟨i, rfl⟩ := eD.symm.surjective a
    rw [hsymm i]
    rw [diagramWeight_apply]
    simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
      id_eq, sub, heD, eFin, Equiv.coe_fn_mk]
    dsimp only [diagWeightFin]
    rw [diagDec_diagEnc (i, ih, d)]
  -- Step 2: Evaluate the loop term via `localEvalLoop` and collect scalar and `K_c` factors.
  have hloop := loopTerm_diagram_eq_localEvalLoop hD e (fun a ↦ σ (eD a)) (diagAlphaFin arr σ)
    (diagBetaFin endPos posFin) (diagWeightFin arr σ) (diagAlphaFin_involutive arr σ) hβ_inv
    hα_eq hβ_eq hw_eq
  obtain ⟨hle, hl1, hc1, hc2⟩ := loopMatchSpec_spec hmatch
  have hprod_var := prod_map_arrowVar_le_two _ hle
  rw [hc1, hc2] at hprod_var
  rw [hprod_var, hl1] at hloop
  have hprod_A : (∏ a : D, if σ (eD a) then arrowA else arrowAInv) = ∏ i : Fin m, aBool (σ i) := by
    refine Fintype.prod_equiv eD _ (fun i ↦ aBool (σ i)) fun a ↦ ?_
    rw [aBool_def]
  rw [arrowStateTerm_def, hprod_A, hloop, ← mul_assoc, ← MvPolynomial.C_mul]

private def vtArr : Fin 2 → GaussArrow 1
  | 0 => ⟨0, 0, 0, 2, true⟩
  | 1 => ⟨0, 1, 0, 3, true⟩

private def vtPos : Fin 4 → Fin 2 × Bool
  | 0 => (0, false)
  | 1 => (1, false)
  | 2 => (0, true)
  | 3 => (1, true)

private def vtEndPosFin : Fin 2 → Bool → Fin 4
  | 0, false => 0
  | 0, true => 2
  | 1, false => 1
  | 1, true => 3

private def vtBool2 (b₀ b₁ : Bool) : Fin 2 → Bool
  | 0 => b₀
  | 1 => b₁

private def vtExpSpec : Bool → Bool → ℕ × ℕ × ℕ
  | true, true => (0, 0, 0)
  | true, false => (0, 1, 0)
  | false, true => (0, 1, 0)
  | false, false => (1, 1, 0)

private lemma vt_diag_check :
    (∀ x : Fin 8, diagBetaFin vtEndPosFin vtPos (diagBetaFin vtEndPosFin vtPos x) = x) ∧
    (∀ p : Fin 4, vtEndPosFin (vtPos p).1 (vtPos p).2 = p) ∧
    (∀ i : Fin 2, vtArr i ∈ virtualTrefoilDiagram) := by
  decide

private lemma vt_loop_check (b₀ b₁ : Bool) :
    loopMatchSpec (localEvalLoop (diagAlphaFin vtArr (vtBool2 b₀ b₁))
      (diagBetaFin vtEndPosFin vtPos) (diagWeightFin vtArr (vtBool2 b₀ b₁)))
      (vtExpSpec b₀ b₁) = true := by
  cases b₀ <;> cases b₁ <;> decide

/-- Exact Dye--Kauffman--Miyazawa arrow polynomial of the virtual trefoil `K_{3.1}`. -/
theorem arrowPoly_virtualTrefoilDiagram :
    arrowPoly virtualTrefoilDiagram =
      MvPolynomial.C (LaurentPolynomial.T (-4)) +
        MvPolynomial.C (LaurentPolynomial.T (-6) - LaurentPolynomial.T (-10)) * arrowVar 1 := by
  -- Step 1: Verify well-formedness, writhe, sorted positions, and crossing bijection.
  have hwf : virtualTrefoilDiagram.IsWellFormed := isWellFormed_virtualTrefoilDiagram
  have hwr : diagramWrithe virtualTrefoilDiagram = 2 := by
    rw [diagramWrithe_def]
    have ha_ne : (vtArr 0 : GaussArrow 1) ≠ vtArr 1 := by decide
    have hvt_ins : virtualTrefoilDiagram = insert (vtArr 0) (insert (vtArr 1) ∅) := rfl
    rw [hvt_ins, Finset.sum_insert (by simp [ha_ne]), Finset.sum_insert (Finset.notMem_empty _),
      Finset.sum_empty, add_zero]
    decide
  have hsort : (componentPositions virtualTrefoilDiagram 0).sort (· ≤ ·) = List.range (2 * 2) := by
    refine sort_eq_of_nodup_pairwise (by decide) (by decide) fun x ↦ ?_
    have hc : componentPositions virtualTrefoilDiagram 0 = {0, 1, 2, 3} := by decide
    rw [hc]
    simp [List.range_succ, List.mem_cons]
  let vtSub (i : Fin 2) : ↥virtualTrefoilDiagram := ⟨vtArr i, vt_diag_check.2.2 i⟩
  have hvtSub_inj : Function.Injective vtSub := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (congrArg Subtype.val h) (by decide)
  have hvtSub_surj : Function.Surjective vtSub := fun ⟨a, ha⟩ ↦ by
    change a ∈ ({vtArr 0, vtArr 1} : GaussDiagram 1) at ha
    rcases Finset.mem_insert.mp ha with rfl | ha_rest
    · exact ⟨0, rfl⟩
    · exact ⟨1, Subtype.ext (Finset.mem_singleton.mp ha_rest).symm⟩
  let eD : ↥virtualTrefoilDiagram ≃ Fin 2 :=
    (Equiv.ofBijective vtSub ⟨hvtSub_inj, hvtSub_surj⟩).symm
  have heD : ∀ i : Fin 2, eD (vtSub i) = i := fun i ↦
    (Equiv.ofBijective vtSub ⟨hvtSub_inj, hvtSub_surj⟩).left_inv i
  have hend : ∀ i ih, endptPos (vtArr i, ih) = (vtEndPosFin i ih).1 := fun i ih ↦ by
    fin_cases i <;> cases ih <;> simp [vtArr, endptPos_def, vtEndPosFin]
  -- Step 2: Evaluate each smoothing state term via the generic `Fin 8` diagram evaluator.
  have hterm_val (b₀ b₁ : Bool) :
      arrowStateTerm hwf (fun a ↦ vtBool2 b₀ b₁ (eD a)) =
        MvPolynomial.C (aBool b₀ * aBool b₁ * arrowLoopVal ^ (vtExpSpec b₀ b₁).1) *
          arrowVar 1 ^ (vtExpSpec b₀ b₁).2.1 := by
    have hterm := arrowStateTerm_diag_eq hwf vtArr vt_diag_check.2.2 eD heD vtEndPosFin vtPos
      hend vt_diag_check.2.1 hsort vt_diag_check.1 (vtBool2 b₀ b₁) (vtExpSpec b₀ b₁)
      (vt_loop_check b₀ b₁)
    have hc2_zero : (vtExpSpec b₀ b₁).2.2 = 0 := by cases b₀ <;> cases b₁ <;> rfl
    rw [Fin.prod_univ_two, hc2_zero, pow_zero, mul_one] at hterm
    exact hterm
  -- Step 3: Sum over all `4` smoothing states and normalize by `(-A³)⁻² = A⁻⁶`.
  let eFin2 : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p ↦ vtBool2 p.1 p.2
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let eσ : (virtualTrefoilDiagram → Bool) ≃ Bool × Bool :=
    (Equiv.arrowCongr eD (Equiv.refl Bool)).trans eFin2
  have hsum : (∑ σ : virtualTrefoilDiagram → Bool, arrowStateTerm hwf σ) =
      MvPolynomial.C (LaurentPolynomial.T 2) +
        MvPolynomial.C (1 - LaurentPolynomial.T (-4)) * arrowVar 1 := by
    rw [Fintype.sum_equiv eσ _ (fun p ↦ arrowStateTerm hwf fun a ↦ vtBool2 p.1 p.2 (eD a))
        fun σ ↦ by
      congr 1
      funext a
      obtain ⟨i, rfl⟩ := eD.symm.surjective a
      fin_cases i <;> simp [eσ, eFin2, vtBool2]]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hterm_val false false, hterm_val false true, hterm_val true false, hterm_val true true]
    simp only [vtExpSpec, pow_zero, pow_one, mul_one]
    have hc0 : aBool true * aBool true = LaurentPolynomial.T 2 := by
      rw [aBool_true, arrowA_def, ← LaurentPolynomial.T_add]
      norm_num
    have hc1 : aBool false * aBool false * arrowLoopVal + aBool false * aBool true +
        aBool true * aBool false = 1 - LaurentPolynomial.T (-4) := by
      simp only [aBool_def, ↓reduceIte, Bool.false_eq_true, arrowLoopVal_eq_sq]
      calc
        _ = 2 * (arrowA * arrowAInv) - (arrowA * arrowAInv) ^ 2 - arrowAInv ^ 4 := by ring
        _ = 1 - arrowAInv ^ 4 := by rw [arrowA_mul_arrowAInv]; ring
        _ = 1 - LaurentPolynomial.T (-4) := by
              rw [arrowAInv_def, show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
              simp only [← LaurentPolynomial.T_add]
              norm_num
    calc
      _ = MvPolynomial.C (aBool true * aBool true) +
            MvPolynomial.C (aBool false * aBool false * arrowLoopVal + aBool false * aBool true +
              aBool true * aBool false) * arrowVar 1 := by
          simp only [map_add]
          ring
      _ = _ := by rw [hc0, hc1]
  rw [arrowPoly_of_isWellFormed hwf, hwr, hsum]
  have hnt : negThreePow 2 = LaurentPolynomial.T (-6) := by
    rw [negThreePow_def]
    simp [show Even (2 : ℤ) by decide]
  rw [hnt, mul_add, ← mul_assoc, ← map_mul, ← map_mul]
  simp only [mul_sub, mul_one, ← LaurentPolynomial.T_add]
  norm_num

/-- On the virtual trefoil `K_{3.1}`, `jonesBracketSpecialization` recovers Kauffman's
bracket polynomial `A⁻⁴ + A⁻⁶ - A⁻¹⁰`. -/
theorem jonesBracketSpecialization_virtualTrefoilDiagram :
    jonesBracketSpecialization virtualTrefoilDiagram =
      LaurentPolynomial.T (-4) + LaurentPolynomial.T (-6) - LaurentPolynomial.T (-10) := by
  rw [jonesBracketSpecialization_def, arrowPoly_virtualTrefoilDiagram, arrowVar_one]
  simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X, RingHom.id_apply, mul_one]
  ring

/-! ### Part 5: Kishino Knot Arrow Polynomial and Detection -/

/-- Closed `1`-component Gauss diagram of the Kishino virtual knot
`{(0, 0, 0, 2, +), (0, 3, 0, 1, -), (0, 6, 0, 4, +), (0, 5, 0, 7, -)}`. -/
def kishinoDiagram : GaussDiagram 1 :=
  {⟨0, 0, 0, 2, true⟩, ⟨0, 3, 0, 1, false⟩, ⟨0, 6, 0, 4, true⟩, ⟨0, 5, 0, 7, false⟩}

/-- Explicit crossing-set formula for `kishinoDiagram`. -/
lemma kishinoDiagram_def :
    kishinoDiagram =
      {⟨0, 0, 0, 2, true⟩, ⟨0, 3, 0, 1, false⟩, ⟨0, 6, 0, 4, true⟩, ⟨0, 5, 0, 7, false⟩} := by
  rfl

private def kArr : Fin 4 → GaussArrow 1
  | 0 => ⟨0, 0, 0, 2, true⟩ | 1 => ⟨0, 3, 0, 1, false⟩
  | 2 => ⟨0, 6, 0, 4, true⟩ | 3 => ⟨0, 5, 0, 7, false⟩

private def kPos : Fin 8 → Fin 4 × Bool
  | 0 => (0, false) | 1 => (1, true) | 2 => (0, true) | 3 => (1, false)
  | 4 => (2, true) | 5 => (3, false) | 6 => (2, false) | 7 => (3, true)

private def kEndPosFin : Fin 4 → Bool → Fin 8
  | 0, false => 0 | 0, true => 2 | 1, false => 3 | 1, true => 1
  | 2, false => 6 | 2, true => 4 | 3, false => 5 | 3, true => 7

private def kBool4 (b₀ b₁ b₂ b₃ : Bool) : Fin 4 → Bool
  | 0 => b₀ | 1 => b₁ | 2 => b₂ | 3 => b₃

private def kExpSpec : Bool → Bool → Bool → Bool → ℕ × ℕ × ℕ
  | false, false, false, false => (0, 0, 0)
  | false, false, false, true => (1, 2, 0)
  | false, false, true, false => (0, 1, 0)
  | false, false, true, true => (0, 0, 1)
  | false, true, false, false => (1, 2, 0)
  | false, true, false, true => (2, 2, 0)
  | false, true, true, false => (1, 1, 0)
  | false, true, true, true => (1, 2, 0)
  | true, false, false, false => (0, 1, 0)
  | true, false, false, true => (1, 1, 0)
  | true, false, true, false => (0, 0, 0)
  | true, false, true, true => (0, 1, 0)
  | true, true, false, false => (0, 0, 1)
  | true, true, false, true => (1, 2, 0)
  | true, true, true, false => (0, 1, 0)
  | true, true, true, true => (0, 0, 0)

private lemma kArr_injective : Function.Injective kArr := fun i j h ↦ by
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

private lemma k_diag_check :
    (∀ x : Fin 16, diagBetaFin kEndPosFin kPos (diagBetaFin kEndPosFin kPos x) = x) ∧
    (∀ p : Fin 8, kEndPosFin (kPos p).1 (kPos p).2 = p) ∧
    (∀ i : Fin 4, kArr i ∈ kishinoDiagram) := by
  decide

private lemma k_loop_ff (b₂ b₃ : Bool) :
    loopMatchSpec (localEvalLoop (diagAlphaFin kArr (kBool4 false false b₂ b₃))
      (diagBetaFin kEndPosFin kPos) (diagWeightFin kArr (kBool4 false false b₂ b₃)))
      (kExpSpec false false b₂ b₃) = true := by
  cases b₂ <;> cases b₃ <;> decide

private lemma k_loop_ft (b₂ b₃ : Bool) :
    loopMatchSpec (localEvalLoop (diagAlphaFin kArr (kBool4 false true b₂ b₃))
      (diagBetaFin kEndPosFin kPos) (diagWeightFin kArr (kBool4 false true b₂ b₃)))
      (kExpSpec false true b₂ b₃) = true := by
  cases b₂ <;> cases b₃ <;> decide

private lemma k_loop_tf (b₂ b₃ : Bool) :
    loopMatchSpec (localEvalLoop (diagAlphaFin kArr (kBool4 true false b₂ b₃))
      (diagBetaFin kEndPosFin kPos) (diagWeightFin kArr (kBool4 true false b₂ b₃)))
      (kExpSpec true false b₂ b₃) = true := by
  cases b₂ <;> cases b₃ <;> decide

private lemma k_loop_tt (b₂ b₃ : Bool) :
    loopMatchSpec (localEvalLoop (diagAlphaFin kArr (kBool4 true true b₂ b₃))
      (diagBetaFin kEndPosFin kPos) (diagWeightFin kArr (kBool4 true true b₂ b₃)))
      (kExpSpec true true b₂ b₃) = true := by
  cases b₂ <;> cases b₃ <;> decide

private lemma k_loop_check (b₀ b₁ b₂ b₃ : Bool) :
    loopMatchSpec (localEvalLoop (diagAlphaFin kArr (kBool4 b₀ b₁ b₂ b₃))
      (diagBetaFin kEndPosFin kPos) (diagWeightFin kArr (kBool4 b₀ b₁ b₂ b₃)))
      (kExpSpec b₀ b₁ b₂ b₃) = true := by
  cases b₀ <;> cases b₁
  · exact k_loop_ff b₂ b₃
  · exact k_loop_ft b₂ b₃
  · exact k_loop_tf b₂ b₃
  · exact k_loop_tt b₂ b₃

private lemma kishinoDiagram_eq_image : kishinoDiagram = Finset.univ.image kArr := by
  ext b
  simp only [kishinoDiagram_def, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.isValue, IsEmpty.exists_iff, or_false]
  tauto

private lemma kishinoDiagram_isWellFormed : kishinoDiagram.IsWellFormed := by decide

private lemma kishino_arrowPoly_eq :
    arrowPoly kishinoDiagram =
      MvPolynomial.C (LaurentPolynomial.T 4 + 1 + LaurentPolynomial.T (-4)) -
        MvPolynomial.C (LaurentPolynomial.T 4 + 2 + LaurentPolynomial.T (-4)) * arrowVar 1 ^ 2 +
        MvPolynomial.C 2 * arrowVar 2 := by
  -- Step 1: Verify well-formedness, zero writhe, sorted positions, and crossing bijection.
  have hwf : kishinoDiagram.IsWellFormed := kishinoDiagram_isWellFormed
  have hwr : diagramWrithe kishinoDiagram = 0 := by
    rw [diagramWrithe_def, kishinoDiagram_eq_image,
      Finset.sum_image (fun _ _ _ _ h ↦ kArr_injective h), Fin.sum_univ_four]
    simp [kArr, GaussArrow.signInt_def]
  have hsort :
      (componentPositions kishinoDiagram 0).sort (· ≤ ·) = List.range (2 * 4) := by
    refine sort_eq_of_nodup_pairwise (by decide) (by decide) fun x ↦ ?_
    have hc : componentPositions kishinoDiagram 0 = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
    rw [hc]
    simp [List.range_succ, List.mem_cons]
  let kSub (i : Fin 4) : ↥kishinoDiagram := ⟨kArr i, k_diag_check.2.2 i⟩
  have hkSub_bij : Function.Bijective kSub :=
    ⟨fun _ _ h ↦ kArr_injective (congrArg Subtype.val h), fun ⟨b, hb⟩ ↦ by
      rw [kishinoDiagram_eq_image, Finset.mem_image] at hb
      obtain ⟨i, _, hi⟩ := hb
      exact ⟨i, Subtype.ext hi⟩⟩
  let eD : ↥kishinoDiagram ≃ Fin 4 := (Equiv.ofBijective kSub hkSub_bij).symm
  have heD : ∀ i : Fin 4, eD (kSub i) = i := fun i ↦
    (Equiv.ofBijective kSub hkSub_bij).left_inv i
  have hend : ∀ i ih, endptPos (kArr i, ih) = (kEndPosFin i ih).1 := fun i ih ↦ by
    fin_cases i <;> cases ih <;> simp [kArr, endptPos_def, kEndPosFin]
  -- Step 2: Evaluate each smoothing state term via the generic `Fin 16` diagram evaluator.
  have hterm_val (b₀ b₁ b₂ b₃ : Bool) :
      arrowStateTerm hwf (fun a ↦ kBool4 b₀ b₁ b₂ b₃ (eD a)) =
        MvPolynomial.C (aBool b₀ * aBool b₁ * aBool b₂ * aBool b₃ *
            arrowLoopVal ^ (kExpSpec b₀ b₁ b₂ b₃).1) *
          (arrowVar 1 ^ (kExpSpec b₀ b₁ b₂ b₃).2.1 *
            arrowVar 2 ^ (kExpSpec b₀ b₁ b₂ b₃).2.2) := by
    have hterm := arrowStateTerm_diag_eq hwf kArr k_diag_check.2.2 eD heD kEndPosFin kPos
      hend k_diag_check.2.1 hsort k_diag_check.1 (kBool4 b₀ b₁ b₂ b₃) (kExpSpec b₀ b₁ b₂ b₃)
      (k_loop_check b₀ b₁ b₂ b₃)
    rw [Fin.prod_univ_four] at hterm
    exact hterm
  -- Step 3: Sum over all `16` smoothing states and collect coefficients of `1`, `K₁²`, and `K₂`.
  let eFin4 : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool :=
    { toFun := fun f ↦ (f 0, f 1, f 2, f 3)
      invFun := fun p ↦ kBool4 p.1 p.2.1 p.2.2.1 p.2.2.2
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  let eσ : (kishinoDiagram → Bool) ≃ Bool × Bool × Bool × Bool :=
    (Equiv.arrowCongr eD (Equiv.refl Bool)).trans eFin4
  have hsum : (∑ σ : kishinoDiagram → Bool, arrowStateTerm hwf σ) =
      MvPolynomial.C (LaurentPolynomial.T 4 + 1 + LaurentPolynomial.T (-4)) -
        MvPolynomial.C (LaurentPolynomial.T 4 + 2 + LaurentPolynomial.T (-4)) * arrowVar 1 ^ 2 +
        MvPolynomial.C 2 * arrowVar 2 := by
    rw [Fintype.sum_equiv eσ _
        (fun p ↦ arrowStateTerm hwf fun a ↦ kBool4 p.1 p.2.1 p.2.2.1 p.2.2.2 (eD a))
        fun σ ↦ by
      congr 1
      funext a
      obtain ⟨i, rfl⟩ := eD.symm.surjective a
      fin_cases i <;> simp [eσ, eFin4, kBool4]]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hterm_val false false false false, hterm_val false false false true,
      hterm_val false false true false, hterm_val false false true true,
      hterm_val false true false false, hterm_val false true false true,
      hterm_val false true true false, hterm_val false true true true,
      hterm_val true false false false, hterm_val true false false true,
      hterm_val true false true false, hterm_val true false true true,
      hterm_val true true false false, hterm_val true true false true,
      hterm_val true true true false, hterm_val true true true true]
    simp only [kExpSpec, pow_zero, pow_one, mul_one, one_mul, aBool_def, ↓reduceIte,
      Bool.false_eq_true]
    have hA4 : arrowA ^ 4 = LaurentPolynomial.T 4 := by
      rw [arrowA_def, show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
      simp only [← LaurentPolynomial.T_add]
      norm_num
    have hB4 : arrowAInv ^ 4 = LaurentPolynomial.T (-4) := by
      rw [arrowAInv_def, show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
      simp only [← LaurentPolynomial.T_add]
      norm_num
    have hAB2 : arrowA ^ 2 * arrowAInv ^ 2 = 1 := by
      rw [← mul_pow, arrowA_mul_arrowAInv, one_pow]
    calc _ = MvPolynomial.C (arrowA ^ 4 + (arrowA * arrowAInv) ^ 2 + arrowAInv ^ 4) +
          MvPolynomial.C (2 * (arrowA * arrowAInv) * (arrowA ^ 2 + arrowAInv ^ 2) +
            2 * (arrowA * arrowAInv) ^ 2 * arrowLoopVal) * arrowVar 1 +
          MvPolynomial.C (2 * (arrowA * arrowAInv) * (arrowA ^ 2 + arrowAInv ^ 2) * arrowLoopVal +
            (arrowA * arrowAInv) ^ 2 * arrowLoopVal ^ 2) * arrowVar 1 ^ 2 +
          MvPolynomial.C (2 * (arrowA * arrowAInv) ^ 2) * arrowVar 2 := by
            simp only [map_add, map_mul, map_pow, map_ofNat]
            ring
      _ = MvPolynomial.C (arrowA ^ 4 + 1 + arrowAInv ^ 4) -
          MvPolynomial.C (arrowA ^ 4 + 2 * (arrowA ^ 2 * arrowAInv ^ 2) + arrowAInv ^ 4) *
            arrowVar 1 ^ 2 + MvPolynomial.C 2 * arrowVar 2 := by
            rw [arrowA_mul_arrowAInv, arrowLoopVal_eq_sq]
            simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, map_one]
            ring
      _ = _ := by rw [hA4, hB4, hAB2, mul_one]
  rw [arrowPoly_of_isWellFormed hwf, hwr, negThreePow_zero, map_one, one_mul, hsum]

private lemma kishino_indexPoly_eq_zero : indexPoly kishinoDiagram = 0 := by
  have her (i : Fin 4) : kishinoDiagram.erase (kArr i) = (Finset.univ.erase i).image kArr := by
    rw [kishinoDiagram_eq_image]
    ext b
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
    exact ⟨fun ⟨hne, j, hj⟩ ↦ ⟨j, fun hij ↦ hne (hj ▸ congrArg kArr hij), hj⟩,
      fun ⟨j, hij, hj⟩ ↦ ⟨fun hb ↦ hij (kArr_injective (hj.trans hb)), j, hj⟩⟩
  have hc (i : Fin 4) : crossingIndex (kArr i) kishinoDiagram = 1 := by
    rw [crossingIndex_def, her i, Finset.sum_image (fun _ _ _ _ h ↦ kArr_injective h),
      Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_four]
    simp only [inForwardArc_def, GaussArrow.signInt_def, kArr]
    fin_cases i <;> norm_num
  have hs : (kArr 0).signInt = 1 ∧ (kArr 1).signInt = -1 ∧ (kArr 2).signInt = 1 ∧
      (kArr 3).signInt = -1 := by simp [kArr, GaussArrow.signInt_def]
  rw [indexPoly_def]
  nth_rw 1 [kishinoDiagram_eq_image]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ kArr_injective h), Fin.sum_univ_four,
    hc 0, hc 1, hc 2, hc 3, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
  simp only [neg_zsmul, one_zsmul, add_neg_cancel, zero_add]

private lemma kishino_oddParityWrithe_eq_zero : oddParityWrithe kishinoDiagram = 0 := by
  have h := eval_neg_one_indexPoly kishinoDiagram_isWellFormed
  rw [kishino_indexPoly_eq_zero, map_zero] at h
  omega

private lemma kishino_arrowPoly_ne_one : arrowPoly kishinoDiagram ≠ 1 := by
  intro h
  have heval := congrArg (fun p ↦ LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
    (MvPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ))
      (fun k : ℕ+ ↦ if k = 2 then (1 : LaurentPolynomial ℤ) else 0) p)) h
  rw [kishino_arrowPoly_eq, arrowVar_one, arrowVar_two,
    show (2 : LaurentPolynomial ℤ) = 1 + 1 by norm_num] at heval
  simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, MvPolynomial.eval₂_one,
    RingHom.id_apply, show (1 : ℕ+) ≠ 2 by decide, ↓reduceIte, zero_pow (by decide : 2 ≠ 0),
    mul_zero, sub_zero, mul_one, map_add, map_one, LaurentPolynomial.eval₂_T] at heval
  norm_num at heval

/-- Complete Dye--Kauffman--Miyazawa theorem for the Kishino knot: `kishinoDiagram` is
well-formed with vanishing odd writhe, vanishing Henrich--Turaev index polynomial, and trivial
Kauffman bracket specialization `1`, yet its arrow polynomial is nontrivial and distinguishes it
from the unknot `∅` modulo closed-`S¹` Reidemeister equivalence. -/
theorem dyeKauffmanMiyazawa_arrowPoly_kishino :
    kishinoDiagram.IsWellFormed ∧ oddParityWrithe kishinoDiagram = 0 ∧
    indexPoly kishinoDiagram = 0 ∧ jonesBracketSpecialization kishinoDiagram = 1 ∧
    arrowPoly kishinoDiagram =
      MvPolynomial.C (LaurentPolynomial.T 4 + 1 + LaurentPolynomial.T (-4)) -
        MvPolynomial.C (LaurentPolynomial.T 4 + 2 + LaurentPolynomial.T (-4)) * arrowVar 1 ^ 2 +
        MvPolynomial.C 2 * arrowVar 2 ∧
    arrowPoly kishinoDiagram ≠ 1 ∧ ¬ClosedCircleReidemeisterEquiv kishinoDiagram ∅ := by
  have hjones : jonesBracketSpecialization kishinoDiagram = 1 := by
    rw [jonesBracketSpecialization_def, kishino_arrowPoly_eq, arrowVar_one, arrowVar_two]
    simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, RingHom.id_apply,
      one_pow, mul_one]
    ring
  exact ⟨kishinoDiagram_isWellFormed, kishino_oddParityWrithe_eq_zero, kishino_indexPoly_eq_zero,
    hjones, kishino_arrowPoly_eq, kishino_arrowPoly_ne_one, fun heq ↦ kishino_arrowPoly_ne_one
      ((arrowPoly_eq_of_closedCircleReidemeisterEquiv heq).trans arrowPoly_empty)⟩

end PaperLib.KnotTheory.Virtual
