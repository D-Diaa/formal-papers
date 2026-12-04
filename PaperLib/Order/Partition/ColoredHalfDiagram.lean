module

public import PaperLib.Order.Partition.Join
public import PaperLib.Order.Partition.SingletonSplitting
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Colored Half-Diagrams, Cell Bilinear Form, and Planar Endpoint Matching

This file develops colored noncrossing half-diagrams on `Fin n`, their associated noncrossing
partitions, the cell bilinear form and Gram matrix, the planar two-involution endpoint-matching
involution `ColoredHalfDiagram.endMatch`, and adjacent open-strand capping.

The recursive `snoc` decomposition, Chebyshev telescoping identities, and universal Schur-complement
determinant factorization live in `PaperLib.Order.Partition.ColoredMeanderDeterminant`.
All proofs use only standard Lean axioms.

## Main Definitions

* `PaperLib.Finpartition.ColoredHalfDiagram`: colored noncrossing half-diagrams on `Fin n` with
  open word `w`.
* `PaperLib.Finpartition.ColoredHalfDiagram.toFinpartition`: associated noncrossing partition of
  `Fin n`.
* `PaperLib.Finpartition.ColoredHalfDiagram.openList`: strictly increasing list of open vertices.
* `PaperLib.Finpartition.coloredHalfDiagramNilEquiv`: bijection with color-preserving noncrossing
  pairings.
* `PaperLib.Finpartition.coloredCellInner`, `PaperLib.Finpartition.coloredGramMatrix`: cell
  bilinear form and Gram matrix.
* `PaperLib.Finpartition.ColoredHalfDiagram.boundaryIdx`,
  `PaperLib.Finpartition.ColoredHalfDiagram.endMatch`: circular boundary ordering and
  endpoint-matching involution on `H₁ ⊔ H₂`.
* `PaperLib.Finpartition.ColoredHalfDiagram.capAdjacent`: capping two consecutive equal-color open
  strands.

## Main Theorems

* `PaperLib.Finpartition.ColoredHalfDiagram.isNoncrossing_toFinpartition`: noncrossingness of
  `toFinpartition`.
* `PaperLib.Finpartition.coloredCellInner_nil`, `PaperLib.Finpartition.coloredCellInner_symm`:
  closed loop formula and symmetry of the cell bilinear form.
* `PaperLib.Finpartition.ColoredHalfDiagram.sameBlock_sup_iff_eq_or_endMatch`,
  `PaperLib.Finpartition.ColoredHalfDiagram.endMatch_noncrossing`: connectivity and planarity of
  `endMatch`.
* `PaperLib.Finpartition.ColoredHalfDiagram.toFinpartition_capAdjacent`,
  `PaperLib.Finpartition.ColoredHalfDiagram.exists_unique_adj_self_pair`,
  `PaperLib.Finpartition.ColoredHalfDiagram.capAdjacent_cellInner_eq`: partition join, unique
  adjacent self-matched pair, and cell inner product formulas for adjacent open-strand capping.
-/

open Finset Finpartition

namespace PaperLib.Finpartition

public section

/-! ### Section 1: Colored Half-Diagrams -/

/-- A colored noncrossing half-diagram on `Fin n` with color assignment `col : Fin n → α` and
open-strand color word `w : List α`. -/
structure ColoredHalfDiagram {α : Type*} [DecidableEq α] {n : ℕ} (col : Fin n → α)
    (w : List α) where
  /-- Involution pairing closed vertices and fixing open vertices. -/
  partner : Fin n → Fin n
  /-- `partner` is an involution. -/
  involutive : Function.Involutive partner
  /-- Noncrossing condition: vertices strictly inside an arch are paired strictly inside it. -/
  noncrossing : ∀ a b c : Fin n, a < b → b < c → partner a = c →
    a < partner b ∧ partner b < c ∧ partner b ≠ b
  /-- Paired vertices have equal colors. -/
  color_partner : ∀ i : Fin n, col (partner i) = col i
  /-- Colors of open vertices in increasing order spell `w`. -/
  openWord : ((List.finRange n).filter fun i ↦ partner i = i).map col = w

namespace ColoredHalfDiagram

variable {α : Type*} [DecidableEq α] {n : ℕ} {col : Fin n → α} {w : List α}

@[ext] theorem ext {H₁ H₂ : ColoredHalfDiagram col w} (h : H₁.partner = H₂.partner) : H₁ = H₂ := by
  cases H₁; cases H₂; congr
@[simp] theorem partner_partner (H : ColoredHalfDiagram col w) (i : Fin n) :
    H.partner (H.partner i) = i := H.involutive i
theorem partner_injective (H : ColoredHalfDiagram col w) : Function.Injective H.partner :=
  H.involutive.injective
theorem partner_eq_iff (H : ColoredHalfDiagram col w) {i j : Fin n} :
    H.partner i = j ↔ H.partner j = i :=
  ⟨fun h ↦ h ▸ H.partner_partner i, fun h ↦ h ▸ H.partner_partner j⟩
/-- `DecidableEq` instance on `ColoredHalfDiagram`. -/
instance instDecidableEq : DecidableEq (ColoredHalfDiagram col w) :=
  fun H₁ H₂ ↦ decidable_of_iff (H₁.partner = H₂.partner) ⟨ext, congrArg partner⟩
/-- `Fintype` instance on `ColoredHalfDiagram`. -/
instance instFintype : Fintype (ColoredHalfDiagram col w) :=
  Fintype.ofEquiv _
    { toFun := fun f : {f : Fin n → Fin n // (∀ i, f (f i) = i) ∧
          (∀ a b c : Fin n, a < b → b < c → f a = c → a < f b ∧ f b < c ∧ f b ≠ b) ∧
          (∀ i : Fin n, col (f i) = col i) ∧
          ((List.finRange n).filter fun i ↦ f i = i).map col = w} ↦
        ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2⟩
      invFun := fun H ↦ ⟨H.partner, H.involutive, H.noncrossing, H.color_partner, H.openWord⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
/-- Vertices strictly to the left of an open vertex stay strictly to its left under `partner`. -/
theorem partner_lt_of_lt_open (H : ColoredHalfDiagram col w) {a b : Fin n}
    (hb : H.partner b = b) (hab : a < b) : H.partner a < b := by_contra fun h ↦
  (eq_or_lt_of_le (not_lt.mp h)).elim
    (fun hEq ↦ ne_of_lt hab (hb ▸ H.partner_eq_iff.mp hEq.symm).symm)
    (fun hlt ↦ (H.noncrossing a b (H.partner a) hab hlt rfl).2.2 hb)
/-- Vertices strictly to the right of an open vertex stay strictly to its right under `partner`. -/
theorem lt_partner_of_open_lt (H : ColoredHalfDiagram col w) {a b : Fin n}
    (ha : H.partner a = a) (hab : a < b) : a < H.partner b := by_contra fun h ↦
  (eq_or_lt_of_le (not_lt.mp h)).elim (fun hEq ↦ ne_of_lt hab (ha ▸ H.partner_eq_iff.mp hEq))
    (fun hlt ↦ (H.noncrossing (H.partner b) a b hlt hab (H.partner_partner b)).2.2 ha)
private def partnerSetoid (H : ColoredHalfDiagram col w) :
    Setoid ↥(univ : Finset (Fin n)) where
  r a b := b.1 = a.1 ∨ b.1 = H.partner a.1
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (H.partner_eq_iff.mp h.symm).symm),
    fun h₁ h₂ ↦ by
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact Or.inl (h₂.trans h₁)
      · exact Or.inr (h₂.trans (congrArg H.partner h₁))
      · exact Or.inr (h₂.trans h₁)
      · exact Or.inl (h₂.trans ((congrArg H.partner h₁).trans (H.partner_partner _)))⟩
/-- Noncrossing partition of `Fin n` associated to a colored half-diagram. -/
noncomputable def toFinpartition (H : ColoredHalfDiagram col w) :
    Finpartition (univ : Finset (Fin n)) := Finpartition.ofSubtypeSetoid univ H.partnerSetoid
theorem sameBlock_toFinpartition_iff (H : ColoredHalfDiagram col w) (i j : Fin n) :
    H.toFinpartition.SameBlock i j ↔ j = i ∨ j = H.partner i :=
  sameBlock_ofSubtypeSetoid_iff (a := ⟨i, mem_univ i⟩) (b := ⟨j, mem_univ j⟩)
theorem part_toFinpartition (H : ColoredHalfDiagram col w) (i : Fin n) :
    H.toFinpartition.part i = {i, H.partner i} := by
  ext j; rw [← sameBlock_iff_mem_part, sameBlock_comm, sameBlock_toFinpartition_iff]; simp
theorem isNoncrossing_toFinpartition (H : ColoredHalfDiagram col w) :
    H.toFinpartition.IsNoncrossing := by
  rw [isNoncrossing_iff_sameBlock]; intro a _ b _ c _ d _ hab hbc hcd hac hbd
  rw [sameBlock_toFinpartition_iff] at hac hbd
  have hpac : H.partner a = c := hac.elim (fun h ↦ (ne_of_lt (hab.trans hbc) h.symm).elim) Eq.symm
  have hpbd : H.partner b = d := hbd.elim (fun h ↦ (ne_of_lt (hbc.trans hcd) h.symm).elim) Eq.symm
  exact (lt_asymm (hpbd ▸ (H.noncrossing a b c hab hbc hpac).2.1) hcd).elim
/-- The strictly increasing list of open vertices of `H`. -/
def openList (H : ColoredHalfDiagram col w) : List (Fin n) :=
  (List.finRange n).filter fun i ↦ H.partner i = i
theorem openList_def (H : ColoredHalfDiagram col w) :
    H.openList = (List.finRange n).filter fun i ↦ H.partner i = i := by unfold openList; rfl
@[simp] theorem mem_openList_iff (H : ColoredHalfDiagram col w) {i : Fin n} :
    i ∈ H.openList ↔ H.partner i = i := by simp [openList_def]
@[simp] theorem openList_map_col (H : ColoredHalfDiagram col w) : H.openList.map col = w :=
  H.openWord
@[simp] theorem openList_length (H : ColoredHalfDiagram col w) : H.openList.length = w.length := by
  rw [← List.length_map col, H.openList_map_col]
theorem openList_pairwise_lt (H : ColoredHalfDiagram col w) : H.openList.Pairwise (· < ·) :=
  (List.pairwise_lt_finRange n).filter _
theorem openList_nodup (H : ColoredHalfDiagram col w) : H.openList.Nodup :=
  H.openList_pairwise_lt.imp ne_of_lt
theorem openList_getElem_lt_iff (H : ColoredHalfDiagram col w) {i j : ℕ}
    (hi : i < H.openList.length) (hj : j < H.openList.length) :
    H.openList[i] < H.openList[j] ↔ i < j :=
  ⟨fun hlt ↦ by_contra fun hge ↦
      (eq_or_lt_of_le (not_lt.mp hge)).elim (fun h ↦ by subst h; exact lt_irrefl _ hlt)
        (fun hji ↦ lt_asymm hlt
          (List.pairwise_iff_getElem.mp H.openList_pairwise_lt j i hj hi hji)),
   fun hij ↦ List.pairwise_iff_getElem.mp H.openList_pairwise_lt i j hi hj hij⟩

theorem col_openList_getElem (H : ColoredHalfDiagram col w) {i : ℕ} (hi : i < w.length) :
    col (H.openList[i]'(by rw [H.openList_length]; exact hi)) = w[i] := by
  have h1 : (H.openList.map col)[i]'(by simp [hi]) = col (H.openList[i]'(by simp [hi])) :=
    List.getElem_map _
  rw [← h1]; simp_rw [H.openList_map_col]

theorem partner_openList_getElem (H : ColoredHalfDiagram col w) {i : ℕ}
    (hi : i < H.openList.length) : H.partner (H.openList[i]) = H.openList[i] :=
  H.mem_openList_iff.mp (List.getElem_mem hi)

end ColoredHalfDiagram

private lemma ColoredHalfDiagram.partner_ne_self_of_nil {α : Type*} [DecidableEq α] {n : ℕ}
    {col : Fin n → α} (H : ColoredHalfDiagram col []) (i : Fin n) : H.partner i ≠ i := fun h ↦ by
  have hmem : i ∈ H.openList := H.mem_openList_iff.mpr h
  rw [List.eq_nil_of_length_eq_zero H.openList_length] at hmem; exact List.not_mem_nil hmem

private lemma ColoredHalfDiagram.isPairing_toFinpartition_nil {α : Type*} [DecidableEq α] {n : ℕ}
    {col : Fin n → α} (H : ColoredHalfDiagram col []) : H.toFinpartition.IsPairing :=
  isPairing_iff.mpr fun B hB ↦ by
    obtain ⟨i, hi⟩ := H.toFinpartition.nonempty_of_mem_parts hB
    rw [(H.toFinpartition.part_eq_of_mem hB hi).symm, H.part_toFinpartition]
    exact card_pair (H.partner_ne_self_of_nil i).symm

/-- Equivalence between closed colored half-diagrams (`w = []`) and color-preserving noncrossing
pairings on `Fin n`. -/
noncomputable def coloredHalfDiagramNilEquiv {α : Type*} [DecidableEq α] {n : ℕ}
    (col : Fin n → α) :
    ColoredHalfDiagram col [] ≃
      {P : Finpartition (univ : Finset (Fin n)) //
        P ∈ ncPairingFinset n ∧ ∀ B ∈ P.parts, ∀ i ∈ B, ∀ j ∈ B, col i = col j} where
  toFun H := ⟨H.toFinpartition,
    mem_ncPairingFinset_iff.mpr ⟨H.isNoncrossing_toFinpartition, H.isPairing_toFinpartition_nil⟩,
    fun B hB i hi j hj ↦
      ((H.sameBlock_toFinpartition_iff i j).mp ((sameBlock_iff _ _ _).mpr ⟨B, hB, hi, hj⟩)).elim
        (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ (H.color_partner i).symm)⟩
  invFun P := by
    classical
    obtain ⟨hPnc, hPpair⟩ := mem_ncPairingFinset_iff.mp P.2.1
    let p : Fin n → Fin n := fun i ↦ (hPpair.exists_partner (mem_univ i)).choose
    have hp_mem : ∀ i, p i ∈ (univ : Finset (Fin n)).erase i ∧ {i, p i} ∈ P.1.parts :=
      fun i ↦ (hPpair.exists_partner (mem_univ i)).choose_spec
    have hp_ne : ∀ i, p i ≠ i := fun i ↦ (mem_erase.mp (hp_mem i).1).1
    have hp_inv : Function.Involutive p := fun i ↦ by
      obtain ⟨_, _, huniq⟩ := hPpair.existsUnique_partner (mem_univ (p i))
      exact (huniq (p (p i)) (hp_mem (p i))).trans (huniq i
        ⟨mem_erase.mpr ⟨(hp_ne i).symm, mem_univ i⟩, by rw [pair_comm]; exact (hp_mem i).2⟩).symm
    have hsb : ∀ x, P.1.SameBlock x (p x) := fun x ↦
      (sameBlock_iff _ _ _).mpr ⟨{x, p x}, (hp_mem x).2, by simp, by simp⟩
    have hmem_pair : ∀ x y, P.1.SameBlock x y → y = x ∨ y = p x := fun x y hxy ↦ by
      have hy : y ∈ ({x, p x} : Finset (Fin n)) := by
        rw [← P.1.part_eq_of_mem (a := x) (hp_mem x).2 (by simp),
          (sameBlock_iff_part_eq (mem_univ _)).mp hxy]; exact P.1.mem_part (mem_univ y)
      simpa only [mem_insert, mem_singleton] using hy
    refine ⟨p, hp_inv, fun a b c hab hbc hac ↦ ⟨?_, ?_, hp_ne b⟩,
      fun i ↦ P.2.2 {i, p i} (hp_mem i).2 (p i) (by simp) i (by simp),
      by rw [List.filter_eq_nil_iff.mpr fun i _ ↦ by simp [hp_ne i]]; rfl⟩
    · by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with hEq | hlt
      · exact ne_of_lt hbc (by rw [← hac, ← hEq, hp_inv])
      · have hs := (isNoncrossing_iff_sameBlock.mp hPnc) (p b) (mem_univ _) a (mem_univ _)
          b (mem_univ _) c (mem_univ _) hlt hab hbc (hsb b).symm (hac ▸ hsb a)
        exact (hmem_pair b a ((hsb b).trans hs)).elim (fun h ↦ lt_irrefl _ (h ▸ hab))
          (fun h ↦ lt_irrefl _ (h ▸ hlt))
    · by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with hEq | hlt
      · exact ne_of_lt hab (show b = a by rw [← hp_inv b, ← hEq, ← hac, hp_inv]).symm
      · have hs := (isNoncrossing_iff_sameBlock.mp hPnc) a (mem_univ _) b (mem_univ _)
          c (mem_univ _) (p b) (mem_univ _) hab hbc hlt (hac ▸ hsb a) (hsb b)
        exact (hmem_pair a b hs).elim (fun h ↦ lt_irrefl _ (h ▸ hab))
          (fun h ↦ lt_irrefl _ (hac ▸ h ▸ hbc))
  left_inv H := by
    apply ColoredHalfDiagram.ext; funext i; classical
    have hPpair := H.isPairing_toFinpartition_nil
    obtain ⟨_, _, huniq⟩ := hPpair.existsUnique_partner (mem_univ i)
    exact (huniq _ (hPpair.exists_partner (mem_univ i)).choose_spec).trans
      (huniq _ ⟨mem_erase.mpr ⟨H.partner_ne_self_of_nil i, mem_univ _⟩,
        by rw [← H.part_toFinpartition i]; exact H.toFinpartition.part_mem.mpr (mem_univ i)⟩).symm
  right_inv P := by
    apply Subtype.ext; apply Finpartition.toSetoid_injective; ext ⟨i, _⟩ ⟨j, _⟩
    simp only [toSetoid_r_iff, ColoredHalfDiagram.sameBlock_toFinpartition_iff]; classical
    have hPpair : P.1.IsPairing := (mem_ncPairingFinset_iff.mp P.2.1).2
    rw [sameBlock_comm, sameBlock_iff_mem_part,
      P.1.part_eq_of_mem (hPpair.exists_partner (mem_univ i)).choose_spec.2 (by simp)]; simp

@[simp]
theorem coloredHalfDiagramNilEquiv_apply_val {α : Type*} [DecidableEq α] {n : ℕ}
    (col : Fin n → α) (H : ColoredHalfDiagram col []) :
    (coloredHalfDiagramNilEquiv col H).1 = H.toFinpartition := by
  unfold coloredHalfDiagramNilEquiv; rfl

/-! ### Section 2: Cell Bilinear Form, Two-Involution Geometry, and Symmetry -/

section CellForm
variable {α : Type*} [DecidableEq α]
/-- The cell bilinear form on colored half-diagrams: `x ^ (#(H₁ ⊔ H₂).parts - w.length)` if no
two open vertices of `H₁` lie in the same component of `H₁ ⊔ H₂`, and `0` otherwise. -/
noncomputable def coloredCellInner {R : Type*} [CommRing R] {n : ℕ} {col : Fin n → α} {w : List α}
    (x : R) (H₁ H₂ : ColoredHalfDiagram col w) : R :=
  if ∀ i j : Fin n, H₁.partner i = i → H₁.partner j = j →
      (H₁.toFinpartition ⊔ H₂.toFinpartition).SameBlock i j → i = j
  then x ^ (#(H₁.toFinpartition ⊔ H₂.toFinpartition).parts - w.length)
  else 0
theorem coloredCellInner_def {R : Type*} [CommRing R] {n : ℕ} {col : Fin n → α} {w : List α}
    (x : R) (H₁ H₂ : ColoredHalfDiagram col w) :
    coloredCellInner x H₁ H₂ =
      if ∀ i j : Fin n, H₁.partner i = i → H₁.partner j = j →
          (H₁.toFinpartition ⊔ H₂.toFinpartition).SameBlock i j → i = j
      then x ^ (#(H₁.toFinpartition ⊔ H₂.toFinpartition).parts - w.length)
      else 0 := by unfold coloredCellInner; rfl
/-- The Gram matrix of the cell bilinear form on `ColoredHalfDiagram col w`. -/
noncomputable def coloredGramMatrix (R : Type*) [CommRing R] {n : ℕ} (x : R) (col : Fin n → α)
    (w : List α) : Matrix (ColoredHalfDiagram col w) (ColoredHalfDiagram col w) R :=
  Matrix.of fun H₁ H₂ ↦ coloredCellInner x H₁ H₂
theorem coloredGramMatrix_def (R : Type*) [CommRing R] {n : ℕ} (x : R) (col : Fin n → α)
    (w : List α) : coloredGramMatrix R x col w =
      Matrix.of fun H₁ H₂ ↦ coloredCellInner x H₁ H₂ := by
  unfold coloredGramMatrix; rfl
@[simp] theorem coloredGramMatrix_apply (R : Type*) [CommRing R] {n : ℕ} (x : R) (col : Fin n → α)
    (w : List α) (H₁ H₂ : ColoredHalfDiagram col w) :
    coloredGramMatrix R x col w H₁ H₂ = coloredCellInner x H₁ H₂ := by unfold coloredGramMatrix; rfl
theorem coloredCellInner_nil {R : Type*} [CommRing R] {n : ℕ} (col : Fin n → α) (x : R)
    (H₁ H₂ : ColoredHalfDiagram col []) :
    coloredCellInner x H₁ H₂ =
      x ^ #((coloredHalfDiagramNilEquiv col H₁).1 ⊔
        (coloredHalfDiagramNilEquiv col H₂).1).parts := by
  rw [coloredCellInner_def, coloredHalfDiagramNilEquiv_apply_val,
    coloredHalfDiagramNilEquiv_apply_val, List.length_nil, Nat.sub_zero]
  exact ite_eq_left_iff.mpr fun h ↦ (h fun i _ hi ↦ (H₁.partner_ne_self_of_nil i hi).elim).elim
end CellForm

/-! #### Private Two-Involution Path-Endpoint Theory -/

section TwoInvolutions
private structure NCInv {n : ℕ} (s : Finset (Fin n)) where
  f : Fin n → Fin n
  invol : Function.Involutive f
  maps : ∀ x ∈ s, f x ∈ s
  nc : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a < b → b < c → f a = c → a < f b ∧ f b < c ∧ f b ≠ b
private def ColoredHalfDiagram.toNCInv {α : Type*} [DecidableEq α] {n : ℕ}
    {col : Fin n → α} {w : List α} (H : ColoredHalfDiagram col w) :
    NCInv (univ : Finset (Fin n)) :=
  ⟨H.partner, H.involutive, fun _ _ ↦ mem_univ _, fun a _ b _ c _ ↦ H.noncrossing a b c⟩
private def sideSwap {V : Type*} (x : V × Bool) : V × Bool := (x.1, !x.2)
private lemma sideSwap_invol {V : Type*} : Function.Involutive (sideSwap (V := V)) :=
  fun ⟨_, _⟩ ↦ by simp [sideSwap]
private lemma sideSwap_ne_self {V : Type*} (x : V × Bool) : sideSwap x ≠ x := by
  rcases x with ⟨_, _⟩; simp [sideSwap]
private def invStep {V : Type*} (f₁ f₂ : V → V) (x : V × Bool) : V × Bool :=
  if x.2 then (f₂ x.1, true) else (f₁ x.1, false)
private lemma invStep_invol {V : Type*} {f₁ f₂ : V → V} (h₁ : Function.Involutive f₁)
    (h₂ : Function.Involutive f₂) : Function.Involutive (invStep f₁ f₂) :=
  fun ⟨v, b⟩ ↦ by cases b <;> simp [invStep, h₁ v, h₂ v]
private def altStep {V : Type*} (f₁ f₂ : V → V) (x : V × Bool) : V × Bool :=
  sideSwap (invStep f₁ f₂ x)
private lemma altStep_bijective {V : Type*} {f₁ f₂ : V → V} (h₁ : Function.Involutive f₁)
    (h₂ : Function.Involutive f₂) : Function.Bijective (altStep f₁ f₂) :=
  sideSwap_invol.bijective.comp (invStep_invol h₁ h₂).bijective
private lemma invStep_altStep_iterate {V : Type*} {f₁ f₂ : V → V} (h₁ : Function.Involutive f₁)
    (h₂ : Function.Involutive f₂) : ∀ k : ℕ, ∀ x : V × Bool,
      (altStep f₁ f₂)^[k] (invStep f₁ f₂ ((altStep f₁ f₂)^[k] x)) = invStep f₁ f₂ x
  | 0, _ => rfl
  | k + 1, x => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        show altStep f₁ f₂ (invStep f₁ f₂ (altStep f₁ f₂ ((altStep f₁ f₂)^[k] x))) =
          invStep f₁ f₂ ((altStep f₁ f₂)^[k] x) by
            simp only [altStep, invStep_invol h₁ h₂ _, sideSwap_invol _]]
      exact invStep_altStep_iterate h₁ h₂ k x
private lemma sideSwap_altStep_iterate {V : Type*} {f₁ f₂ : V → V} (h₁ : Function.Involutive f₁)
    (h₂ : Function.Involutive f₂) : ∀ k : ℕ, ∀ x : V × Bool,
      (altStep f₁ f₂)^[k] (sideSwap ((altStep f₁ f₂)^[k] x)) = sideSwap x
  | 0, _ => rfl
  | k + 1, x => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        show altStep f₁ f₂ (sideSwap (altStep f₁ f₂ ((altStep f₁ f₂)^[k] x))) =
          sideSwap ((altStep f₁ f₂)^[k] x) by
            simp only [altStep, sideSwap_invol _, invStep_invol h₁ h₂ _]]
      exact sideSwap_altStep_iterate h₁ h₂ k x
private lemma mem_periodicPts_altStep {V : Type*} [Finite V] {f₁ f₂ : V → V}
    (h₁ : Function.Involutive f₁) (h₂ : Function.Involutive f₂) (x : V × Bool) :
    x ∈ Function.periodicPts (altStep f₁ f₂) := by
  obtain ⟨k, l, hkl, hEq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun m : ℕ ↦ (altStep f₁ f₂)^[m] x)
  wlog hlt : k < l generalizing k l
  · exact this l k hkl.symm hEq.symm (lt_of_le_of_ne (not_lt.mp hlt) hkl.symm)
  refine ⟨l - k, Nat.sub_pos_of_lt hlt, (altStep_bijective h₁ h₂).injective.iterate k ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, hEq]
private lemma even_minimalPeriod_altStep {V : Type*} {f₁ f₂ : V → V}
    (h₁ : Function.Involutive f₁) (h₂ : Function.Involutive f₂)
    {x : V × Bool} (hx : invStep f₁ f₂ x = x) :
    Even (Function.minimalPeriod (altStep f₁ f₂) x) := by
  set T := altStep f₁ f₂; set m := Function.minimalPeriod T x
  by_contra hodd; rw [Nat.not_even_iff_odd] at hodd; obtain ⟨q, hm⟩ := hodd
  have h2 : T^[q + 1] (T^[q + 1] x) = sideSwap x := by
    rw [← Function.iterate_add_apply, show q + 1 + (q + 1) = m + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_minimalPeriod]; simp [T, altStep, hx]
  exact sideSwap_ne_self _ ((altStep_bijective h₁ h₂).injective.iterate (q + 1)
    ((sideSwap_altStep_iterate h₁ h₂ (q + 1) x).trans h2.symm))
private noncomputable def endMatch {V : Type*} (f₁ f₂ : V → V) (x : V × Bool) : V × Bool :=
  (altStep f₁ f₂)^[Function.minimalPeriod (altStep f₁ f₂) x / 2] x
private lemma endMatch_ne_self {V : Type*} [Finite V] {f₁ f₂ : V → V}
    (h₁ : Function.Involutive f₁) (h₂ : Function.Involutive f₂)
    {x : V × Bool} (hx : invStep f₁ f₂ x = x) : endMatch f₁ f₂ x ≠ x := by
  set T := altStep f₁ f₂; set m := Function.minimalPeriod T x
  have hpos : 0 < m :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_altStep h₁ h₂ x)
  obtain ⟨q, hq⟩ := even_minimalPeriod_altStep h₁ h₂ hx; change m = q + q at hq
  rw [endMatch, show m / 2 = q by omega]; intro hEq
  have hdvd : m ∣ q := Function.IsPeriodicPt.minimalPeriod_dvd hEq
  exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hdvd) (by omega)
private lemma invStep_endMatch {V : Type*} {f₁ f₂ : V → V}
    (h₁ : Function.Involutive f₁) (h₂ : Function.Involutive f₂)
    {x : V × Bool} (hx : invStep f₁ f₂ x = x) :
    invStep f₁ f₂ (endMatch f₁ f₂ x) = endMatch f₁ f₂ x := by
  set T := altStep f₁ f₂; set m := Function.minimalPeriod T x
  obtain ⟨q, hq⟩ := even_minimalPeriod_altStep h₁ h₂ hx; change m = q + q at hq
  rw [endMatch, show m / 2 = q by omega]
  have h1 : T^[q] (invStep f₁ f₂ (T^[q] x)) = x := by rw [invStep_altStep_iterate h₁ h₂ q x, hx]
  have h2 : T^[q] (T^[q] x) = x := by
    rw [← Function.iterate_add_apply, ← hq]; exact Function.iterate_minimalPeriod
  exact (altStep_bijective h₁ h₂).injective.iterate q (h1.trans h2.symm)
private lemma endMatch_endMatch {V : Type*} [Finite V] {f₁ f₂ : V → V}
    (h₁ : Function.Involutive f₁) (h₂ : Function.Involutive f₂)
    {x : V × Bool} (hx : invStep f₁ f₂ x = x) : endMatch f₁ f₂ (endMatch f₁ f₂ x) = x := by
  set T := altStep f₁ f₂; set m := Function.minimalPeriod T x
  obtain ⟨q, hq⟩ := even_minimalPeriod_altStep h₁ h₂ hx; change m = q + q at hq
  have hdiv : m / 2 = q := by omega
  rw [endMatch, endMatch, hdiv,
    Function.minimalPeriod_apply_iterate (mem_periodicPts_altStep h₁ h₂ x) q, hdiv,
    ← Function.iterate_add_apply, ← hq]
  exact Function.iterate_minimalPeriod
private abbrev InvRel {V : Type*} (f₁ f₂ : V → V) : V → V → Prop :=
  Relation.EqvGen fun u v ↦ v = f₁ u ∨ v = f₂ u
private lemma invRel_altStep_iterate {V : Type*} (f₁ f₂ : V → V) :
    ∀ k : ℕ, ∀ x : V × Bool, InvRel f₁ f₂ x.1 ((altStep f₁ f₂)^[k] x).1
  | 0, _ => .refl _
  | k + 1, x => by
      rw [Function.iterate_succ_apply']
      refine .trans _ _ _ (invRel_altStep_iterate f₁ f₂ k x) ?_
      set y := (altStep f₁ f₂)^[k] x; cases hy : y.2
      · exact .rel _ _ (Or.inl (by simp [altStep, sideSwap, invStep, hy]))
      · exact .rel _ _ (Or.inr (by simp [altStep, sideSwap, invStep, hy]))
private lemma invRel_endMatch {V : Type*} (f₁ f₂ : V → V) (x : V × Bool) :
    InvRel f₁ f₂ x.1 (endMatch f₁ f₂ x).1 := invRel_altStep_iterate f₁ f₂ _ x
private lemma iterate_mod_minimalPeriod {α : Type*} (T : α → α) (x : α) (n : ℕ) :
    T^[n % Function.minimalPeriod T x] x = T^[n] x := by
  set m := Function.minimalPeriod T x
  conv_rhs => rw [← Nat.mod_add_div n m, Function.iterate_add_apply]
  have hmul : ∀ c : ℕ, T^[m * c] x = x := fun c ↦ by
    induction c with
    | zero => rfl
    | succ c ih => rw [Nat.mul_succ, Function.iterate_add_apply, Function.iterate_minimalPeriod, ih]
  rw [hmul]
private lemma exists_iterate_of_invRel {V : Type*} [Finite V] {f₁ f₂ : V → V}
    (h₁ : Function.Involutive f₁) (h₂ : Function.Involutive f₂)
    {x : V × Bool} (hx : invStep f₁ f₂ x = x) {v : V} (hv : InvRel f₁ f₂ x.1 v) :
    ∀ b : Bool, ∃ k : ℕ, (altStep f₁ f₂)^[k] x = (v, b) := by
  set T := altStep f₁ f₂; set m := Function.minimalPeriod T x
  have hper : T^[m] x = x := Function.iterate_minimalPeriod
  have hpos : 0 < m :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_altStep h₁ h₂ x)
  have hinv_orbit : ∀ k : ℕ, ∃ k' : ℕ, T^[k'] x = invStep f₁ f₂ (T^[k] x) := fun k ↦
    ⟨(m - k % m) % m, by
      rw [iterate_mod_minimalPeriod, ← iterate_mod_minimalPeriod T x k]
      apply (altStep_bijective h₁ h₂).injective.iterate (k % m)
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.mod_lt k hpos).le, hper,
        invStep_altStep_iterate h₁ h₂ (k % m) x, hx]⟩
  have hside_orbit : ∀ k : ℕ, ∃ k' : ℕ, T^[k'] x = sideSwap (T^[k] x) := fun k ↦
    ⟨(m + 1 - k % m) % m, by
      rw [iterate_mod_minimalPeriod, ← iterate_mod_minimalPeriod T x k]
      have hk : k % m < m := Nat.mod_lt k hpos
      apply (altStep_bijective h₁ h₂).injective.iterate (k % m)
      rw [← Function.iterate_add_apply, show k % m + (m + 1 - k % m) = m + 1 by omega,
        Function.iterate_succ_apply', hper, sideSwap_altStep_iterate h₁ h₂ (k % m) x]
      simp [altStep, hx]⟩
  have hP : ∀ u, (∃ b, ∃ k, T^[k] x = (u, b)) → ∀ b, ∃ k, T^[k] x = (u, b) := by
    rintro u ⟨b₀, k, hk⟩ b; by_cases hb : b = b₀; · exact ⟨k, hb ▸ hk⟩
    obtain ⟨k', hk'⟩ := hside_orbit k
    exact ⟨k', hk'.trans (by rw [hk, sideSwap]; cases b <;> cases b₀ <;> simp_all)⟩
  have hstep : ∀ u w, (w = f₁ u ∨ w = f₂ u) →
      (∀ b, ∃ k, T^[k] x = (u, b)) → ∀ b, ∃ k, T^[k] x = (w, b) := fun u w huw hu ↦
    huw.elim (fun h ↦ h ▸ by
        obtain ⟨k, hk⟩ := hu false; obtain ⟨k', hk'⟩ := hinv_orbit k
        exact hP _ ⟨false, k', hk'.trans (by rw [hk]; simp [invStep])⟩)
      (fun h ↦ h ▸ by
        obtain ⟨k, hk⟩ := hu true; obtain ⟨k', hk'⟩ := hinv_orbit k
        exact hP _ ⟨true, k', hk'.trans (by rw [hk]; simp [invStep])⟩)
  have hmain : ∀ u w, InvRel f₁ f₂ u w →
      ((∀ b, ∃ k, T^[k] x = (u, b)) ↔ (∀ b, ∃ k, T^[k] x = (w, b))) := fun u w hr ↦
    hr.rec (fun a b hab ↦ ⟨hstep a b hab, hab.elim (fun h ↦ h ▸ hstep (f₁ a) a (Or.inl (h₁ a).symm))
        (fun h ↦ h ▸ hstep (f₂ a) a (Or.inr (h₂ a).symm))⟩)
      (fun _ ↦ Iff.rfl) (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
  exact (hmain x.1 v hv).mp (hP x.1 ⟨x.2, 0, rfl⟩)

private lemma invRel_iff_eq_or_endMatch {V : Type*} [Finite V] {f₁ f₂ : V → V}
    (h₁ : Function.Involutive f₁) (h₂ : Function.Involutive f₂)
    {x y : V × Bool} (hx : invStep f₁ f₂ x = x) (hy : invStep f₁ f₂ y = y) :
    InvRel f₁ f₂ x.1 y.1 ↔ y = x ∨ y = endMatch f₁ f₂ x := by
  refine ⟨fun hr ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ Relation.EqvGen.refl _)
    (fun h ↦ h ▸ invRel_endMatch f₁ f₂ x)⟩
  obtain ⟨k, hk⟩ := exists_iterate_of_invRel h₁ h₂ hx hr y.2; rw [Prod.mk.eta] at hk
  set T := altStep f₁ f₂; set m := Function.minimalPeriod T x
  have hpos : 0 < m :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_altStep h₁ h₂ x)
  obtain ⟨q, hq⟩ := even_minimalPeriod_altStep h₁ h₂ hx; change m = q + q at hq
  have hdiv : m / 2 = q := by omega
  have h2k : T^[2 * k] x = x := by
    rw [two_mul, Function.iterate_add_apply]
    have h1 := invStep_altStep_iterate h₁ h₂ k x
    change T^[k] (invStep f₁ f₂ (T^[k] x)) = invStep f₁ f₂ x at h1; rwa [hk, hy, ← hk, hx] at h1
  have hdvd : m ∣ 2 * k := Function.IsPeriodicPt.minimalPeriod_dvd h2k
  rw [hq, ← two_mul] at hdvd
  obtain ⟨c, hc⟩ := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdvd
  rw [← iterate_mod_minimalPeriod T x k] at hk
  rcases Nat.even_or_odd c with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · rw [show k = m * d by rw [hc, hq]; ring, Nat.mul_mod_right] at hk; exact Or.inl hk.symm
  · rw [show k = m * d + q by rw [hc, hq]; ring, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : q < m)] at hk; exact Or.inr (by rw [endMatch, hdiv, hk])

private lemma sameBlock_sup_iff_invRel {α : Type*} [DecidableEq α] {n : ℕ}
    {col : Fin n → α} {w₁ w₂ : List α}
    (H₁ : ColoredHalfDiagram col w₁) (H₂ : ColoredHalfDiagram col w₂) (i j : Fin n) :
    (H₁.toFinpartition ⊔ H₂.toFinpartition).SameBlock i j ↔ InvRel H₁.partner H₂.partner i j := by
  rw [sameBlock_sup_iff_of_mem _ _ (mem_univ i), InvRel]
  refine ⟨fun h ↦ h.rec (fun _ _ huv ↦ huv.elim
      (fun h1 ↦ ((H₁.sameBlock_toFinpartition_iff _ _).mp h1).elim
        (fun h ↦ h ▸ .refl _) (fun h ↦ h ▸ .rel _ _ (Or.inl rfl)))
      (fun h2 ↦ ((H₂.sameBlock_toFinpartition_iff _ _).mp h2).elim
        (fun h ↦ h ▸ .refl _) (fun h ↦ h ▸ .rel _ _ (Or.inr rfl))))
    (fun _ ↦ .refl _) (fun _ _ _ ih ↦ .symm _ _ ih) (fun _ _ _ _ _ ih₁ ih₂ ↦ .trans _ _ _ ih₁ ih₂),
    fun h ↦ h.rec (fun _ _ huv ↦ huv.elim
      (fun h ↦ h ▸ .rel _ _ (Or.inl ((H₁.sameBlock_toFinpartition_iff _ _).mpr (Or.inr rfl))))
      (fun h ↦ h ▸ .rel _ _ (Or.inr ((H₂.sameBlock_toFinpartition_iff _ _).mpr (Or.inr rfl)))))
    (fun _ ↦ .refl _) (fun _ _ _ ih ↦ .symm _ _ ih) (fun _ _ _ _ _ ih₁ ih₂ ↦ .trans _ _ _ ih₁ ih₂)⟩

/-- Symmetry of the cell bilinear form on colored half-diagrams. -/
theorem coloredCellInner_symm {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]
    {n : ℕ} {col : Fin n → α} {w : List α} (x : R) (H₁ H₂ : ColoredHalfDiagram col w) :
    coloredCellInner x H₁ H₂ = coloredCellInner x H₂ H₁ := by
  rw [coloredCellInner_def, coloredCellInner_def, sup_comm]; congr 1; rw [eq_iff_iff]; classical
  let E₁ : Finset (Fin n × Bool) := (univ.filter fun i ↦ H₁.partner i = i).image fun i ↦ (i, false)
  let E₂ : Finset (Fin n × Bool) := (univ.filter fun i ↦ H₂.partner i = i).image fun i ↦ (i, true)
  have hcard : ∀ (H : ColoredHalfDiagram col w) (b : Bool),
      #((univ.filter fun i ↦ H.partner i = i).image fun i ↦ (i, b)) = w.length := fun H b ↦ by
    rw [card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
    have : (univ.filter fun i : Fin n ↦ H.partner i = i) = H.openList.toFinset := by ext i; simp
    rw [this, List.toFinset_card_of_nodup H.openList_nodup, H.openList_length]
  have hfix : ∀ e, (e ∈ E₁ ∨ e ∈ E₂) → invStep H₁.partner H₂.partner e = e := by
    rintro ⟨i, b⟩ (h | h) <;> simp only [E₁, E₂, mem_image, mem_filter, mem_univ, true_and] at h <;>
      obtain ⟨j, hj, hEq⟩ := h <;> cases hEq <;> simp [invStep, hj]
  have hcond : ∀ (b : Bool),
      (∀ i j : Fin n, (if b then H₂.partner i = i else H₁.partner i = i) →
        (if b then H₂.partner j = j else H₁.partner j = j) →
        (H₂.toFinpartition ⊔ H₁.toFinpartition).SameBlock i j → i = j) ↔
      ∀ e ∈ (if b then E₂ else E₁), endMatch H₁.partner H₂.partner e ∈ (if b then E₁ else E₂) := by
    intro b; refine ⟨fun h e he ↦ ?_, fun h i j hi hj hsame ↦ ?_⟩
    · have hf := hfix e (by cases b <;> simp_all)
      have hfm := invStep_endMatch H₁.involutive H₂.involutive hf
      have hne := endMatch_ne_self H₁.involutive H₂.involutive hf
      have hrel := invRel_endMatch H₁.partner H₂.partner e
      rw [← sameBlock_sup_iff_invRel, sup_comm] at hrel
      rcases hm : endMatch H₁.partner H₂.partner e with ⟨j, b'⟩
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, E₁, E₂, mem_image, mem_filter,
        mem_univ, true_and] at he ⊢ <;> obtain ⟨i, hi, rfl⟩ := he <;> cases b'
      · exact (hne (by rw [hm, h i j hi (by simpa [invStep, hm] using hfm)
          (by simpa [hm] using hrel)])).elim
      · exact ⟨j, by simpa [invStep, hm] using hfm, rfl⟩
      · exact ⟨j, by simpa [invStep, hm] using hfm, rfl⟩
      · exact (hne (by rw [hm, h i j hi (by simpa [invStep, hm] using hfm)
          (by simpa [hm] using hrel)])).elim
    · rw [sup_comm, sameBlock_sup_iff_invRel] at hsame
      have hfi : invStep H₁.partner H₂.partner (i, b) = (i, b) := by cases b <;> simp_all [invStep]
      have hfj : invStep H₁.partner H₂.partner (j, b) = (j, b) := by cases b <;> simp_all [invStep]
      rcases (invRel_iff_eq_or_endMatch H₁.involutive H₂.involutive hfi hfj).mp hsame with
        hEq | hEq
      · exact (Prod.mk.inj hEq).1.symm
      · have hm := h (i, b) (by cases b <;> simp_all [E₁, E₂])
        rw [← hEq] at hm; cases b <;> simp [E₁, E₂] at hm
  have hbij : ∀ (A B : Finset (Fin n × Bool)), #A = #B →
      (∀ e ∈ A, invStep H₁.partner H₂.partner e = e) →
      (∀ e ∈ A, endMatch H₁.partner H₂.partner e ∈ B) →
      ∀ e ∈ B, endMatch H₁.partner H₂.partner e ∈ A := fun A B hAB hf hmaps e he ↦ by
    have hinj : Set.InjOn (endMatch H₁.partner H₂.partner) (A : Set (Fin n × Bool)) :=
      fun a ha b hb hab ↦ by
        have := congrArg (endMatch H₁.partner H₂.partner) hab
        rwa [endMatch_endMatch H₁.involutive H₂.involutive (hf a ha),
          endMatch_endMatch H₁.involutive H₂.involutive (hf b hb)] at this
    have himg : A.image (endMatch H₁.partner H₂.partner) = B :=
      eq_of_subset_of_card_le
        (fun _ hx ↦ by obtain ⟨y, hy, rfl⟩ := mem_image.mp hx; exact hmaps y hy)
        (by rw [card_image_of_injOn hinj, hAB])
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (himg.symm ▸ he)
    rwa [endMatch_endMatch H₁.involutive H₂.involutive (hf a ha)]
  have hstep : (∀ e ∈ E₁, endMatch H₁.partner H₂.partner e ∈ E₂) ↔
      (∀ e ∈ E₂, endMatch H₁.partner H₂.partner e ∈ E₁) :=
    ⟨hbij E₁ E₂ ((hcard H₁ false).trans (hcard H₂ true).symm) (fun e he ↦ hfix e (Or.inl he)),
     hbij E₂ E₁ ((hcard H₂ true).trans (hcard H₁ false).symm) (fun e he ↦ hfix e (Or.inr he))⟩
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    (hcond false).trans (hstep.trans (hcond true).symm)

/-! ### Section 3: Planar Endpoint Matching -/

/-- Circular boundary index on `Fin n × Bool`: top open strands `0, …, n - 1` left to right,
followed by bottom open strands `n - 1, …, 0` right to left. -/
def ColoredHalfDiagram.boundaryIdx {n : ℕ} (x : Fin n × Bool) : ℕ :=
  if x.2 then 2 * n - 1 - x.1.1 else x.1.1
theorem ColoredHalfDiagram.boundaryIdx_def {n : ℕ} (x : Fin n × Bool) :
    ColoredHalfDiagram.boundaryIdx x = if x.2 then 2 * n - 1 - x.1.1 else x.1.1 := by
  unfold ColoredHalfDiagram.boundaryIdx; rfl
@[simp] theorem ColoredHalfDiagram.boundaryIdx_false {n : ℕ} (i : Fin n) :
    ColoredHalfDiagram.boundaryIdx (i, false) = i.1 := by simp [ColoredHalfDiagram.boundaryIdx_def]
@[simp] theorem ColoredHalfDiagram.boundaryIdx_true {n : ℕ} (i : Fin n) :
    ColoredHalfDiagram.boundaryIdx (i, true) = 2 * n - 1 - i.1 := by
  simp [ColoredHalfDiagram.boundaryIdx_def]
theorem ColoredHalfDiagram.boundaryIdx_lt {n : ℕ} (x : Fin n × Bool) :
    ColoredHalfDiagram.boundaryIdx x < 2 * n := by
  rcases x with ⟨i, b⟩; cases b <;>
    simp only [ColoredHalfDiagram.boundaryIdx_false, ColoredHalfDiagram.boundaryIdx_true] <;> omega
private lemma boundaryIdx_sideSwap_lt_iff {n : ℕ} (x y : Fin n × Bool) :
    ColoredHalfDiagram.boundaryIdx (sideSwap y) < ColoredHalfDiagram.boundaryIdx (sideSwap x) ↔
      ColoredHalfDiagram.boundaryIdx x < ColoredHalfDiagram.boundaryIdx y := by
  rcases x with ⟨i, bx⟩; rcases y with ⟨j, by_⟩
  cases bx <;> cases by_ <;> simp only [sideSwap, Bool.not_false, Bool.not_true,
    ColoredHalfDiagram.boundaryIdx_false, ColoredHalfDiagram.boundaryIdx_true] <;> omega
private lemma invStep_swap {V : Type*} (f₁ f₂ : V → V) (x : V × Bool) :
    invStep f₂ f₁ (sideSwap x) = sideSwap (invStep f₁ f₂ x) := by
  rcases x with ⟨v, b⟩; cases b <;> rfl
private lemma invRel_map {V : Type*} {f₁ f₂ g₁ g₂ : V → V} (ρ : V → V)
    (h1 : ∀ w, InvRel g₁ g₂ (ρ w) (ρ (f₁ w))) (h2 : ∀ w, InvRel g₁ g₂ (ρ w) (ρ (f₂ w)))
    {a b : V} (h : InvRel f₁ f₂ a b) : InvRel g₁ g₂ (ρ a) (ρ b) := by
  induction h with
  | rel x _ hab => exact hab.elim (fun h ↦ h ▸ h1 x) (fun h ↦ h ▸ h2 x)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
private lemma endMatch_swap {V : Type*} [Finite V] {f₁ f₂ : V → V}
    (h₁ : Function.Involutive f₁) (h₂ : Function.Involutive f₂)
    {x : V × Bool} (hx : invStep f₁ f₂ x = x) :
    endMatch f₂ f₁ (sideSwap x) = sideSwap (endMatch f₁ f₂ x) := by
  have hx' : invStep f₂ f₁ (sideSwap x) = sideSwap x := by rw [invStep_swap, hx]
  have hy' : invStep f₂ f₁ (sideSwap (endMatch f₁ f₂ x)) = sideSwap (endMatch f₁ f₂ x) := by
    rw [invStep_swap, invStep_endMatch h₁ h₂ hx]
  have hrel := invRel_map (f₁ := f₁) (f₂ := f₂) (g₁ := f₂) (g₂ := f₁) id
    (fun w ↦ Relation.EqvGen.rel _ _ (Or.inr rfl))
    (fun w ↦ Relation.EqvGen.rel _ _ (Or.inl rfl)) (invRel_endMatch f₁ f₂ x)
  exact ((invRel_iff_eq_or_endMatch h₂ h₁ hx' hy').mp hrel).elim
    (fun hEq ↦ (endMatch_ne_self h₁ h₂ hx (sideSwap_invol.injective hEq)).elim) Eq.symm
private lemma mem_erase_pair {α : Type*} [DecidableEq α] {s : Finset α} {a c x : α}
    (hx : x ∈ (s.erase a).erase c) : x ≠ c ∧ x ≠ a ∧ x ∈ s :=
  ⟨(mem_erase.mp hx).1, (mem_erase.mp (mem_erase.mp hx).2).1,
    (mem_erase.mp (mem_erase.mp hx).2).2⟩
private lemma ncInv_exists_innermost {n : ℕ} {s : Finset (Fin n)} (I : NCInv s)
    (h : ∃ x ∈ s, I.f x ≠ x) :
    ∃ a ∈ s, ∃ c ∈ s, a < c ∧ I.f a = c ∧ ∀ b ∈ s, ¬(a < b ∧ b < c) := by
  let A : Finset (Fin n) := s.filter fun x ↦ x < I.f x
  have hAne : A.Nonempty := by
    obtain ⟨x, hxs, hne⟩ := h
    exact (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ ⟨I.f x, mem_filter.mpr ⟨I.maps x hxs, by rwa [I.invol x]⟩⟩)
      (fun hgt ↦ ⟨x, mem_filter.mpr ⟨hxs, hgt⟩⟩)
  obtain ⟨a, haA, hmin⟩ := A.exists_min_image (fun x ↦ (I.f x).1 - x.1) hAne
  have ⟨has, halt⟩ := mem_filter.mp haA
  refine ⟨a, has, I.f a, I.maps a has, halt, rfl, fun b hbs ⟨hab, hbc⟩ ↦ ?_⟩
  have hnc := I.nc a has b hbs (I.f a) (I.maps a has) hab hbc rfl
  rcases lt_or_gt_of_ne hnc.2.2 with hblt | hbgt
  · have hle := hmin (I.f b) (mem_filter.mpr ⟨I.maps b hbs, by rwa [I.invol b]⟩)
    rw [I.invol b] at hle; omega
  · have hle := hmin b (mem_filter.mpr ⟨hbs, hbgt⟩); omega
private def ncInvErase {n : ℕ} {s : Finset (Fin n)} (I : NCInv s)
    {a c : Fin n} (hfac : I.f a = c) : NCInv ((s.erase a).erase c) where
  f x := if x = a ∨ x = c then x else I.f x
  invol x := by
    have hfca : I.f c = a := by rw [← hfac, I.invol]
    by_cases h1 : x = a ∨ x = c; · simp [h1]
    · push Not at h1
      have h2 : ¬(I.f x = a ∨ I.f x = c) := fun h ↦ h.elim
        (fun h ↦ h1.2 (by rw [← I.invol x, h, hfac]))
        (fun h ↦ h1.1 (by rw [← I.invol x, h, hfca]))
      simp [h1, h2, I.invol x]
  maps x hx := by
    have ⟨hxc, hxa, hxs⟩ := mem_erase_pair hx; have hfca : I.f c = a := by rw [← hfac, I.invol]
    simp only [hxa, hxc, or_self, ↓reduceIte]
    exact mem_erase.mpr ⟨fun h ↦ hxa (by rw [← I.invol x, h, hfca]),
      mem_erase.mpr ⟨fun h ↦ hxc (by rw [← I.invol x, h, hfac]), I.maps x hxs⟩⟩
  nc p hp q hq r hr hpq hqr hpr := by
    have ⟨hpc, hpa, hps⟩ := mem_erase_pair hp; have ⟨hqc, hqa, hqs⟩ := mem_erase_pair hq
    simp only [hpa, hpc, or_self, ↓reduceIte] at hpr; simp only [hqa, hqc, or_self, ↓reduceIte]
    exact I.nc p hps q hqs r (mem_erase_pair hr).2.2 hpq hqr hpr
private lemma endMatch_of_retract {V : Type*} [Finite V] {f₁ f₂ g₁ g₂ : V → V}
    (hg₁ : Function.Involutive g₁) (hg₂ : Function.Involutive g₂) (ρ : V → V)
    (h1 : ∀ w, InvRel g₁ g₂ (ρ w) (ρ (f₁ w))) (h2 : ∀ w, InvRel g₁ g₂ (ρ w) (ρ (f₂ w)))
    {u v u' v' : V × Bool} (hfu' : invStep g₁ g₂ u' = u') (hfv' : invStep g₁ g₂ v' = v')
    (hρu : ρ u.1 = u'.1) (hρv : ρ v.1 = v'.1) (hne : u' ≠ v')
    (huv : endMatch f₁ f₂ u = v) : endMatch g₁ g₂ u' = v' := by
  have hrel : InvRel g₁ g₂ u'.1 v'.1 := by
    rw [← hρu, ← hρv]; exact invRel_map ρ h1 h2 (huv ▸ invRel_endMatch f₁ f₂ u)
  exact ((invRel_iff_eq_or_endMatch hg₁ hg₂ hfu' hfv').mp hrel).elim
    (fun hEq ↦ (hne hEq.symm).elim) Eq.symm

private abbrev NCPropAt {n : ℕ} {s : Finset (Fin n)} (I₁ I₂ : NCInv s) : Prop :=
  ∀ x₁ x₂ x₃ x₄ : Fin n × Bool, x₁.1 ∈ s → x₂.1 ∈ s → x₃.1 ∈ s → x₄.1 ∈ s →
    invStep I₁.f I₂.f x₁ = x₁ → invStep I₁.f I₂.f x₂ = x₂ →
    invStep I₁.f I₂.f x₃ = x₃ → invStep I₁.f I₂.f x₄ = x₄ →
    ColoredHalfDiagram.boundaryIdx x₁ < ColoredHalfDiagram.boundaryIdx x₂ →
    ColoredHalfDiagram.boundaryIdx x₂ < ColoredHalfDiagram.boundaryIdx x₃ →
    ColoredHalfDiagram.boundaryIdx x₃ < ColoredHalfDiagram.boundaryIdx x₄ →
    endMatch I₁.f I₂.f x₁ = x₃ → endMatch I₁.f I₂.f x₂ = x₄ → False
private abbrev NCProp {n : ℕ} (s : Finset (Fin n)) : Prop := ∀ I₁ I₂ : NCInv s, NCPropAt I₁ I₂
private lemma invStep_fst {V : Type*} {f₁ f₂ : V → V} {v : V} :
    (invStep f₁ f₂ (v, false) = (v, false) → f₁ v = v) ∧
      (invStep f₁ f₂ (v, true) = (v, true) → f₂ v = v) :=
  ⟨fun h ↦ by simpa [invStep] using congrArg Prod.fst h,
   fun h ↦ by simpa [invStep] using congrArg Prod.fst h⟩
private def ncInvSplice {n : ℕ} {s : Finset (Fin n)} (I₂ : NCInv s)
    {a c : Fin n} (has : a ∈ s) (hcs : c ∈ s) (hac : a < c) (hgap : ∀ b ∈ s, ¬(a < b ∧ b < c))
    (h2aa : I₂.f a ≠ a) (h2cc : I₂.f c ≠ c) (h2ac : I₂.f a ≠ c) :
    NCInv ((s.erase a).erase c) where
  f z := if z = a ∨ z = c then z else if z = I₂.f a then I₂.f c
    else if z = I₂.f c then I₂.f a else I₂.f z
  invol z := by
    have hva : I₂.f c ≠ a := fun h ↦ h2ac (by rw [← h, I₂.invol])
    have huv : I₂.f a ≠ I₂.f c := fun h ↦ ne_of_lt hac (I₂.invol.injective h)
    by_cases h1 : z = a ∨ z = c; · simp [h1]
    · push Not at h1
      by_cases hzu : z = I₂.f a; · subst hzu; simp [h1.1, h1.2, hva, h2cc, huv.symm]
      · by_cases hzv : z = I₂.f c; · subst hzv; simp [h1.1, h1.2, h2aa, h2ac, huv.symm]
        · have hfz : ¬(I₂.f z = a ∨ I₂.f z = c) := fun h ↦ h.elim
            (fun h ↦ hzu (by rw [← I₂.invol z, h])) (fun h ↦ hzv (by rw [← I₂.invol z, h]))
          simp [h1.1, h1.2, hzu, hzv, hfz,
            show I₂.f z ≠ I₂.f a from fun h ↦ h1.1 (I₂.invol.injective h),
            show I₂.f z ≠ I₂.f c from fun h ↦ h1.2 (I₂.invol.injective h), I₂.invol z]
  maps z hz := by
    have hva : I₂.f c ≠ a := fun h ↦ h2ac (by rw [← h, I₂.invol])
    have ⟨hzc, hza, hzs⟩ := mem_erase_pair hz; simp only [hza, hzc, or_self, ↓reduceIte]
    split_ifs with hzu hzv
    · exact mem_erase.mpr ⟨h2cc, mem_erase.mpr ⟨hva, I₂.maps c hcs⟩⟩
    · exact mem_erase.mpr ⟨h2ac, mem_erase.mpr ⟨h2aa, I₂.maps a has⟩⟩
    · exact mem_erase.mpr ⟨fun h ↦ hzv (by rw [← I₂.invol z, h]),
        mem_erase.mpr ⟨fun h ↦ hzu (by rw [← I₂.invol z, h]), I₂.maps z hzs⟩⟩
  nc p hp q hq r hr hpq hqr hpr := by
    have hva : I₂.f c ≠ a := fun h ↦ h2ac (by rw [← h, I₂.invol])
    have huv : I₂.f a ≠ I₂.f c := fun h ↦ ne_of_lt hac (I₂.invol.injective h)
    set u := I₂.f a; set v := I₂.f c; have hus := I₂.maps a has; have hvs := I₂.maps c hcs
    have h2u : I₂.f u = a := I₂.invol a; have h2v : I₂.f v = c := I₂.invol c
    have ⟨hpc, hpa, hps⟩ := mem_erase_pair hp; have ⟨hqc, hqa, hqs⟩ := mem_erase_pair hq
    have ⟨hrc, hra, hrs⟩ := mem_erase_pair hr
    simp only [hpa, hpc, or_self, ↓reduceIte] at hpr; simp only [hqa, hqc, or_self, ↓reduceIte]
    have hno : ∀ z ∈ s, z ≠ a → z ≠ c → z < a ∨ c < z := fun z hzs hza hzc ↦
      (lt_or_gt_of_ne hza).imp_right fun h ↦
        (lt_or_gt_of_ne hzc).resolve_left fun h' ↦ hgap z hzs ⟨h, h'⟩
    by_cases hpu : p = u
    · subst hpu; simp only [↓reduceIte] at hpr; subst hpr
      simp only [ne_of_gt hpq, ne_of_lt hqr, ↓reduceIte]
      rcases hno u hus h2aa h2ac with hu_lt | hu_gt <;>
        rcases hno v hvs hva h2cc with hv_lt | hv_gt
      · exact (lt_asymm (h2v ▸ (I₂.nc u hus v hvs a has (hpq.trans hqr) hv_lt h2u).2.1) hac).elim
      · rcases hno q hqs hqa hqc with hq_lt | hq_gt
        · have hnc := I₂.nc u hus q hqs a has hpq hq_lt h2u
          exact ⟨hnc.1, hnc.2.1.trans (hac.trans hv_gt), hnc.2.2⟩
        · have hnc := I₂.nc c hcs q hqs v hvs hq_gt hqr rfl
          exact ⟨(hu_lt.trans hac).trans hnc.1, hnc.2.1, hnc.2.2⟩
      · exact (lt_asymm (hpq.trans hqr) ((hv_lt.trans hac).trans hu_gt)).elim
      · exact (lt_asymm (h2u ▸ (I₂.nc c hcs u hus v hvs hu_gt (hpq.trans hqr) rfl).1) hac).elim
    · by_cases hpv : p = v
      · subst hpv; simp only [huv.symm, ↓reduceIte] at hpr; subst hpr
        have hqu : q ≠ u := ne_of_lt hqr; have hqv : q ≠ v := ne_of_gt hpq
        simp only [hqu, hqv, ↓reduceIte]
        rcases hno u hus h2aa h2ac with hu_lt | hu_gt <;>
          rcases hno v hvs hva h2cc with hv_lt | hv_gt
        · have hnc := I₂.nc v hvs q hqs c hcs hpq (hqr.trans (hu_lt.trans hac)) h2v
          refine ⟨hnc.1, by_contra fun hge ↦ ?_, hnc.2.2⟩
          rcases eq_or_lt_of_le (not_lt.mp hge) with hEq | hgt
          · exact hqa (by rw [← I₂.invol q, ← hEq, h2u])
          · rcases hno (I₂.f q) (I₂.maps q hqs) (fun h ↦ hqu (by rw [← I₂.invol q, h]))
              (fun h ↦ hqv (by rw [← I₂.invol q, h])) with hlt_a | hgt_c
            · exact lt_asymm hqr (I₂.invol q ▸
                (I₂.nc u hus (I₂.f q) (I₂.maps q hqs) a has hgt hlt_a h2u).1)
            · exact lt_asymm hnc.2.1 hgt_c
        · exact (lt_asymm (hpq.trans hqr) ((hu_lt.trans hac).trans hv_gt)).elim
        · exact (lt_asymm (I₂.nc v hvs a has c hcs hv_lt hac h2v).2.1 hu_gt).elim
        · have hnc := I₂.nc a has q hqs u hus ((hac.trans hv_gt).trans hpq) hqr rfl
          refine ⟨by_contra fun hle ↦ ?_, hnc.2.1, hnc.2.2⟩
          rcases eq_or_lt_of_le (not_lt.mp hle) with hEq | hlt
          · exact hqc (by rw [← I₂.invol q, hEq, h2v])
          · rcases hno (I₂.f q) (I₂.maps q hqs) (fun h ↦ hqu (by rw [← I₂.invol q, h]))
              (fun h ↦ hqv (by rw [← I₂.invol q, h])) with hlt_a | hgt_c
            · exact lt_asymm hnc.1 hlt_a
            · exact lt_asymm hpq (I₂.invol q ▸
                (I₂.nc c hcs (I₂.f q) (I₂.maps q hqs) v hvs hgt_c hlt rfl).2.1)
      · simp only [hpu, hpv, ↓reduceIte] at hpr; have hnc := I₂.nc p hps q hqs r hrs hpq hqr hpr
        split_ifs with hqu hqv
        · subst hqu; rw [h2u] at hnc
          have hnc2 := I₂.nc p hps c hcs r hrs (hnc.1.trans hac)
            ((hno r hrs hra hrc).resolve_left fun h ↦ lt_asymm hnc.2.1 h) hpr
          exact ⟨hnc2.1, hnc2.2.1, huv.symm⟩
        · subst hqv; rw [h2v] at hnc
          have hnc2 := I₂.nc p hps a has r hrs
            ((hno p hps hpa hpc).resolve_right fun h ↦ lt_asymm hnc.1 h) (hac.trans hnc.2.1) hpr
          exact ⟨hnc2.1, hnc2.2.1, huv⟩
        · exact hnc
private lemma ncInv_case3_step {n : ℕ} {s : Finset (Fin n)} (I₁ I₂ : NCInv s)
    {a₀ c₀ : Fin n} (ha₀s : a₀ ∈ s) (hc₀s : c₀ ∈ s) (hne : a₀ ≠ c₀)
    (h1ac : I₁.f a₀ = c₀) (hgap : ∀ b ∈ s, b ≠ a₀ → b ≠ c₀ → (b < a₀ ↔ b < c₀))
    (h2a : I₂.f a₀ = a₀) (h2c : I₂.f c₀ ≠ c₀) (ih : NCProp ((s.erase a₀).erase c₀)) :
    NCPropAt I₁ I₂ := by
  intro x₁ x₂ x₃ x₄ hx₁s hx₂s hx₃s hx₄s hf₁ hf₂ hf₃ hf₄ h12 h23 h34 hm13 hm24
  let s' := (s.erase a₀).erase c₀; let y := I₂.f c₀; have hys := I₂.maps c₀ hc₀s
  have hya : y ≠ a₀ := fun h ↦ hne (by rw [← I₂.invol c₀, ← h2a]; exact congrArg I₂.f h.symm)
  have hys' : y ∈ s' := mem_erase.mpr ⟨h2c, mem_erase.mpr ⟨hya, hys⟩⟩
  have h2y : I₂.f y = c₀ := I₂.invol c₀; have h1ca : I₁.f c₀ = a₀ := by rw [← h1ac, I₁.invol]
  let J₁ : NCInv s' := ncInvErase I₁ h1ac
  let J₂ : NCInv s' :=
    { f := fun z ↦ if z = a₀ ∨ z = c₀ ∨ z = y then z else I₂.f z
      invol := fun z ↦ by
        by_cases hz : z = a₀ ∨ z = c₀ ∨ z = y; · simp [hz]
        · push Not at hz
          have hz' : ¬(I₂.f z = a₀ ∨ I₂.f z = c₀ ∨ I₂.f z = y) := by
            rintro (h | h | h)
            · exact hz.1 (by rw [← I₂.invol z, h, h2a])
            · exact hz.2.2 (by rw [← I₂.invol z, h])
            · exact hz.2.1 (by rw [← I₂.invol z, h, h2y])
          simp [hz, hz', I₂.invol z]
      maps := fun z hz ↦ by
        have ⟨hzc, hza, hzs⟩ := mem_erase_pair hz
        by_cases hzy : z = y; · subst hzy; simpa using hys'
        · simp only [hza, hzc, hzy, or_self, ↓reduceIte]
          exact mem_erase.mpr ⟨fun h ↦ hzy (by rw [← I₂.invol z, h]),
            mem_erase.mpr ⟨fun h ↦ hza (by rw [← I₂.invol z, h, h2a]), I₂.maps z hzs⟩⟩
      nc := fun p hp q hq r hr hpq hqr hpr ↦ by
        have ⟨hpc, hpa, hps⟩ := mem_erase_pair hp; have ⟨hqc, hqa, hqs⟩ := mem_erase_pair hq
        have ⟨hrc, hra, hrs⟩ := mem_erase_pair hr
        have hpy : p ≠ y := fun h ↦ ne_of_lt (hpq.trans hqr) (by subst h; simpa using hpr)
        simp only [hpa, hpc, hpy, or_self, ↓reduceIte] at hpr
        have hqy : q ≠ y := fun h ↦ by
          subst h; have hnc := I₂.nc p hps y hys r hrs hpq hqr hpr; rw [h2y] at hnc
          have ha₀r : a₀ < r := by_contra fun hle ↦
            not_lt.mpr hnc.2.1.le ((hgap r hrs hra hrc).mp (lt_of_le_of_ne (not_lt.mp hle) hra))
          exact (I₂.nc p hps a₀ ha₀s r hrs ((hgap p hps hpa hpc).mpr hnc.1) ha₀r hpr).2.2 h2a
        simp only [hqa, hqc, hqy, or_self, ↓reduceIte]
        exact I₂.nc p hps q hqs r hrs hpq hqr hpr }
  let φ : Fin n × Bool → Fin n × Bool := fun x ↦ if x = (a₀, true) then (y, true) else x
  have hφ_mem : ∀ x, x.1 ∈ s → invStep I₁.f I₂.f x = x → (φ x).1 ∈ s' := fun ⟨v, b⟩ hvs hfx ↦ by
    by_cases hEq : (v, b) = (a₀, true); · simp [φ, hEq, hys']
    · simp only [φ, hEq, ↓reduceIte]
      refine mem_erase.mpr ⟨fun h ↦ ?_, mem_erase.mpr ⟨fun h ↦ ?_, hvs⟩⟩ <;> (subst h; cases b)
      · exact hne (h1ca.symm.trans (invStep_fst.1 hfx))
      · exact h2c (invStep_fst.2 hfx)
      · exact hne ((invStep_fst.1 hfx).symm.trans h1ac)
      · exact hEq rfl
  have hφ_fix : ∀ x, x.1 ∈ s → invStep I₁.f I₂.f x = x → invStep J₁.f J₂.f (φ x) = φ x :=
    fun ⟨v, b⟩ hvs hfx ↦ by
      by_cases hEq : (v, b) = (a₀, true); · simp [φ, hEq, invStep, J₂]
      · have hmem := hφ_mem (v, b) hvs hfx; simp only [φ, hEq, ↓reduceIte] at hmem ⊢
        have ⟨hvc, hva, _⟩ := mem_erase_pair hmem; cases b
        · simp [invStep, J₁, ncInvErase, hva, hvc, invStep_fst.1 hfx]
        · have hv2 := invStep_fst.2 hfx
          have hvy : v ≠ y := fun h ↦ h2c ((h.symm.trans hv2.symm).trans (h ▸ h2y))
          simp [invStep, J₂, hva, hvc, hvy, hv2]
  have hφ_lt : ∀ u v, u.1 ∈ s → v.1 ∈ s → invStep I₁.f I₂.f u = u → invStep I₁.f I₂.f v = v →
      ColoredHalfDiagram.boundaryIdx u < ColoredHalfDiagram.boundaryIdx v →
      ColoredHalfDiagram.boundaryIdx (φ u) < ColoredHalfDiagram.boundaryIdx (φ v) := by
    intro u v hus hvs hfu hfv huv
    have hbetw : ∀ w ∈ s', I₂.f w = w → (w < a₀ ↔ w < y) := fun w hws' h2w ↦ by
      have ⟨hwc, hwa, hws⟩ := mem_erase_pair hws'
      have hwy : w ≠ y := fun h ↦ h2c ((h.symm.trans h2w.symm).trans (h ▸ h2y))
      refine ⟨fun hlt ↦ by_contra fun hge ↦ (I₂.nc y hys w hws c₀ hc₀s
          (lt_of_le_of_ne (not_lt.mp hge) hwy.symm) ((hgap w hws hwa hwc).mp hlt) h2y).2.2 h2w,
        fun hlt ↦ by_contra fun hge ↦ ?_⟩
      have haw : a₀ < w := lt_of_le_of_ne (not_lt.mp hge) hwa.symm
      have hcw : c₀ < w := by_contra fun hle ↦
        not_lt.mpr haw.le ((hgap w hws hwa hwc).mpr (lt_of_le_of_ne (not_lt.mp hle) hwc))
      exact (I₂.nc c₀ hc₀s w hws y hys hcw hlt rfl).2.2 h2w
    by_cases hu : u = (a₀, true) <;> by_cases hv : v = (a₀, true)
    · exact (lt_irrefl _ (hu ▸ hv ▸ huv)).elim
    · subst hu; have hvm := hφ_mem v hvs hfv; simp only [φ, hv, ↓reduceIte] at hvm ⊢
      rcases v with ⟨w, b⟩; cases b
      · simp only [ColoredHalfDiagram.boundaryIdx_true,
          ColoredHalfDiagram.boundaryIdx_false] at huv; omega
      · simp only [ColoredHalfDiagram.boundaryIdx_true] at huv ⊢
        have hwy : w < y := (hbetw w hvm (invStep_fst.2 hfv)).mp (by omega); omega
    · subst hv; have hum := hφ_mem u hus hfu; simp only [φ, hu, ↓reduceIte] at hum ⊢
      rcases u with ⟨w, b⟩; cases b
      · simp only [ColoredHalfDiagram.boundaryIdx_false,
          ColoredHalfDiagram.boundaryIdx_true]; omega
      · simp only [ColoredHalfDiagram.boundaryIdx_true] at huv ⊢
        have h2w := invStep_fst.2 hfu
        have hwy : ¬(w < y) := mt (hbetw w hum h2w).mpr (by omega)
        have hwy' : w ≠ y := fun h ↦ h2c ((h.symm.trans h2w.symm).trans (h ▸ h2y)); omega
    · simp only [φ, hu, hv, ↓reduceIte]; exact huv
  let ρ : Fin n → Fin n := fun z ↦ if z = a₀ ∨ z = c₀ then y else z
  have hρ1 : ∀ w, InvRel J₁.f J₂.f (ρ w) (ρ (I₁.f w)) := fun w ↦ by
    by_cases hw : w = a₀ ∨ w = c₀
    · rcases hw with rfl | rfl <;> simpa [ρ, h1ac, h1ca] using Relation.EqvGen.refl _
    · push Not at hw
      have hw' : ¬(I₁.f w = a₀ ∨ I₁.f w = c₀) := fun h ↦ h.elim
        (fun h ↦ hw.2 (by rw [← I₁.invol w, h, h1ac]))
        (fun h ↦ hw.1 (by rw [← I₁.invol w, h, h1ca]))
      simp only [ρ, hw.1, hw.2, hw', or_self, ↓reduceIte]
      exact Relation.EqvGen.rel _ _ (Or.inl (by simp [J₁, ncInvErase, hw.1, hw.2]))
  have hρ2 : ∀ w, InvRel J₁.f J₂.f (ρ w) (ρ (I₂.f w)) := fun w ↦ by
    by_cases hwa : w = a₀; · subst hwa; simpa [ρ, h2a] using Relation.EqvGen.refl _
    · by_cases hwc : w = c₀; · subst hwc; simpa [ρ, y] using Relation.EqvGen.refl _
      · by_cases hwy : w = y; · subst hwy; simpa [ρ, h2y] using Relation.EqvGen.refl _
        · have hw' : ¬(I₂.f w = a₀ ∨ I₂.f w = c₀) := fun h ↦ h.elim
            (fun h ↦ hwa (by rw [← I₂.invol w, h, h2a])) (fun h ↦ hwy (by rw [← I₂.invol w, h]))
          simp only [ρ, hwa, hwc, hw', or_self, ↓reduceIte]
          exact Relation.EqvGen.rel _ _ (Or.inr (by simp [J₂, hwa, hwc, hwy]))
  have hρ_eq : ∀ z, z.1 ∈ s → invStep I₁.f I₂.f z = z → ρ z.1 = (φ z).1 := fun z hzs hfz ↦ by
    by_cases hEq : z = (a₀, true); · subst hEq; simp [ρ, φ]
    · have hm := hφ_mem z hzs hfz; simp only [φ, hEq, ↓reduceIte] at hm ⊢
      have ⟨hzc, hza, _⟩ := mem_erase_pair hm; simp [ρ, hza, hzc]
  have hrel_φ : ∀ u v, u.1 ∈ s → v.1 ∈ s → invStep I₁.f I₂.f u = u → invStep I₁.f I₂.f v = v →
      endMatch I₁.f I₂.f u = v → endMatch J₁.f J₂.f (φ u) = φ v := fun u v hus hvs hfu hfv huv ↦
    endMatch_of_retract J₁.invol J₂.invol ρ hρ1 hρ2 (hφ_fix u hus hfu) (hφ_fix v hvs hfv)
      (hρ_eq u hus hfu) (hρ_eq v hvs hfv) (fun hEq ↦ by
        by_cases hu : u = (a₀, true) <;> by_cases hv : v = (a₀, true)
        · exact endMatch_ne_self I₁.invol I₂.invol hfu (huv.trans (hv.trans hu.symm))
        · subst hu; simp only [φ, hv, ↓reduceIte] at hEq
          exact h2c ((invStep_fst.2 (hEq ▸ hfv)).symm.trans h2y)
        · subst hv; simp only [φ, hu, ↓reduceIte] at hEq
          exact h2c ((invStep_fst.2 (hEq.symm ▸ hfu)).symm.trans h2y)
        · simp only [φ, hu, hv, ↓reduceIte] at hEq
          exact endMatch_ne_self I₁.invol I₂.invol hfu (huv.trans hEq.symm)) huv
  exact ih J₁ J₂ (φ x₁) (φ x₂) (φ x₃) (φ x₄) (hφ_mem x₁ hx₁s hf₁) (hφ_mem x₂ hx₂s hf₂)
    (hφ_mem x₃ hx₃s hf₃) (hφ_mem x₄ hx₄s hf₄) (hφ_fix x₁ hx₁s hf₁) (hφ_fix x₂ hx₂s hf₂)
    (hφ_fix x₃ hx₃s hf₃) (hφ_fix x₄ hx₄s hf₄) (hφ_lt x₁ x₂ hx₁s hx₂s hf₁ hf₂ h12)
    (hφ_lt x₂ x₃ hx₂s hx₃s hf₂ hf₃ h23) (hφ_lt x₃ x₄ hx₃s hx₄s hf₃ hf₄ h34)
    (hrel_φ x₁ x₃ hx₁s hx₃s hf₁ hf₃ hm13) (hrel_φ x₂ x₄ hx₂s hx₄s hf₂ hf₄ hm24)
private lemma ncInv_step_of_arch {n : ℕ} {s : Finset (Fin n)} (I₁ I₂ : NCInv s)
    (h1arch : ∃ x ∈ s, I₁.f x ≠ x) (ih : ∀ s' : Finset (Fin n), #s' < #s → NCProp s') :
    NCPropAt I₁ I₂ := by
  intro x₁ x₂ x₃ x₄ hx₁s hx₂s hx₃s hx₄s hf₁ hf₂ hf₃ hf₄ h12 h23 h34 hm13 hm24
  obtain ⟨a, has, c, hcs, hac, h1ac, hgap⟩ := ncInv_exists_innermost I₁ h1arch
  let s' := (s.erase a).erase c
  have hs'_lt : #s' < #s := by
    have h1 : c ∈ s.erase a := mem_erase.mpr ⟨ne_of_gt hac, hcs⟩
    dsimp [s']; rw [card_erase_of_mem h1, card_erase_of_mem has]
    have : 2 ≤ #s := Finset.one_lt_card.mpr ⟨a, has, c, hcs, ne_of_lt hac⟩; omega
  have hgap_iff : ∀ b ∈ s, b ≠ a → b ≠ c → (b < a ↔ b < c) := fun b hbs hba hbc ↦
    ⟨fun h ↦ h.trans hac, fun h ↦ (lt_or_gt_of_ne hba).resolve_right fun hgt ↦ hgap b hbs ⟨hgt, h⟩⟩
  have h1ca : I₁.f c = a := by rw [← h1ac, I₁.invol]
  let J₁ : NCInv s' := ncInvErase I₁ h1ac
  have hmem_of_ne : I₂.f a ≠ a → I₂.f c ≠ c → ∀ x, x.1 ∈ s →
      invStep I₁.f I₂.f x = x → x.1 ∈ s' := fun h2a h2c ⟨v, b⟩ hvs hfx ↦ by
    refine mem_erase.mpr ⟨fun h ↦ ?_, mem_erase.mpr ⟨fun h ↦ ?_, hvs⟩⟩ <;>
      (dsimp at h; subst v; cases b)
    · exact ne_of_gt hac ((invStep_fst.1 hfx).symm.trans h1ca)
    · exact h2c (invStep_fst.2 hfx)
    · exact ne_of_lt hac ((invStep_fst.1 hfx).symm.trans h1ac)
    · exact h2a (invStep_fst.2 hfx)
  have hfinish : ∀ (J₂ : NCInv s') (ρ : Fin n → Fin n),
      (∀ w, InvRel J₁.f J₂.f (ρ w) (ρ (I₁.f w))) → (∀ w, InvRel J₁.f J₂.f (ρ w) (ρ (I₂.f w))) →
      (∀ z ∈ s', ρ z = z) →
      (∀ x, x.1 ∈ s' → invStep I₁.f I₂.f x = x → invStep J₁.f J₂.f x = x) →
      x₁.1 ∈ s' → x₂.1 ∈ s' → x₃.1 ∈ s' → x₄.1 ∈ s' → False :=
    fun J₂ ρ hρ1 hρ2 hρid hfix' hx1' hx2' hx3' hx4' ↦
      have hm : ∀ u v, u.1 ∈ s' → v.1 ∈ s' → invStep I₁.f I₂.f u = u →
          invStep I₁.f I₂.f v = v → endMatch I₁.f I₂.f u = v → endMatch J₁.f J₂.f u = v :=
        fun u v hu hv hfu hfv huv ↦
          endMatch_of_retract J₁.invol J₂.invol ρ hρ1 hρ2 (hfix' u hu hfu) (hfix' v hv hfv)
            (hρid _ hu) (hρid _ hv)
            (fun hEq ↦ endMatch_ne_self I₁.invol I₂.invol hfu (huv.trans hEq.symm)) huv
      ih s' hs'_lt J₁ J₂ x₁ x₂ x₃ x₄ hx1' hx2' hx3' hx4' (hfix' x₁ hx1' hf₁) (hfix' x₂ hx2' hf₂)
        (hfix' x₃ hx3' hf₃) (hfix' x₄ hx4' hf₄) h12 h23 h34
        (hm x₁ x₃ hx1' hx3' hf₁ hf₃ hm13) (hm x₂ x₄ hx2' hx4' hf₂ hf₄ hm24)
  have hρ1_col : ∀ (J₂ : NCInv s') (w : Fin n),
      InvRel J₁.f J₂.f (if w = c then a else w) (if I₁.f w = c then a else I₁.f w) := fun J₂ w ↦ by
    by_cases hwa : w = a; · subst hwa; simpa [h1ac] using Relation.EqvGen.refl _
    by_cases hwc : w = c; · subst hwc; simpa [h1ca] using Relation.EqvGen.refl _
    have hw' : I₁.f w ≠ c := fun h ↦ hwa (by rw [← I₁.invol w, h, h1ca])
    simp only [hwc, hw', ↓reduceIte]
    exact Relation.EqvGen.rel _ _ (Or.inl (by simp [J₁, ncInvErase, hwa, hwc]))
  have hfix_agree : ∀ (J₂ : NCInv s'), (∀ z ∈ s', J₂.f z = I₂.f z) →
      ∀ x, x.1 ∈ s' → invStep I₁.f I₂.f x = x → invStep J₁.f J₂.f x = x :=
    fun J₂ hag ⟨v, b⟩ hvs' hfx ↦ by
      have ⟨hvc, hva, _⟩ := mem_erase_pair hvs'; cases b
      · simp [invStep, J₁, ncInvErase, hva, hvc, invStep_fst.1 hfx]
      · simp [invStep, hag v hvs', invStep_fst.2 hfx]
  by_cases h2ac : I₂.f a = c
  · let J₂ : NCInv s' := ncInvErase I₂ h2ac; have h2ca : I₂.f c = a := by rw [← h2ac, I₂.invol]
    have hmem := hmem_of_ne (by rw [h2ac]; exact ne_of_gt hac) (by rw [h2ca]; exact ne_of_lt hac)
    exact hfinish J₂ (fun z ↦ if z = c then a else z) (hρ1_col J₂)
      (fun w ↦ by
        by_cases hwa : w = a; · subst hwa; simpa [h2ac] using Relation.EqvGen.refl _
        by_cases hwc : w = c; · subst hwc; simpa [h2ca] using Relation.EqvGen.refl _
        have hw' : I₂.f w ≠ c := fun h ↦ hwa (by rw [← I₂.invol w, h, h2ca])
        simp only [hwc, hw', ↓reduceIte]
        exact Relation.EqvGen.rel _ _ (Or.inr (by simp [J₂, ncInvErase, hwa, hwc])))
      (fun z hz ↦ by simp [(mem_erase_pair hz).1])
      (hfix_agree J₂ fun z hz ↦ by
        have ⟨h1, h2, _⟩ := mem_erase_pair hz; simp [J₂, ncInvErase, h1, h2])
      (hmem x₁ hx₁s hf₁) (hmem x₂ hx₂s hf₂) (hmem x₃ hx₃s hf₃) (hmem x₄ hx₄s hf₄)
  by_cases h2a : I₂.f a = a
  · by_cases h2c : I₂.f c = c
    · have hmac : endMatch I₁.f I₂.f (a, true) = (c, true) :=
        ((invRel_iff_eq_or_endMatch (x := (a, true)) (y := (c, true)) I₁.invol I₂.invol
          (by simp [invStep, h2a]) (by simp [invStep, h2c])).mp
          (Relation.EqvGen.rel _ _ (Or.inl h1ac.symm))).elim
          (fun hEq ↦ (ne_of_gt hac (congrArg Prod.fst hEq)).elim) Eq.symm
      have hmca : endMatch I₁.f I₂.f (c, true) = (a, true) := by
        rw [← hmac, endMatch_endMatch I₁.invol I₂.invol (by simp [invStep, h2a])]
      have hnot_ac : ∀ u v z, u.1 ∈ s → v.1 ∈ s → z.1 ∈ s →
          invStep I₁.f I₂.f u = u → endMatch I₁.f I₂.f u = v →
          ColoredHalfDiagram.boundaryIdx u < ColoredHalfDiagram.boundaryIdx z →
          ColoredHalfDiagram.boundaryIdx z < ColoredHalfDiagram.boundaryIdx v →
          u.1 ∈ s' ∧ v.1 ∈ s' := fun u v z hus hvs hzs hfu huv huz hzv ↦ by
        have hne_u : u ≠ (a, true) ∧ u ≠ (c, true) := ⟨fun h ↦ by
            subst h; rw [hmac] at huv; subst huv
            simp only [ColoredHalfDiagram.boundaryIdx_true] at huz hzv; omega,
          fun h ↦ by
            subst h; rw [hmca] at huv; subst huv; rcases z with ⟨zv, zb⟩; cases zb
            · simp only [ColoredHalfDiagram.boundaryIdx_true,
                ColoredHalfDiagram.boundaryIdx_false] at huz; omega
            · simp only [ColoredHalfDiagram.boundaryIdx_true] at huz hzv
              exact hgap zv hzs ⟨by omega, by omega⟩⟩
        have hvu : endMatch I₁.f I₂.f v = u := by
          rw [← huv, endMatch_endMatch I₁.invol I₂.invol hfu]
        have hmem : ∀ w, w.1 ∈ s → invStep I₁.f I₂.f w = w →
            w ≠ (a, true) → w ≠ (c, true) → w.1 ∈ s' := fun ⟨w1, b⟩ hws hfw hwa hwc ↦ by
          refine mem_erase.mpr ⟨fun h ↦ ?_, mem_erase.mpr ⟨fun h ↦ ?_, hws⟩⟩ <;>
            (dsimp at h; subst w1; cases b)
          · exact ne_of_gt hac ((invStep_fst.1 hfw).symm.trans h1ca)
          · exact hwc rfl
          · exact ne_of_lt hac ((invStep_fst.1 hfw).symm.trans h1ac)
          · exact hwa rfl
        exact ⟨hmem u hus hfu hne_u.1 hne_u.2,
          hmem v hvs (huv ▸ invStep_endMatch I₁.invol I₂.invol hfu)
            (fun h ↦ hne_u.2 (by rw [← hvu, h, hmac]))
            (fun h ↦ hne_u.1 (by rw [← hvu, h, hmca]))⟩
      have ⟨hx1', hx3'⟩ := hnot_ac x₁ x₃ x₂ hx₁s hx₃s hx₂s hf₁ hm13 h12 h23
      have ⟨hx2', hx4'⟩ := hnot_ac x₂ x₄ x₃ hx₂s hx₄s hx₃s hf₂ hm24 h23 h34
      let J₂ : NCInv s' := ⟨I₂.f, I₂.invol, fun z hz ↦ by
          have ⟨hzc, hza, hzs⟩ := mem_erase_pair hz
          exact mem_erase.mpr ⟨fun h ↦ hzc (by rw [← I₂.invol z, h, h2c]),
            mem_erase.mpr ⟨fun h ↦ hza (by rw [← I₂.invol z, h, h2a]), I₂.maps z hzs⟩⟩,
        fun p hp q hq r hr ↦ I₂.nc p (mem_erase_pair hp).2.2 q (mem_erase_pair hq).2.2
          r (mem_erase_pair hr).2.2⟩
      exact hfinish J₂ (fun z ↦ if z = c then a else z) (hρ1_col J₂)
        (fun w ↦ by
          by_cases hwc : w = c; · subst hwc; simpa [h2c] using Relation.EqvGen.refl _
          have hw' : I₂.f w ≠ c := fun h ↦ hwc (by rw [← I₂.invol w, h, h2c])
          simp only [hwc, hw', ↓reduceIte]; exact Relation.EqvGen.rel _ _ (Or.inr rfl))
        (fun z hz ↦ by simp [(mem_erase_pair hz).1]) (hfix_agree J₂ fun _ _ ↦ rfl)
        hx1' hx2' hx3' hx4'
    exact ncInv_case3_step I₁ I₂ has hcs (ne_of_lt hac) h1ac hgap_iff h2a h2c (ih s' hs'_lt)
      x₁ x₂ x₃ x₄ hx₁s hx₂s hx₃s hx₄s hf₁ hf₂ hf₃ hf₄ h12 h23 h34 hm13 hm24
  by_cases h2c : I₂.f c = c
  · exact ncInv_case3_step I₁ I₂ hcs has (ne_of_gt hac) h1ca
      (fun b hbs hbc hba ↦ (hgap_iff b hbs hba hbc).symm) h2c h2a
      (ih _ (by rw [show (s.erase c).erase a = s' from erase_right_comm]; exact hs'_lt))
      x₁ x₂ x₃ x₄ hx₁s hx₂s hx₃s hx₄s hf₁ hf₂ hf₃ hf₄ h12 h23 h34 hm13 hm24
  let J₂ : NCInv s' := ncInvSplice I₂ has hcs hac hgap h2a h2c h2ac
  have hva : I₂.f c ≠ a := fun h ↦ h2ac (by rw [← h, I₂.invol])
  have huv : I₂.f a ≠ I₂.f c := fun h ↦ ne_of_lt hac (I₂.invol.injective h)
  have hmem := hmem_of_ne h2a h2c
  let ρ : Fin n → Fin n := fun z ↦ if z = a then I₂.f a else if z = c then I₂.f c else z
  exact hfinish J₂ ρ
    (fun w ↦ by
      by_cases hwa : w = a
      · subst hwa; simp only [ρ, ↓reduceIte, h1ac, ne_of_gt hac]
        exact Relation.EqvGen.rel _ _ (Or.inr (by simp [J₂, ncInvSplice, h2a, h2ac]))
      by_cases hwc : w = c
      · subst hwc; simp only [ρ, hwa, ↓reduceIte, h1ca]
        exact Relation.EqvGen.rel _ _ (Or.inr (by simp [J₂, ncInvSplice, hva, h2c, huv.symm]))
      have hw' : I₁.f w ≠ a ∧ I₁.f w ≠ c :=
        ⟨fun h ↦ hwc (by rw [← I₁.invol w, h, h1ac]), fun h ↦ hwa (by rw [← I₁.invol w, h, h1ca])⟩
      simp only [ρ, hwa, hwc, hw'.1, hw'.2, ↓reduceIte]
      exact Relation.EqvGen.rel _ _ (Or.inl (by simp [J₁, ncInvErase, hwa, hwc])))
    (fun w ↦ by
      by_cases hwa : w = a; · subst hwa; simpa [ρ, h2a, h2ac] using Relation.EqvGen.refl _
      by_cases hwc : w = c; · subst hwc; simpa [ρ, hva, h2c, hwa] using Relation.EqvGen.refl _
      by_cases hwu : w = I₂.f a; · subst hwu; simpa [ρ, h2a, h2ac, I₂.invol a] using .refl _
      by_cases hwv : w = I₂.f c
      · subst hwv; simpa [ρ, hva, h2c, ne_of_gt hac, I₂.invol c] using Relation.EqvGen.refl _
      have hw' : I₂.f w ≠ a ∧ I₂.f w ≠ c :=
        ⟨fun h ↦ hwu (by rw [← I₂.invol w, h]), fun h ↦ hwv (by rw [← I₂.invol w, h])⟩
      simp only [ρ, hwa, hwc, hw'.1, hw'.2, ↓reduceIte]
      exact Relation.EqvGen.rel _ _ (Or.inr (by simp [J₂, ncInvSplice, hwa, hwc, hwu, hwv])))
    (fun z hz ↦ by have ⟨hzc, hza, _⟩ := mem_erase_pair hz; simp [ρ, hza, hzc])
    (fun ⟨z, b⟩ hzs' hfx ↦ by
      have ⟨hzc, hza, _⟩ := mem_erase_pair hzs'; cases b
      · simp [invStep, J₁, ncInvErase, hza, hzc, invStep_fst.1 hfx]
      · have h2z := invStep_fst.2 hfx
        have hzu : z ≠ I₂.f a := fun h ↦ h2a ((h.symm.trans h2z.symm).trans (h ▸ I₂.invol a))
        have hzv : z ≠ I₂.f c := fun h ↦ h2c ((h.symm.trans h2z.symm).trans (h ▸ I₂.invol c))
        simp [invStep, J₂, ncInvSplice, hza, hzc, hzu, hzv, h2z])
    (hmem x₁ hx₁s hf₁) (hmem x₂ hx₂s hf₂) (hmem x₃ hx₃s hf₃) (hmem x₄ hx₄s hf₄)
private lemma ncInv_endMatch_noncrossing {n : ℕ} :
    ∀ (k : ℕ) (s : Finset (Fin n)), #s = k → NCProp s := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hs I₁ I₂
    have hih : ∀ s' : Finset (Fin n), #s' < #s → NCProp s' := fun s' hs' ↦ ih #s' (hs ▸ hs') s' rfl
    by_cases h1arch : ∃ x ∈ s, I₁.f x ≠ x
    · exact ncInv_step_of_arch I₁ I₂ h1arch hih
    · by_cases h2arch : ∃ x ∈ s, I₂.f x ≠ x
      · intro x₁ x₂ x₃ x₄ hx₁s hx₂s hx₃s hx₄s hf₁ hf₂ hf₃ hf₄ h12 h23 h34 hm13 hm24
        exact ncInv_step_of_arch I₂ I₁ h2arch hih
          (sideSwap x₄) (sideSwap x₃) (sideSwap x₂) (sideSwap x₁) hx₄s hx₃s hx₂s hx₁s
          (by rw [invStep_swap, hf₄]) (by rw [invStep_swap, hf₃])
          (by rw [invStep_swap, hf₂]) (by rw [invStep_swap, hf₁])
          ((boundaryIdx_sideSwap_lt_iff x₃ x₄).mpr h34)
          ((boundaryIdx_sideSwap_lt_iff x₂ x₃).mpr h23)
          ((boundaryIdx_sideSwap_lt_iff x₁ x₂).mpr h12)
          (by rw [endMatch_swap I₁.invol I₂.invol hf₄, ← hm24,
                endMatch_endMatch I₁.invol I₂.invol hf₂])
          (by rw [endMatch_swap I₁.invol I₂.invol hf₃, ← hm13,
                endMatch_endMatch I₁.invol I₂.invol hf₁])
      · push Not at h1arch h2arch
        intro x₁ x₂ x₃ x₄ hx₁s hx₂s _ _ _ _ _ _ h12 h23 h34 hm13 hm24
        have hrel_eq : ∀ u v, InvRel I₁.f I₂.f u v → (u ∈ s → u = v) ∧ (v ∈ s → u = v) :=
          fun u v hr ↦ by
            induction hr with
            | rel x _ hxy =>
              exact hxy.elim
                (fun h ↦ h ▸ ⟨fun hx ↦ (h1arch x hx).symm,
                  fun hx ↦ (h1arch x (I₁.invol x ▸ I₁.maps (I₁.f x) hx)).symm⟩)
                (fun h ↦ h ▸ ⟨fun hx ↦ (h2arch x hx).symm,
                  fun hx ↦ (h2arch x (I₂.invol x ▸ I₂.maps (I₂.f x) hx)).symm⟩)
            | refl _ => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
            | symm _ _ _ ihs => exact ⟨fun h ↦ (ihs.2 h).symm, fun h ↦ (ihs.1 h).symm⟩
            | trans _ _ _ _ _ ih₁ ih₂ =>
              exact ⟨fun h ↦ have h1 := ih₁.1 h; h1.trans (ih₂.1 (h1 ▸ h)),
                fun h ↦ have h2 := ih₂.2 h; (ih₁.2 (h2 ▸ h)).trans h2⟩
        have hx13 := (hrel_eq x₁.1 x₃.1 (hm13 ▸ invRel_endMatch I₁.f I₂.f x₁)).1 hx₁s
        have hx24 := (hrel_eq x₂.1 x₄.1 (hm24 ▸ invRel_endMatch I₁.f I₂.f x₂)).1 hx₂s
        rcases x₁ with ⟨i₁, b₁⟩; rcases x₂ with ⟨i₂, b₂⟩
        rcases x₃ with ⟨i₃, b₃⟩; rcases x₄ with ⟨i₄, b₄⟩
        dsimp at hx13 hx24; subst hx13 hx24
        cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
          simp only [ColoredHalfDiagram.boundaryIdx_false,
            ColoredHalfDiagram.boundaryIdx_true] at h12 h23 h34 <;> omega

namespace ColoredHalfDiagram
section EndMatchAPI
variable {α : Type*} [DecidableEq α] {n : ℕ} {col : Fin n → α} {w₁ w₂ : List α}

/-- Endpoint-matching involution on open vertices of two colored half-diagrams `H₁, H₂`. -/
noncomputable def endMatch (H₁ : ColoredHalfDiagram col w₁) (H₂ : ColoredHalfDiagram col w₂)
    (e : Fin n × Bool) : Fin n × Bool := Finpartition.endMatch H₁.partner H₂.partner e
/-- Predicate saying `e : Fin n × Bool` is an open endpoint of `(H₁, H₂)`. -/
def IsOpenEndpoint (H₁ : ColoredHalfDiagram col w₁) (H₂ : ColoredHalfDiagram col w₂)
    (e : Fin n × Bool) : Prop := if e.2 then H₂.partner e.1 = e.1 else H₁.partner e.1 = e.1
@[simp] theorem isOpenEndpoint_false (H₁ : ColoredHalfDiagram col w₁)
    (H₂ : ColoredHalfDiagram col w₂) (i : Fin n) :
    H₁.IsOpenEndpoint H₂ (i, false) ↔ H₁.partner i = i := by unfold IsOpenEndpoint; rfl
@[simp] theorem isOpenEndpoint_true (H₁ : ColoredHalfDiagram col w₁)
    (H₂ : ColoredHalfDiagram col w₂) (i : Fin n) :
    H₁.IsOpenEndpoint H₂ (i, true) ↔ H₂.partner i = i := by unfold IsOpenEndpoint; rfl
private lemma isOpenEndpoint_iff_invStep (H₁ : ColoredHalfDiagram col w₁)
    (H₂ : ColoredHalfDiagram col w₂) (e : Fin n × Bool) :
    H₁.IsOpenEndpoint H₂ e ↔ invStep H₁.partner H₂.partner e = e := by
  rcases e with ⟨i, b⟩; cases b <;> simp [IsOpenEndpoint, invStep]
theorem endMatch_ne_self (H₁ : ColoredHalfDiagram col w₁) (H₂ : ColoredHalfDiagram col w₂)
    {e : Fin n × Bool} (he : H₁.IsOpenEndpoint H₂ e) : H₁.endMatch H₂ e ≠ e :=
  Finpartition.endMatch_ne_self H₁.involutive H₂.involutive
    ((isOpenEndpoint_iff_invStep H₁ H₂ e).mp he)
theorem endMatch_isOpenEndpoint (H₁ : ColoredHalfDiagram col w₁) (H₂ : ColoredHalfDiagram col w₂)
    {e : Fin n × Bool} (he : H₁.IsOpenEndpoint H₂ e) : H₁.IsOpenEndpoint H₂ (H₁.endMatch H₂ e) :=
  (isOpenEndpoint_iff_invStep H₁ H₂ _).mpr
    (invStep_endMatch H₁.involutive H₂.involutive ((isOpenEndpoint_iff_invStep H₁ H₂ e).mp he))
theorem endMatch_endMatch (H₁ : ColoredHalfDiagram col w₁) (H₂ : ColoredHalfDiagram col w₂)
    {e : Fin n × Bool} (he : H₁.IsOpenEndpoint H₂ e) : H₁.endMatch H₂ (H₁.endMatch H₂ e) = e :=
  Finpartition.endMatch_endMatch H₁.involutive H₂.involutive
    ((isOpenEndpoint_iff_invStep H₁ H₂ e).mp he)
theorem sameBlock_sup_iff_eq_or_endMatch (H₁ : ColoredHalfDiagram col w₁)
    (H₂ : ColoredHalfDiagram col w₂) {e₁ e₂ : Fin n × Bool} (h₁ : H₁.IsOpenEndpoint H₂ e₁)
    (h₂ : H₁.IsOpenEndpoint H₂ e₂) :
    (H₁.toFinpartition ⊔ H₂.toFinpartition).SameBlock e₁.1 e₂.1 ↔
      e₂ = e₁ ∨ e₂ = H₁.endMatch H₂ e₁ := by
  rw [sameBlock_sup_iff_invRel]
  exact invRel_iff_eq_or_endMatch H₁.involutive H₂.involutive
    ((isOpenEndpoint_iff_invStep H₁ H₂ e₁).mp h₁) ((isOpenEndpoint_iff_invStep H₁ H₂ e₂).mp h₂)
theorem col_eq_of_sameBlock_sup (H₁ : ColoredHalfDiagram col w₁) (H₂ : ColoredHalfDiagram col w₂)
    {i j : Fin n} (h : (H₁.toFinpartition ⊔ H₂.toFinpartition).SameBlock i j) : col i = col j := by
  rw [sameBlock_sup_iff_invRel] at h; induction h with
  | rel u _ huv =>
    exact huv.elim (fun h ↦ h ▸ (H₁.color_partner u).symm) (fun h ↦ h ▸ (H₂.color_partner u).symm)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
theorem col_endMatch (H₁ : ColoredHalfDiagram col w₁) (H₂ : ColoredHalfDiagram col w₂)
    (e : Fin n × Bool) : col (H₁.endMatch H₂ e).1 = col e.1 :=
  (col_eq_of_sameBlock_sup H₁ H₂
    ((sameBlock_sup_iff_invRel H₁ H₂ _ _).mpr (invRel_endMatch H₁.partner H₂.partner e))).symm
/-- Planarity of `endMatch`: four open endpoints in strictly increasing `boundaryIdx` order
cannot be matched in a crossing pattern `(e₁ ↔ e₃, e₂ ↔ e₄)`. -/
theorem endMatch_noncrossing (H₁ : ColoredHalfDiagram col w₁) (H₂ : ColoredHalfDiagram col w₂)
    {e₁ e₂ e₃ e₄ : Fin n × Bool} (h₁ : H₁.IsOpenEndpoint H₂ e₁) (h₂ : H₁.IsOpenEndpoint H₂ e₂)
    (h₃ : H₁.IsOpenEndpoint H₂ e₃) (h₄ : H₁.IsOpenEndpoint H₂ e₄)
    (h12 : boundaryIdx e₁ < boundaryIdx e₂) (h23 : boundaryIdx e₂ < boundaryIdx e₃)
    (h34 : boundaryIdx e₃ < boundaryIdx e₄) (hm13 : H₁.endMatch H₂ e₁ = e₃)
    (hm24 : H₁.endMatch H₂ e₂ = e₄) : False :=
  ncInv_endMatch_noncrossing #(univ : Finset (Fin n)) univ rfl H₁.toNCInv H₂.toNCInv
    e₁ e₂ e₃ e₄ (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _)
    ((isOpenEndpoint_iff_invStep H₁ H₂ e₁).mp h₁) ((isOpenEndpoint_iff_invStep H₁ H₂ e₂).mp h₂)
    ((isOpenEndpoint_iff_invStep H₁ H₂ e₃).mp h₃) ((isOpenEndpoint_iff_invStep H₁ H₂ e₄).mp h₄)
    h12 h23 h34 hm13 hm24
theorem sameBlock_of_endMatch (H₁ : ColoredHalfDiagram col w₁) (H₂ : ColoredHalfDiagram col w₂)
    {e₁ e₂ : Fin n × Bool} (h₁ : H₁.IsOpenEndpoint H₂ e₁) (heq : H₁.endMatch H₂ e₁ = e₂) :
    (H₁.toFinpartition ⊔ H₂.toFinpartition).SameBlock e₁.1 e₂.1 :=
  (H₁.sameBlock_sup_iff_eq_or_endMatch H₂ h₁
    (heq ▸ H₁.endMatch_isOpenEndpoint H₂ h₁)).mpr (Or.inr heq.symm)
theorem endMatch_of_sameBlock_ne (H₁ : ColoredHalfDiagram col w₁) (H₂ : ColoredHalfDiagram col w₂)
    {e₁ e₂ : Fin n × Bool} (h₁ : H₁.IsOpenEndpoint H₂ e₁) (h₂ : H₁.IsOpenEndpoint H₂ e₂)
    (hsb : (H₁.toFinpartition ⊔ H₂.toFinpartition).SameBlock e₁.1 e₂.1) (hne : e₁ ≠ e₂) :
    H₁.endMatch H₂ e₁ = e₂ :=
  ((H₁.sameBlock_sup_iff_eq_or_endMatch H₂ h₁ h₂).mp hsb).resolve_left (Ne.symm hne) |>.symm
end EndMatchAPI
end ColoredHalfDiagram
end TwoInvolutions

/-! ### Section 4: Adjacent Open-Strand Capping and Unique Self-Matched Pairs -/

/-- A subset `S` whose elements lie in pairwise distinct blocks of `P` has `#S ≤ #P.parts`. -/
theorem card_parts_ge_of_inj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finpartition (univ : Finset ι)) (S : Finset ι)
    (hS : ∀ a ∈ S, ∀ b ∈ S, P.SameBlock a b → a = b) : #S ≤ #P.parts := by
  have hinj : Set.InjOn P.part (S : Set ι) := fun a ha b hb hab ↦
    hS a ha b hb ((P.sameBlock_iff_part_eq (mem_univ b)).mpr hab)
  calc #S = #(S.image P.part) := (card_image_of_injOn hinj).symm
    _ ≤ #P.parts := card_le_card fun B hB ↦ by
        obtain ⟨a, _, rfl⟩ := mem_image.mp hB; exact P.part_mem.mpr (mem_univ a)

/-- Adding a vertex `z` disjoint from all blocks meeting `S` gives `#S + 1 ≤ #P.parts`. -/
theorem card_parts_ge_of_distinct_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finpartition (univ : Finset ι)) (S : Finset ι) (z : ι)
    (hS : ∀ a ∈ S, ∀ b ∈ S, P.SameBlock a b → a = b) (hz : ∀ a ∈ S, ¬P.SameBlock a z) :
    #S + 1 ≤ #P.parts := by
  rw [← card_insert_of_notMem (fun h ↦ hz z h (P.sameBlock_refl (mem_univ z)))]
  refine card_parts_ge_of_inj P (insert z S) fun a ha b hb hsb ↦ ?_
  rcases mem_insert.mp ha with h1 | ha' <;> rcases mem_insert.mp hb with h2 | hb'
  · exact h1.trans h2.symm
  · exact (hz b hb' (h1 ▸ hsb).symm).elim
  · exact (hz a ha' (h2 ▸ hsb)).elim
  · exact hS a ha' b hb' hsb

namespace ColoredHalfDiagram
section Capping
variable {α : Type*} [DecidableEq α] {n : ℕ} {col : Fin n → α} {w w₁ w₂ : List α}

/-- Cap two consecutive open strands `idx` and `idx + 1` of equal color in `B`, removing both
letters from the open-strand color word. -/
def capAdjacent (B : ColoredHalfDiagram col w) (idx : ℕ) (hidx : idx + 1 < w.length)
    (hcol : w[idx]'(by omega) = w[idx + 1]'hidx) :
    ColoredHalfDiagram col (w.take idx ++ w.drop (idx + 2)) :=
  let u : Fin n := B.openList[idx]'(by rw [B.openList_length]; omega)
  let v : Fin n := B.openList[idx + 1]'(by rw [B.openList_length]; exact hidx)
  have huv : u < v := (B.openList_getElem_lt_iff _ _).mpr (Nat.lt_succ_self idx)
  have hu_fix : B.partner u = u := B.partner_openList_getElem _
  have hv_fix : B.partner v = v := B.partner_openList_getElem _
  have hcol_uv : col u = col v := by rw [B.col_openList_getElem, B.col_openList_getElem]; exact hcol
  { partner := fun x ↦ if x = u then v else if x = v then u else B.partner x
    involutive := fun x ↦ by
      by_cases hxu : x = u; · subst hxu; simp [ne_of_gt huv]
      by_cases hxv : x = v; · subst hxv; simp [ne_of_gt huv]
      have hpu : B.partner x ≠ u := fun h ↦ hxu (by rw [← B.partner_partner x, h, hu_fix])
      have hpv : B.partner x ≠ v := fun h ↦ hxv (by rw [← B.partner_partner x, h, hv_fix])
      simp [hxu, hxv, hpu, hpv]
    noncrossing := fun a b c hab hbc hac ↦ by
      by_cases hau : a = u
      · subst hau; simp only [↓reduceIte] at hac; subst hac
        have hb_not : B.partner b ≠ b := fun hfix ↦ by
          obtain ⟨q, _, hbq⟩ := List.getElem_of_mem (B.mem_openList_iff.mpr hfix)
          have h1 := (B.openList_getElem_lt_iff _ _).mp (hbq ▸ hab)
          have h2 := (B.openList_getElem_lt_iff _ _).mp (hbq ▸ hbc); omega
        have h1 : u < B.partner b := by_contra fun hle ↦ (eq_or_lt_of_le (not_lt.mp hle)).elim
          (fun hEq ↦ hb_not (hEq.trans (by rw [← hu_fix, ← hEq, B.partner_partner])))
          (fun hlt ↦ (B.noncrossing (B.partner b) u b hlt hab (B.partner_partner b)).2.2 hu_fix)
        have h2 : B.partner b < v := by_contra fun hge ↦ (eq_or_lt_of_le (not_lt.mp hge)).elim
          (fun hEq ↦ hb_not (hEq.symm.trans (by rw [← hv_fix, hEq, B.partner_partner])))
          (fun hlt ↦ (B.noncrossing b v (B.partner b) hbc hlt rfl).2.2 hv_fix)
        simp only [ne_of_gt hab, ne_of_lt hbc, ↓reduceIte]; exact ⟨h1, h2, hb_not⟩
      · have hav : a ≠ v := fun hEq ↦ by
          subst hEq; simp only [hau, ↓reduceIte] at hac; exact lt_asymm huv (hac ▸ hab.trans hbc)
        simp only [hau, hav, ↓reduceIte] at hac
        obtain ⟨h1, h2, h3⟩ := B.noncrossing a b c hab hbc hac
        simp only [show b ≠ u from fun h ↦ h3 (h ▸ hu_fix),
          show b ≠ v from fun h ↦ h3 (h ▸ hv_fix), ↓reduceIte]; exact ⟨h1, h2, h3⟩
    color_partner := fun x ↦ by
      by_cases hxu : x = u; · subst hxu; simp [hcol_uv]
      by_cases hxv : x = v; · subst hxv; simp [hxu, hcol_uv]
      simp [hxu, hxv, B.color_partner x]
    openWord := by
      have h1 : (List.finRange n).filter
          (fun x ↦ (if x = u then v else if x = v then u else B.partner x) = x) =
          B.openList.filter (fun x ↦ x ≠ u ∧ x ≠ v) := by
        rw [B.openList_def, List.filter_filter]; apply List.filter_congr; intro x _
        by_cases hxu : x = u; · subst hxu; simp [ne_of_gt huv]
        by_cases hxv : x = v; · subst hxv; simp [hxu, Ne.symm hxu]
        simp [hxu, hxv]
      have hlen : idx + 1 < B.openList.length := by rw [B.openList_length]; exact hidx
      have hdecomp : B.openList = B.openList.take idx ++ [u, v] ++ B.openList.drop (idx + 2) := by
        rw [← List.take_append_drop idx B.openList, List.drop_eq_getElem_cons (by omega),
          List.drop_eq_getElem_cons hlen]; simp [u, v]
      have htake : (B.openList.take idx).filter (fun x ↦ x ≠ u ∧ x ≠ v) = B.openList.take idx := by
        rw [List.filter_eq_self]; intro x hx; simp only [decide_eq_true_eq]
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx; rw [List.length_take] at hq
        rw [List.getElem_take]; have hqi : q < idx := lt_of_lt_of_le hq (Nat.min_le_left _ _)
        exact ⟨ne_of_lt ((B.openList_getElem_lt_iff _ _).mpr hqi),
          ne_of_lt ((B.openList_getElem_lt_iff _ _).mpr (by omega))⟩
      have hdrop : (B.openList.drop (idx + 2)).filter (fun x ↦ x ≠ u ∧ x ≠ v) =
          B.openList.drop (idx + 2) := by
        rw [List.filter_eq_self]; intro x hx; simp only [decide_eq_true_eq]
        obtain ⟨q, _, rfl⟩ := List.getElem_of_mem hx; rw [List.getElem_drop]
        exact ⟨ne_of_gt ((B.openList_getElem_lt_iff _ _).mpr (by omega)),
          ne_of_gt ((B.openList_getElem_lt_iff _ _).mpr (by omega))⟩
      have hfilt : (List.finRange n).filter
          (fun x ↦ (if x = u then v else if x = v then u else B.partner x) = x) =
          B.openList.take idx ++ B.openList.drop (idx + 2) := by
        rw [h1]; conv_lhs => rw [hdecomp]
        rw [List.filter_append, List.filter_append, htake, hdrop]; simp
      rw [hfilt, List.map_append, List.map_take, List.map_drop, B.openList_map_col] }

theorem capAdjacent_partner (B : ColoredHalfDiagram col w) (idx : ℕ) (hidx : idx + 1 < w.length)
    (hcol : w[idx]'(by omega) = w[idx + 1]'hidx) (x : Fin n) :
    (B.capAdjacent idx hidx hcol).partner x =
      if x = B.openList[idx]'(by rw [B.openList_length]; omega) then
        B.openList[idx + 1]'(by rw [B.openList_length]; exact hidx)
      else if x = B.openList[idx + 1]'(by rw [B.openList_length]; exact hidx) then
        B.openList[idx]'(by rw [B.openList_length]; omega)
      else B.partner x := by unfold capAdjacent; rfl

/-- Partition join formula for adjacent open-strand capping. -/
theorem toFinpartition_capAdjacent (B : ColoredHalfDiagram col w) (idx : ℕ)
    (hidx : idx + 1 < w.length) (hcol : w[idx]'(by omega) = w[idx + 1]'hidx) :
    (B.capAdjacent idx hidx hcol).toFinpartition = B.toFinpartition ⊔
      pairPartition (univ : Finset (Fin n)) (B.openList[idx]'(by rw [B.openList_length]; omega))
        (B.openList[idx + 1]'(by rw [B.openList_length]; exact hidx)) (subset_univ _) := by
  set u := B.openList[idx]'(by rw [B.openList_length]; omega)
  set v := B.openList[idx + 1]'(by rw [B.openList_length]; exact hidx)
  have hu : B.partner u = u := B.partner_openList_getElem _
  have hv : B.partner v = v := B.partner_openList_getElem _
  have huniq : ∀ x y : Fin n, B.partner x = x → (x = y ∨ x = B.partner y) → y = x := fun x y hx h ↦
    h.elim Eq.symm fun h2 ↦ by rw [← B.partner_partner y, ← h2, hx]
  apply Finpartition.toSetoid_injective; ext ⟨a, _⟩ ⟨b, _⟩
  simp only [toSetoid_r_iff, sameBlock_toFinpartition_iff, sameBlock_sup_pairPartition_iff,
    capAdjacent_partner]
  change (b = a ∨ b = if a = u then v else if a = v then u else B.partner a) ↔ _
  by_cases hau : a = u
  · subst hau; simp only [↓reduceIte, hu]
    exact ⟨fun h ↦ h.elim (Or.inl ∘ Or.inl)
        (fun h ↦ h ▸ Or.inr (Or.inl ⟨Or.inl trivial, Or.inl rfl⟩)),
      fun h ↦ h.elim (fun h ↦ h.elim Or.inl Or.inl) fun h ↦
        h.elim (fun ⟨_, h⟩ ↦ Or.inr (huniq v b hv h)) (fun ⟨_, h⟩ ↦ Or.inl (huniq u b hu h))⟩
  by_cases hav : a = v
  · subst hav; simp only [hau, ↓reduceIte, hv]
    exact ⟨fun h ↦ h.elim (Or.inl ∘ Or.inl)
        (fun h ↦ h ▸ Or.inr (Or.inr ⟨Or.inl trivial, Or.inl rfl⟩)),
      fun h ↦ h.elim (fun h ↦ h.elim Or.inl Or.inl) fun h ↦
        h.elim (fun ⟨_, h⟩ ↦ Or.inl (huniq v b hv h)) (fun ⟨_, h⟩ ↦ Or.inr (huniq u b hu h))⟩
  simp only [hau, hav, ↓reduceIte]
  exact ⟨Or.inl, fun h ↦ h.elim id fun h ↦ h.elim
    (fun ⟨h1, _⟩ ↦ (hau (huniq u a hu h1)).elim) (fun ⟨h1, _⟩ ↦ (hav (huniq v a hv h1)).elim)⟩

/-- Planar uniqueness of the adjacent self-matched pair in `H₂` when all `#S = w₂.length - 2`
open vertices of `H₁` in `S` match into `H₂` and all remaining open vertices of `H₁` self-match. -/
theorem exists_unique_adj_self_pair (H₁ : ColoredHalfDiagram col w₁)
    (H₂ : ColoredHalfDiagram col w₂) (S : Finset (Fin n)) (hS_open : ∀ i ∈ S, H₁.partner i = i)
    (hS_card : #S + 2 = w₂.length) (hS_two : ∀ i ∈ S, (H₁.endMatch H₂ (i, false)).2 = true)
    (hother : ∀ i, H₁.partner i = i → i ∉ S → (H₁.endMatch H₂ (i, false)).2 = false) :
    ∃ (p : ℕ) (hp : p + 1 < H₂.openList.length),
      H₁.endMatch H₂ (H₂.openList[p]'(by omega), true) = (H₂.openList[p + 1]'hp, true) ∧
      (∀ (q : ℕ) (hq : q < H₂.openList.length), q ≠ p → q ≠ p + 1 →
        (H₁.endMatch H₂ (H₂.openList[q]'hq, true)).2 = false ∧
          (H₁.endMatch H₂ (H₂.openList[q]'hq, true)).1 ∈ S) ∧
      col (H₂.openList[p]'(by omega)) = col (H₂.openList[p + 1]'hp) := by
  classical
  set m := H₂.openList.length; have hm_eq : m = w₂.length := H₂.openList_length
  let ot : ∀ q : Fin m, H₁.IsOpenEndpoint H₂ (H₂.openList[q.1]'q.2, true) :=
    fun q ↦ (H₁.isOpenEndpoint_true H₂ _).mpr (H₂.partner_openList_getElem q.2)
  let M : Finset (Fin m) := univ.filter fun q ↦
    (H₁.endMatch H₂ (H₂.openList[q.1]'q.2, true)).2 = false
  have hM_in_S : ∀ q ∈ M, (H₁.endMatch H₂ (H₂.openList[q.1]'q.2, true)).1 ∈ S := fun q hq ↦ by
    simp only [M, mem_filter, mem_univ, true_and] at hq
    have hop := H₁.endMatch_isOpenEndpoint H₂ (ot q)
    rcases heq : H₁.endMatch H₂ (H₂.openList[q.1]'q.2, true) with ⟨a, b⟩
    rw [heq] at hq hop; dsimp at hq; subst hq; by_contra haS
    have hinv := H₁.endMatch_endMatch H₂ (ot q); rw [heq] at hinv
    have h2 := hother a ((H₁.isOpenEndpoint_false H₂ a).mp hop) haS; rw [hinv] at h2; simp at h2
  have hM_card : #M = #S := by
    refine Finset.card_bij (fun q _ ↦ (H₁.endMatch H₂ (H₂.openList[q.1]'q.2, true)).1) hM_in_S
      (fun q₁ hq₁ q₂ hq₂ hEq ↦ ?_) (fun a ha ↦ ?_)
    · simp only [M, mem_filter, mem_univ, true_and] at hq₁ hq₂
      have hinv := congrArg (H₁.endMatch H₂) (Prod.ext hEq (hq₁.trans hq₂.symm))
      rw [H₁.endMatch_endMatch H₂ (ot q₁), H₁.endMatch_endMatch H₂ (ot q₂)] at hinv
      exact Fin.ext ((List.Nodup.getElem_inj_iff H₂.openList_nodup).mp (congrArg Prod.fst hinv))
    · have h2 := hS_two a ha
      have hop := H₁.endMatch_isOpenEndpoint H₂ ((H₁.isOpenEndpoint_false H₂ a).mpr (hS_open a ha))
      rcases heq : H₁.endMatch H₂ (a, false) with ⟨b, fl⟩
      rw [heq] at h2 hop; dsimp at h2; subst h2
      obtain ⟨idx, hidx, hbi⟩ :=
        List.getElem_of_mem (H₂.mem_openList_iff.mpr ((H₁.isOpenEndpoint_true H₂ b).mp hop))
      have hinv := H₁.endMatch_endMatch H₂ ((H₁.isOpenEndpoint_false H₂ a).mpr (hS_open a ha))
      rw [heq, ← hbi] at hinv; exact ⟨⟨idx, hidx⟩, by simp [M, hinv], by simp [hinv]⟩
  have hcomp_card : #(univ \ M) = 2 := by
    rw [Finset.card_sdiff_of_subset (subset_univ M), card_univ, Fintype.card_fin, hM_card]; omega
  obtain ⟨q₁, q₂, hq12, hpair⟩ := Finset.card_eq_two.mp hcomp_card
  obtain ⟨p₁, p₂, hp12, hcompl⟩ : ∃ p₁ p₂ : Fin m, p₁ < p₂ ∧ univ \ M = {p₁, p₂} :=
    (lt_or_gt_of_ne hq12).elim (fun h ↦ ⟨q₁, q₂, h, hpair⟩)
      (fun h ↦ ⟨q₂, q₁, h, by rw [hpair, pair_comm]⟩)
  have hp1_true : (H₁.endMatch H₂ (H₂.openList[p₁.1]'p₁.2, true)).2 = true := by_contra fun h ↦
    (mem_sdiff.mp (hcompl.symm ▸ mem_insert_self p₁ {p₂})).2 (by simpa [M] using h)
  have hop1 := H₁.endMatch_isOpenEndpoint H₂ (ot p₁)
  rcases hm1 : H₁.endMatch H₂ (H₂.openList[p₁.1]'p₁.2, true) with ⟨v, fl⟩
  rw [hm1] at hp1_true hop1; dsimp at hp1_true; subst hp1_true
  obtain ⟨r, hr, hvr⟩ :=
    List.getElem_of_mem (H₂.mem_openList_iff.mpr ((H₁.isOpenEndpoint_true H₂ v).mp hop1))
  have hr_ne : (⟨r, hr⟩ : Fin m) ≠ p₁ := fun hEq ↦ H₁.endMatch_ne_self H₂ (ot p₁)
    (by rw [hm1, ← hvr]; congr 2; exact congrArg Fin.val hEq)
  have hr_notM : (⟨r, hr⟩ : Fin m) ∉ M := by
    have hinv := H₁.endMatch_endMatch H₂ (ot p₁); rw [hm1, ← hvr] at hinv; simp [M, hinv]
  have hr_eq : (⟨r, hr⟩ : Fin m) = p₂ :=
    mem_singleton.mp ((mem_insert.mp (hcompl ▸ mem_sdiff.mpr ⟨mem_univ _, hr_notM⟩)).resolve_left
      hr_ne)
  have hmatch12 : H₁.endMatch H₂ (H₂.openList[p₁.1]'p₁.2, true) =
      (H₂.openList[p₂.1]'p₂.2, true) := by rw [hm1, ← hvr]; congr 2; exact congrArg Fin.val hr_eq
  have hadj : p₂.1 = p₁.1 + 1 := by
    by_contra hne; have hlt_mid : p₁.1 + 1 < p₂.1 := by have : p₁.1 < p₂.1 := hp12; omega
    let mid : Fin m := ⟨p₁.1 + 1, by omega⟩
    have hmid_M : mid ∈ M := by_contra fun hnot ↦ by
      rcases mem_insert.mp (hcompl ▸ mem_sdiff.mpr ⟨mem_univ _, hnot⟩) with h | h <;>
        [have := congrArg Fin.val h; have := congrArg Fin.val (mem_singleton.mp h)] <;>
        (dsimp [mid] at this; omega)
    have hmid_f : (H₁.endMatch H₂ (H₂.openList[mid.1]'mid.2, true)).2 = false := by
      simpa [M] using hmid_M
    have hop_mid := H₁.endMatch_isOpenEndpoint H₂ (ot mid)
    rcases hmid_eq : H₁.endMatch H₂ (H₂.openList[mid.1]'mid.2, true) with ⟨a, fl⟩
    rw [hmid_eq] at hmid_f hop_mid; dsimp at hmid_f; subst hmid_f
    have hinv_mid := H₁.endMatch_endMatch H₂ (ot mid); rw [hmid_eq] at hinv_mid
    have hinv12 := H₁.endMatch_endMatch H₂ (ot p₁); rw [hmatch12] at hinv12
    have hb1 := (H₂.openList_getElem_lt_iff p₁.2 mid.2).mpr (by dsimp [mid]; omega)
    have hb2 := (H₂.openList_getElem_lt_iff mid.2 p₂.2).mpr (by dsimp [mid]; omega)
    exact H₁.endMatch_noncrossing H₂ hop_mid (ot p₂) (ot mid) (ot p₁)
      (by simp only [boundaryIdx_false, boundaryIdx_true]; omega)
      (by simp only [boundaryIdx_true]; omega) (by simp only [boundaryIdx_true]; omega)
      hinv_mid hinv12
  have hp_lt : p₁.1 + 1 < H₂.openList.length := hadj ▸ p₂.2
  have hmatch_adj : H₁.endMatch H₂ (H₂.openList[p₁.1]'(by omega), true) =
      (H₂.openList[p₁.1 + 1]'hp_lt, true) := by simpa only [hadj] using hmatch12
  refine ⟨p₁.1, hp_lt, hmatch_adj, fun q hq hqp hqp1 ↦ ?_, ?_⟩
  · have hqM : (⟨q, hq⟩ : Fin m) ∈ M := by_contra fun hnot ↦
      (mem_insert.mp (hcompl ▸ mem_sdiff.mpr ⟨mem_univ _, hnot⟩)).elim
        (fun h ↦ hqp (congrArg Fin.val h))
        (fun h ↦ hqp1 ((congrArg Fin.val (mem_singleton.mp h)).trans hadj))
    exact ⟨by simpa [M] using hqM, hM_in_S ⟨q, hq⟩ hqM⟩
  · have hcol := H₁.col_endMatch H₂ (H₂.openList[p₁.1]'(by omega), true)
    rw [hmatch_adj] at hcol; exact hcol.symm

/-- Effect of capping an adjacent pair `(r, r + 1)` of open strands in `H₂` on the cell inner
product when `H₂` has a unique adjacent self-matched pair `(p, p + 1)`. -/
theorem capAdjacent_cellInner_eq {R : Type*} [CommRing R] (x : R) (H₁ : ColoredHalfDiagram col w₁)
    (H₂ : ColoredHalfDiagram col w₂) (S₁ : Finset (Fin n)) (w_len : ℕ)
    (hS₁_open : ∀ i ∈ S₁, H₁.partner i = i) (hS₁_card : w_len = #S₁)
    (hNoSelf : ∀ i ∈ S₁, ∀ j ∈ S₁, (H₁.toFinpartition ⊔ H₂.toFinpartition).SameBlock i j → i = j)
    {p : ℕ} (hp : p + 1 < H₂.openList.length)
    (hmatch : H₁.endMatch H₂ (H₂.openList[p]'(by omega), true) = (H₂.openList[p + 1]'hp, true))
    (hothers : ∀ (q : ℕ) (hq : q < H₂.openList.length), q ≠ p → q ≠ p + 1 →
      (H₁.endMatch H₂ (H₂.openList[q]'hq, true)).2 = false ∧
        (H₁.endMatch H₂ (H₂.openList[q]'hq, true)).1 ∈ S₁)
    {r : ℕ} (hr : r + 1 < H₂.openList.length) :
    let P := H₁.toFinpartition ⊔ H₂.toFinpartition
    let Q := P ⊔ pairPartition (univ : Finset (Fin n)) (H₂.openList[r]'(by omega))
      (H₂.openList[r + 1]'hr) (subset_univ _)
    (if ∀ i ∈ S₁, ∀ j ∈ S₁, Q.SameBlock i j → i = j then x ^ (#Q.parts - w_len) else 0) =
      x ^ (#P.parts - (w_len + 1)) *
        (if r = p then x else if r + 1 = p ∨ p + 1 = r then (1 : R) else 0) := by
  intro P Q; set b : ∀ q, q < H₂.openList.length → Fin n := fun q hq ↦ H₂.openList[q]'hq
  have ot : ∀ q (hq : q < H₂.openList.length), H₁.IsOpenEndpoint H₂ (b q hq, true) :=
    fun q hq ↦ (H₁.isOpenEndpoint_true H₂ _).mpr (H₂.partner_openList_getElem hq)
  have hbp_same : P.SameBlock (b p (by omega)) (b (p + 1) hp) :=
    H₁.sameBlock_of_endMatch H₂ (ot p _) hmatch
  have hbp_disj : ∀ i ∈ S₁, ¬P.SameBlock i (b p (by omega)) := fun i hi hsb ↦ by
    have h := H₁.endMatch_of_sameBlock_ne H₂ (ot p _)
      ((H₁.isOpenEndpoint_false H₂ i).mpr (hS₁_open i hi)) hsb.symm (by simp)
    rw [hmatch] at h; simp at h
  have hbp1_disj : ∀ i ∈ S₁, ¬P.SameBlock i (b (p + 1) hp) := fun i hi hsb ↦
    hbp_disj i hi (hsb.trans hbp_same.symm)
  have hparts_ge : w_len + 1 ≤ #P.parts := by
    rw [hS₁_card]; exact card_parts_ge_of_distinct_blocks P S₁ _ hNoSelf hbp_disj
  have hbq_not_same : ∀ (q₁ q₂ : ℕ) (hq₁ : q₁ < H₂.openList.length) (hq₂ : q₂ < H₂.openList.length),
      q₁ ≠ q₂ → ¬(q₁ = p ∧ q₂ = p + 1) → ¬(q₁ = p + 1 ∧ q₂ = p) →
        ¬P.SameBlock (b q₁ hq₁) (b q₂ hq₂) := fun q₁ q₂ hq₁ hq₂ hne h12 h21 hsb ↦ by
    have h := H₁.endMatch_of_sameBlock_ne H₂ (ot q₁ hq₁) (ot q₂ hq₂) hsb
      (fun heq ↦ hne ((List.Nodup.getElem_inj_iff H₂.openList_nodup).mp (congrArg Prod.fst heq)))
    by_cases h1 : q₁ = p
    · subst h1; rw [hmatch] at h
      exact h12 ⟨rfl, (List.Nodup.getElem_inj_iff H₂.openList_nodup).mp (congrArg Prod.fst h).symm⟩
    by_cases h2 : q₁ = p + 1
    · subst h2; have hinv := H₁.endMatch_endMatch H₂ (ot p (by omega)); rw [hmatch] at hinv
      rw [hinv] at h; exact h21 ⟨rfl,
        (List.Nodup.getElem_inj_iff H₂.openList_nodup).mp (congrArg Prod.fst h).symm⟩
    have hf := (hothers q₁ hq₁ h1 h2).1; rw [h] at hf; simp at hf
  by_cases hrp : r = p
  · subst hrp; rw [show Q = P from sup_pairPartition_eq_left.mpr hbp_same,
      ite_eq_left_iff.mpr (fun h ↦ (h hNoSelf).elim)]; simp only [↓reduceIte, ← pow_succ]; congr 1
    omega
  by_cases hadj : r + 1 = p ∨ p + 1 = r
  · have hcard : #Q.parts + 1 = #P.parts := card_parts_sup_pairPartition_add_one (P := P)
      (x := b r (by omega)) (y := b (r + 1) hr) (subset_univ _)
      (hbq_not_same r (r + 1) (by omega) hr (by omega) (by omega) (by omega))
    have hcond : ∀ i ∈ S₁, ∀ j ∈ S₁, Q.SameBlock i j → i = j := fun i hi j hj hsb ↦ by
      rcases (sameBlock_sup_pairPartition_iff P (subset_univ _) i j).mp hsb with
        h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hNoSelf i hi j hj h
      · exact hadj.elim (fun h ↦ (hbp_disj j hj (h ▸ h2)).elim)
          (fun h ↦ (hbp1_disj i hi (h ▸ h1)).elim)
      · exact hadj.elim (fun h ↦ (hbp_disj i hi (h ▸ h1)).elim)
          (fun h ↦ (hbp1_disj j hj (h ▸ h2)).elim)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim)]; simp only [hrp, hadj, ↓reduceIte, mul_one]
    congr 1; omega
  simp only [hrp, hadj, ↓reduceIte, mul_zero]; rw [ite_eq_right_iff]; intro hcond; exfalso
  have hconn : ∀ q (hq : q < H₂.openList.length), q ≠ p → q ≠ p + 1 →
      ∃ a ∈ S₁, P.SameBlock a (b q hq) := fun q hq h1 h2 ↦ by
    obtain ⟨hf, haS⟩ := hothers q hq h1 h2
    rcases heq : H₁.endMatch H₂ (b q hq, true) with ⟨a, fl⟩
    rw [heq] at hf haS; dsimp at hf haS; subst hf
    exact ⟨a, haS, (H₁.sameBlock_of_endMatch H₂ (ot q hq) heq).symm⟩
  obtain ⟨a₁, ha₁, h1⟩ := hconn r (by omega) hrp (by omega)
  obtain ⟨a₂, ha₂, h2⟩ := hconn (r + 1) hr (by omega) (by omega)
  have haeq := hcond a₁ ha₁ a₂ ha₂
    ((sameBlock_sup_pairPartition_iff P (subset_univ _) a₁ a₂).mpr (Or.inr (Or.inl ⟨h1, h2⟩)))
  subst haeq
  exact hbq_not_same r (r + 1) (by omega) hr (by omega) (by omega) (by omega) (h1.symm.trans h2)
end Capping
end ColoredHalfDiagram
end
end PaperLib.Finpartition
