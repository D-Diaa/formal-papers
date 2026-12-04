module

public import PaperLib.Order.Partition.ColoredHalfDiagram
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevRescaled
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal Colored Meander Determinant

This file proves Di Francesco's universal colored meander determinant formula via recursive `snoc`
decomposition of colored half-diagrams, adjacent open-strand capping, Chebyshev telescoping
identities, and a division-free block Schur-complement factorization. All proofs use only standard
Lean axioms.

## Main Definitions & Theorems

* `PaperLib.Finpartition.coloredTrailingRun`, `PaperLib.Finpartition.coloredWalkCount`,
  `PaperLib.Finpartition.coloredWalkDownSteps`, `PaperLib.Finpartition.chebEval`: run-length, walk
  counts, and evaluated Chebyshev polynomials.
* `PaperLib.Finpartition.ColoredHalfDiagram.snocUp`,
  `PaperLib.Finpartition.ColoredHalfDiagram.snocDown`,
  `PaperLib.Finpartition.ColoredHalfDiagram.capAt`,
  `PaperLib.Finpartition.card_coloredHalfDiagram_eq_coloredWalkCount`: recursive boundary
  decomposition, trailing capping, and enumeration.
* `PaperLib.Finpartition.det_coloredGramMatrix_snoc_zero`,
  `PaperLib.Finpartition.det_coloredGramMatrix_snoc_pos`,
  `PaperLib.Finpartition.det_coloredGramMatrix_mul_prod_chebEval`,
  `PaperLib.Finpartition.det_coloredGramMatrix_mul_prod_meanderChebyshev`: division-free
  Schur-complement recurrences and universal colored meander determinant identity over `R` and in
  `ℤ[X]`.
-/

open Finset Finpartition PaperLib.Polynomial.Chebyshev
open scoped Polynomial
namespace PaperLib.Finpartition
public section

/-! ### Section 1: Trailing Run-Length and Colored Walk Counting -/
section WalkCounts
variable {α : Type*} [DecidableEq α]

/-- Length of the trailing run of color `c` in a color word `w`. -/
def coloredTrailingRun (c : α) (w : List α) : ℕ := (w.reverse.takeWhile (· == c)).length
theorem coloredTrailingRun_def (c : α) (w : List α) :
    coloredTrailingRun c w = (w.reverse.takeWhile (· == c)).length := by
      unfold coloredTrailingRun; rfl
@[simp] theorem coloredTrailingRun_nil (c : α) : coloredTrailingRun c [] = 0 := by
  simp [coloredTrailingRun_def]
@[simp] theorem coloredTrailingRun_append_singleton (c d : α) (w₀ : List α) :
    coloredTrailingRun c (w₀ ++ [d]) = if d = c then coloredTrailingRun c w₀ + 1 else 0 := by
  rw [coloredTrailingRun_def, coloredTrailingRun_def, List.reverse_append, List.reverse_singleton,
    List.singleton_append]
  by_cases h : d = c; · subst h; simp
  simp [h, beq_eq_false_iff_ne.mpr h]
theorem coloredTrailingRun_le_length (c : α) (w : List α) : coloredTrailingRun c w ≤ w.length := by
  rw [coloredTrailingRun_def, ← List.length_reverse (as := w)]
  exact (List.takeWhile_prefix _).sublist.length_le
theorem coloredTrailingRun_pos_iff (c : α) (w : List α) :
    0 < coloredTrailingRun c w ↔ ∃ w₀, w = w₀ ++ [c] := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w₀ d _ =>
    rw [coloredTrailingRun_append_singleton]; by_cases h : d = c; · subst h; simp
    simp only [h, ↓reduceIte, lt_self_iff_false, false_iff, not_exists]
    intro w₁ hEq; have := congrArg List.reverse hEq; simp [h] at this
theorem coloredTrailingRun_eq_zero_iff (c : α) (w : List α) :
    coloredTrailingRun c w = 0 ↔ ∀ w₀, w ≠ w₀ ++ [c] :=
  ⟨fun h w₀ hw ↦ by subst hw; simp at h, fun h ↦ by_contra fun hne ↦ by
    obtain ⟨w₀, hw₀⟩ :=
      (coloredTrailingRun_pos_iff c w).mp (Nat.pos_of_ne_zero hne); exact h w₀ hw₀⟩
private lemma reverse_head_ne_of_trailingRun_eq_zero {c d : α} {w r : List α}
    (h0 : coloredTrailingRun c w = 0) (hr : w.reverse = d :: r) : d ≠ c := fun hEq ↦ by
  subst hEq; exact (coloredTrailingRun_eq_zero_iff _ _).mp h0 r.reverse
    (by rw [← List.reverse_reverse w, hr, List.reverse_cons])
private lemma getElem_of_trailingRun (c : α) :
    ∀ (w : List α) (i : ℕ) (hi : i < w.length), w.length - coloredTrailingRun c w ≤ i →
      w[i] = c := by
  intro w; induction w using List.reverseRecOn with
  | nil => intro i hi; simp at hi
  | append_singleton w₀ d ih =>
    intro i hi hge; rw [coloredTrailingRun_append_singleton] at hge
    rw [List.length_append, List.length_singleton] at hi hge; by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte] at hge
      by_cases hi' : i < w₀.length; · rw [List.getElem_append_left hi']; exact ih i hi' (by omega)
      have hEq : i = w₀.length := by omega
      subst hEq; simp
    · simp only [hdc, ↓reduceIte, Nat.sub_zero] at hge; omega
private lemma getElem_before_trailingRun (c : α) :
    ∀ (w : List α) (hpos : 0 < w.length - coloredTrailingRun c w),
      w[w.length - coloredTrailingRun c w - 1]'(by omega) ≠ c := by
  intro w; induction w using List.reverseRecOn with
  | nil => intro hpos; simp at hpos
  | append_singleton w₀ d ih =>
    intro hpos; have hlen : (w₀ ++ [d]).length = w₀.length + 1 := by simp
    by_cases hdc : d = c
    · subst hdc
      have htr : coloredTrailingRun d (w₀ ++ [d]) = coloredTrailingRun d w₀ + 1 := by simp
      rw [List.getElem_append_left (by omega)]
      simpa only [show (w₀ ++ [d]).length - coloredTrailingRun d (w₀ ++ [d]) - 1 =
        w₀.length - coloredTrailingRun d w₀ - 1 by omega] using ih (by omega)
    · have htr : coloredTrailingRun c (w₀ ++ [d]) = 0 := by simp [hdc]
      simp only [show (w₀ ++ [d]).length - coloredTrailingRun c (w₀ ++ [d]) - 1 = w₀.length by
        omega, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]; exact hdc

/-- Recursive count of colored half-diagrams on `col : Fin n → α` with open-strand word `w`. -/
def coloredWalkCount : ∀ {n : ℕ}, (Fin n → α) → List α → ℕ
  | 0, _, w => if w = [] then 1 else 0
  | n + 1, col, w =>
    (match w.reverse with
      | d :: r => if d = col (Fin.last n) then coloredWalkCount (Fin.init col) r.reverse else 0
      | [] => 0) + coloredWalkCount (Fin.init col) (w ++ [col (Fin.last n)])
@[simp] theorem coloredWalkCount_zero (col : Fin 0 → α) (w : List α) :
    coloredWalkCount col w = if w = [] then 1 else 0 := by rw [coloredWalkCount]
theorem coloredWalkCount_succ_append {n : ℕ} (col : Fin (n + 1) → α) (w₀ : List α) :
    coloredWalkCount col (w₀ ++ [col (Fin.last n)]) = coloredWalkCount (Fin.init col) w₀ +
      coloredWalkCount (Fin.init col) ((w₀ ++ [col (Fin.last n)]) ++ [col (Fin.last n)]) := by
  rw [coloredWalkCount]; simp
theorem coloredWalkCount_succ_of_trailingRun_eq_zero {n : ℕ} (col : Fin (n + 1) → α) {w : List α}
    (h0 : coloredTrailingRun (col (Fin.last n)) w = 0) :
    coloredWalkCount col w = coloredWalkCount (Fin.init col) (w ++ [col (Fin.last n)]) := by
  rw [coloredWalkCount]; cases hr : w.reverse with
  | nil => simp
  | cons d r => simp [reverse_head_ne_of_trailingRun_eq_zero h0 hr]
theorem coloredWalkCount_eq_zero_of_lt_length :
    ∀ {n : ℕ} (col : Fin n → α) (w : List α), n < w.length → coloredWalkCount col w = 0
  | 0, col, w, h => by
    rw [coloredWalkCount_zero]; simp [show w ≠ [] from fun h0 ↦ by subst h0; simp at h]
  | n + 1, col, w, h => by
    rw [coloredWalkCount, coloredWalkCount_eq_zero_of_lt_length (Fin.init col) _ (by simp; omega),
      add_zero]
    cases hr : w.reverse with
    | nil => rfl
    | cons d r =>
      dsimp only; split_ifs
      · have hw : w.length = r.length + 1 := by rw [← List.length_reverse, hr, List.length_cons]
        exact coloredWalkCount_eq_zero_of_lt_length (Fin.init col) r.reverse
          (by rw [List.length_reverse]; omega)
      · rfl

/-- Total count of down-steps of trailing-run height `r` across all colored half-diagram walks on
`col : Fin n → α` ending at open word `w`. -/
def coloredWalkDownSteps : ∀ {n : ℕ}, (Fin n → α) → List α → ℕ → ℕ
  | 0, _, _, _ => 0
  | n + 1, col, w, r =>
    (match w.reverse with
      | d :: rest =>
        if d = col (Fin.last n) then coloredWalkDownSteps (Fin.init col) rest.reverse r else 0
      | [] => 0) + coloredWalkDownSteps (Fin.init col) (w ++ [col (Fin.last n)]) r +
    if coloredTrailingRun (col (Fin.last n)) w + 1 = r then
      coloredWalkCount (Fin.init col) (w ++ [col (Fin.last n)]) else 0
@[simp] theorem coloredWalkDownSteps_zero (col : Fin 0 → α) (w : List α) (r : ℕ) :
    coloredWalkDownSteps col w r = 0 := by rw [coloredWalkDownSteps]
theorem coloredWalkDownSteps_succ_append {n : ℕ} (col : Fin (n + 1) → α) (w₀ : List α) (r : ℕ) :
    coloredWalkDownSteps col (w₀ ++ [col (Fin.last n)]) r =
      coloredWalkDownSteps (Fin.init col) w₀ r +
      coloredWalkDownSteps (Fin.init col) ((w₀ ++ [col (Fin.last n)]) ++ [col (Fin.last n)]) r +
      if coloredTrailingRun (col (Fin.last n)) (w₀ ++ [col (Fin.last n)]) + 1 = r then
        coloredWalkCount (Fin.init col) ((w₀ ++ [col (Fin.last n)]) ++ [col (Fin.last n)])
      else 0 := by rw [coloredWalkDownSteps]; simp
theorem coloredWalkDownSteps_succ_of_trailingRun_eq_zero {n : ℕ} (col : Fin (n + 1) → α)
    {w : List α} (h0 : coloredTrailingRun (col (Fin.last n)) w = 0) (r : ℕ) :
    coloredWalkDownSteps col w r =
      coloredWalkDownSteps (Fin.init col) (w ++ [col (Fin.last n)]) r +
      if 1 = r then coloredWalkCount (Fin.init col) (w ++ [col (Fin.last n)]) else 0 := by
  rw [coloredWalkDownSteps, h0, zero_add]; cases hr : w.reverse with
  | nil => simp
  | cons d rest => simp [reverse_head_ne_of_trailingRun_eq_zero h0 hr]
theorem coloredWalkDownSteps_eq_zero_of_gt :
    ∀ {n : ℕ} (col : Fin n → α) (w : List α) {r : ℕ}, n < r → coloredWalkDownSteps col w r = 0
  | 0, col, w, _, _ => coloredWalkDownSteps_zero col w _
  | n + 1, col, w, r, hr => by
    rw [coloredWalkDownSteps, coloredWalkDownSteps_eq_zero_of_gt (Fin.init col) _ (by omega)]
    have h1 : (match w.reverse with
        | d :: rest =>
          if d = col (Fin.last n) then coloredWalkDownSteps (Fin.init col) rest.reverse r else 0
        | [] => 0) = 0 := by
      cases w.reverse with
      | nil => rfl
      | cons _ rest =>
        dsimp only; split_ifs
        · exact coloredWalkDownSteps_eq_zero_of_gt (Fin.init col) rest.reverse (by omega)
        · rfl
    have h3 : (if coloredTrailingRun (col (Fin.last n)) w + 1 = r then
        coloredWalkCount (Fin.init col) (w ++ [col (Fin.last n)]) else 0) = 0 := by
      split_ifs
      · apply coloredWalkCount_eq_zero_of_lt_length
        have := coloredTrailingRun_le_length (col (Fin.last n)) w; simp; omega
      · rfl
    rw [h1, h3]
end WalkCounts

/-! ### Section 2: Partition Embedding Helper -/

section PartitionEmbed
private lemma sameBlock_of_le {ι : Type*} [DecidableEq ι] {s : Finset ι} {P Q : Finpartition s}
    (h : P ≤ Q) {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : P.SameBlock a b) : Q.SameBlock a b := by
  simpa only [toSetoid_r_iff] using (toSetoid_le_iff.mpr h) (x := ⟨a, ha⟩) (y := ⟨b, hb⟩) hab
private noncomputable def embedPart {n : ℕ} (P : Finpartition (univ : Finset (Fin n))) :
    Finpartition (univ : Finset (Fin (n + 1))) :=
  ofSubtypeSetoid univ
    { r := fun a b ↦ (a.1 = Fin.last n ∧ b.1 = Fin.last n) ∨
        ∃ i j : Fin n, a.1 = i.castSucc ∧ b.1 = j.castSucc ∧ P.SameBlock i j
      iseqv := ⟨fun a ↦ Fin.lastCases (motive := fun x ↦ (x = Fin.last n ∧ x = Fin.last n) ∨
            ∃ i j : Fin n, x = i.castSucc ∧ x = j.castSucc ∧ P.SameBlock i j) (Or.inl ⟨rfl, rfl⟩)
            (fun i ↦ Or.inr ⟨i, i, rfl, rfl, P.sameBlock_refl (mem_univ i)⟩) a.1,
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)
          (fun ⟨i, j, h1, h2, hab⟩ ↦ Or.inr ⟨j, i, h2, h1, hab.symm⟩),
        fun h1 h2 ↦ h1.elim (fun ⟨h1a, h1b⟩ ↦ h2.elim (fun ⟨_, h2b⟩ ↦ Or.inl ⟨h1a, h2b⟩)
            fun ⟨j', _, h2a, _, _⟩ ↦ (Fin.castSucc_ne_last j' (h2a.symm.trans h1b)).elim)
          fun ⟨i, j, h1a, h1b, h1c⟩ ↦ h2.elim
            (fun ⟨h2a, _⟩ ↦ (Fin.castSucc_ne_last j (h1b.symm.trans h2a)).elim)
            fun ⟨_, k, h2a, h2b, h2c⟩ ↦ Or.inr ⟨i, k, h1a, h2b,
              h1c.trans (Fin.castSucc_injective n (h1b.symm.trans h2a) ▸ h2c)⟩⟩ }
private lemma sameBlock_embedPart_iff {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (a b : Fin (n + 1)) : (embedPart P).SameBlock a b ↔ (a = Fin.last n ∧ b = Fin.last n) ∨
      ∃ i j : Fin n, a = i.castSucc ∧ b = j.castSucc ∧ P.SameBlock i j :=
  sameBlock_ofSubtypeSetoid_iff (a := ⟨a, mem_univ a⟩) (b := ⟨b, mem_univ b⟩)
private lemma sameBlock_embedPart_castSucc {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (i j : Fin n) : (embedPart P).SameBlock i.castSucc j.castSucc ↔ P.SameBlock i j := by
  rw [sameBlock_embedPart_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨h, _⟩ ↦ (Fin.castSucc_ne_last i h).elim)
    (fun ⟨_, _, h1, h2, h3⟩ ↦ by
      rw [Fin.castSucc_injective n h1, Fin.castSucc_injective n h2]; exact h3),
    fun h ↦ Or.inr ⟨i, j, rfl, rfl, h⟩⟩
private lemma not_sameBlock_embedPart_last {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (i : Fin n) : ¬(embedPart P).SameBlock i.castSucc (Fin.last n) := by
  rw [sameBlock_embedPart_iff]
  exact fun h ↦ h.elim (fun ⟨h, _⟩ ↦ Fin.castSucc_ne_last i h)
    (fun ⟨_, j, _, h, _⟩ ↦ Fin.castSucc_ne_last j h.symm)
private lemma embedPart_sup {n : ℕ} (P Q : Finpartition (univ : Finset (Fin n))) :
    embedPart (P ⊔ Q) = embedPart P ⊔ embedPart Q := by
  have hmono : ∀ {A B : Finpartition (univ : Finset (Fin n))}, A ≤ B → embedPart A ≤ embedPart B :=
    fun h ↦ toSetoid_le_iff.mp fun ⟨a, _⟩ ⟨b, _⟩ hab ↦ by
      simp only [toSetoid_r_iff, sameBlock_embedPart_iff] at hab ⊢
      exact hab.imp_right fun ⟨i, j, h1, h2, hij⟩ ↦
        ⟨i, j, h1, h2, sameBlock_of_le h (mem_univ _) (mem_univ _) hij⟩
  refine le_antisymm ?_ (sup_le (hmono le_sup_left) (hmono le_sup_right))
  rw [← toSetoid_le_iff]; intro ⟨a, _⟩ ⟨b, _⟩ hab; simp only [toSetoid_r_iff] at hab ⊢
  rcases (sameBlock_embedPart_iff (P ⊔ Q) a b).mp hab with ⟨rfl, rfl⟩ | ⟨i, j, rfl, rfl, hij⟩
  · exact (embedPart P ⊔ embedPart Q).sameBlock_refl (mem_univ _)
  · exact ((sameBlock_sup_iff_of_mem _ _ (mem_univ i)).mp hij).rec (fun x y hxy ↦ hxy.elim
        (fun hx ↦ sameBlock_of_le le_sup_left (mem_univ _) (mem_univ _)
          ((sameBlock_embedPart_castSucc P x y).mpr hx))
        (fun hy ↦ sameBlock_of_le le_sup_right (mem_univ _) (mem_univ _)
          ((sameBlock_embedPart_castSucc Q x y).mpr hy)))
      (fun _ ↦ (embedPart P ⊔ embedPart Q).sameBlock_refl (mem_univ _))
      (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
private lemma card_parts_embedPart {n : ℕ} (P : Finpartition (univ : Finset (Fin n))) :
    #(embedPart P).parts = #P.parts + 1 := by
  have hpart_last : (embedPart P).part (Fin.last n) = {Fin.last n} := by
    ext x; rw [← sameBlock_iff_mem_part, sameBlock_embedPart_iff, mem_singleton]
    exact ⟨fun h ↦ h.elim And.left (fun ⟨_, j, _, h, _⟩ ↦ (Fin.castSucc_ne_last j h.symm).elim),
      fun h ↦ Or.inl ⟨h, rfl⟩⟩
  have hpart_cast : ∀ i : Fin n, (embedPart P).part i.castSucc = (P.part i).image Fin.castSucc :=
    fun i ↦ by
      ext x; rw [← sameBlock_iff_mem_part, sameBlock_embedPart_iff, mem_image]
      exact ⟨fun h ↦ h.elim (fun ⟨_, h⟩ ↦ (Fin.castSucc_ne_last i h).elim)
        (fun ⟨j, _, hx, hi, hij⟩ ↦ ⟨j, (sameBlock_iff_mem_part _ _ _).mp
          (Fin.castSucc_injective n hi ▸ hij), hx.symm⟩),
        fun ⟨j, hj, hx⟩ ↦ Or.inr ⟨j, i, hx.symm, rfl, (sameBlock_iff_mem_part _ _ _).mpr hj⟩⟩
  have hparts : (embedPart P).parts =
      insert ({Fin.last n} : Finset (Fin (n + 1))) (P.parts.image (Finset.image Fin.castSucc)) := by
    ext B; simp only [mem_insert, mem_image]; refine ⟨fun hB ↦ ?_, ?_⟩
    · obtain ⟨x, hx⟩ := (embedPart P).nonempty_of_mem_parts hB
      have hBx : B = (embedPart P).part x := ((embedPart P).part_eq_of_mem hB hx).symm
      by_cases hxl : x = Fin.last n; · left; rw [hBx, hxl, hpart_last]
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hxl
      exact Or.inr ⟨P.part i, P.part_mem.mpr (mem_univ i), (hBx.trans (hpart_cast i)).symm⟩
    · rintro (rfl | ⟨A, hA, rfl⟩)
      · rw [← hpart_last]; exact (embedPart P).part_mem.mpr (mem_univ _)
      · obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hA
        rw [← P.part_eq_of_mem hA hi, ← hpart_cast i]; exact (embedPart P).part_mem.mpr (mem_univ _)
  have hnotmem : ({Fin.last n} : Finset (Fin (n + 1))) ∉
      P.parts.image (Finset.image Fin.castSucc) := fun hm ↦ by
    obtain ⟨A, _, hA⟩ := mem_image.mp hm
    obtain ⟨i, _, hi⟩ := mem_image.mp (hA.symm ▸ mem_singleton_self _)
    exact Fin.castSucc_ne_last i hi
  rw [hparts, card_insert_of_notMem hnotmem, card_image_of_injective]
  intro A₁ A₂ hEq; ext i
  simpa only [mem_image, Fin.castSucc_inj, exists_eq_right] using Finset.ext_iff.mp hEq i.castSucc
end PartitionEmbed

/-! ### Section 3: Recursive `snoc` Decomposition, Trailing Capping, and Enumeration -/

namespace ColoredHalfDiagram
section DiagramOps
variable {α : Type*} [DecidableEq α]

/-- Extend a colored half-diagram on `Fin n` to `Fin (n + 1)` by adding `Fin.last n` as an open
vertex. -/
def snocUp {n : ℕ} {col : Fin (n + 1) → α} {w₀ : List α}
    (H : ColoredHalfDiagram (Fin.init col) w₀) :
    ColoredHalfDiagram col (w₀ ++ [col (Fin.last n)]) where
  partner := Fin.lastCases (Fin.last n) fun i ↦ (H.partner i).castSucc
  involutive x := Fin.lastCases (by simp) (fun i ↦ by simp) x
  noncrossing a b c hab hbc hac := by
    by_cases hc : c = Fin.last n
    · subst hc; obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (hab.trans hbc))
      simp only [Fin.lastCases_castSucc] at hac; exact (Fin.castSucc_ne_last _ hac).elim
    have hcl : c < Fin.last n := lt_of_le_of_ne (Fin.le_last c) hc
    obtain ⟨a', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (hab.trans (hbc.trans hcl)))
    obtain ⟨b', rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (hbc.trans hcl))
    obtain ⟨c', rfl⟩ := Fin.eq_castSucc_of_ne_last hc
    simp only [Fin.lastCases_castSucc, Fin.castSucc_inj,
      Fin.castSucc_lt_castSucc_iff] at hab hbc hac ⊢
    obtain ⟨h1, h2, h3⟩ := H.noncrossing a' b' c' hab hbc hac
    exact ⟨h1, h2, fun h ↦ h3 (Fin.castSucc_injective n h)⟩
  color_partner x :=
    Fin.lastCases (by simp) (fun i ↦ by simpa [Fin.init] using H.color_partner i) x
  openWord := by
    rw [List.finRange_succ_last, List.filter_append, List.map_append]
    have h1 : ((List.finRange n).map Fin.castSucc).filter
        (fun x ↦ Fin.lastCases (Fin.last n) (fun i ↦ (H.partner i).castSucc) x = x) =
        ((List.finRange n).filter fun i ↦ H.partner i = i).map Fin.castSucc := by
      rw [List.filter_map]; congr 1; apply List.filter_congr; intro i _; simp
    rw [h1, List.map_map]; change ((List.finRange n).filter _).map (Fin.init col) ++ _ = _
    rw [H.openWord]; simp
@[simp] theorem snocUp_partner_last {n : ℕ} {col : Fin (n + 1) → α} {w₀ : List α}
    (H : ColoredHalfDiagram (Fin.init col) w₀) :
    (snocUp H).partner (Fin.last n) = Fin.last n := by simp [snocUp]
@[simp] theorem snocUp_partner_castSucc {n : ℕ} {col : Fin (n + 1) → α} {w₀ : List α}
    (H : ColoredHalfDiagram (Fin.init col) w₀) (i : Fin n) :
    (snocUp H).partner i.castSucc = (H.partner i).castSucc := by simp [snocUp]
private lemma openList_snocUp {n : ℕ} {col : Fin (n + 1) → α} {w₀ : List α}
    (H : ColoredHalfDiagram (Fin.init col) w₀) :
    H.snocUp.openList = H.openList.map Fin.castSucc ++ [Fin.last n] := by
  rw [H.snocUp.openList_def, H.openList_def, List.finRange_succ_last, List.filter_append]
  congr 1; · rw [List.filter_map]; congr 1; exact List.filter_congr fun i _ ↦ by simp
  simp
private lemma toFinpartition_snocUp {n : ℕ} {col : Fin (n + 1) → α} {w₀ : List α}
    (H : ColoredHalfDiagram (Fin.init col) w₀) :
    (snocUp H).toFinpartition = embedPart H.toFinpartition := by
  apply Finpartition.toSetoid_injective; ext ⟨a, _⟩ ⟨b, _⟩
  simp only [toSetoid_r_iff, sameBlock_toFinpartition_iff, sameBlock_embedPart_iff]
  refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b <;>
    simp [Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last _)]

/-- The rightmost open vertex of a colored half-diagram with open word `w ++ [c]`. -/
def lastOpen {n : ℕ} {col : Fin n → α} {w : List α} {c : α}
    (H : ColoredHalfDiagram col (w ++ [c])) : Fin n :=
  H.openList.getLast (fun hnil ↦ by
    have := congrArg List.length hnil; rw [H.openList_length] at this; simp at this)
theorem lastOpen_eq_getElem {n : ℕ} {col : Fin n → α} {w : List α} {c : α}
    (H : ColoredHalfDiagram col (w ++ [c])) :
    H.lastOpen = H.openList[w.length]'(by rw [H.openList_length]; simp) := by
  unfold lastOpen; rw [List.getLast_eq_getElem]; congr 1; rw [H.openList_length]; simp
@[simp] theorem partner_lastOpen {n : ℕ} {col : Fin n → α} {w : List α} {c : α}
    (H : ColoredHalfDiagram col (w ++ [c])) : H.partner H.lastOpen = H.lastOpen := by
  rw [lastOpen_eq_getElem]; exact H.partner_openList_getElem _
theorem col_lastOpen {n : ℕ} {col : Fin n → α} {w : List α} {c : α}
    (H : ColoredHalfDiagram col (w ++ [c])) : col H.lastOpen = c := by
  rw [lastOpen_eq_getElem, H.col_openList_getElem (by simp)]; simp
theorem le_lastOpen_of_partner_eq {n : ℕ} {col : Fin n → α} {w : List α} {c : α}
    (H : ColoredHalfDiagram col (w ++ [c])) {i : Fin n} (hi : H.partner i =
      i) : i ≤ H.lastOpen := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (H.mem_openList_iff.mpr hi)
  rw [lastOpen_eq_getElem]; by_cases hEq : idx = w.length; · subst hEq; exact le_rfl
  rw [H.openList_length] at hidx; simp at hidx
  exact le_of_lt ((H.openList_getElem_lt_iff _ _).mpr (by omega))
omit [DecidableEq α] in
private lemma snocDown_word_eq (w : List α) (c : α) :
    ((w ++ [c]) ++ [c]).take w.length ++ ((w ++ [c]) ++ [c]).drop (w.length + 2) = w := by
  rw [List.append_assoc, List.take_left, List.drop_eq_nil_of_le (by simp), List.append_nil]

/-- Extend a colored half-diagram on `Fin n` with open word `w ++ [col (Fin.last n)]` to
`Fin (n + 1)` with open word `w` by pairing `Fin.last n` with the rightmost open vertex. -/
def snocDown {n : ℕ} {col : Fin (n + 1) → α} {w : List α}
    (H : ColoredHalfDiagram (Fin.init col) (w ++ [col (Fin.last n)])) :
    ColoredHalfDiagram col w :=
  snocDown_word_eq w (col (Fin.last n)) ▸
    H.snocUp.capAdjacent w.length (by simp) (by
      rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl,
        List.getElem_append_right (by simp)]; simp)
private lemma partner_eqRec {n : ℕ} {col : Fin n → α} {w₁ w₂ : List α} (h : w₁ = w₂)
    (D : ColoredHalfDiagram col w₁) (x : Fin n) : (h ▸ D).partner x = D.partner x := by subst h; rfl
private lemma toFinpartition_eqRec {n : ℕ} {col : Fin n → α} {w₁ w₂ : List α} (h : w₁ = w₂)
    (D : ColoredHalfDiagram col w₁) : (h ▸ D).toFinpartition = D.toFinpartition := by subst h; rfl
private lemma snocUp_openList_lastOpen {n : ℕ} {col : Fin (n + 1) → α} {w : List α}
    (H : ColoredHalfDiagram (Fin.init col) (w ++ [col (Fin.last n)])) :
    H.snocUp.openList[w.length]'(by rw [H.snocUp.openList_length]; simp) = H.lastOpen.castSucc ∧
      H.snocUp.openList[w.length + 1]'(by rw [H.snocUp.openList_length]; simp) = Fin.last n := by
  simp only [openList_snocUp]
  exact ⟨by rw [List.getElem_append_left (by simp [H.openList_length]), List.getElem_map,
      H.lastOpen_eq_getElem],
    by rw [List.getElem_append_right (by simp [H.openList_length])]; simp [H.openList_length]⟩
private lemma snocDown_partner_eq {n : ℕ} {col : Fin (n + 1) → α} {w : List α}
    (H : ColoredHalfDiagram (Fin.init col) (w ++ [col (Fin.last n)])) (x : Fin (n + 1)) :
    (snocDown H).partner x = if x = H.lastOpen.castSucc then Fin.last n
      else if x = Fin.last n then H.lastOpen.castSucc else H.snocUp.partner x := by
  unfold snocDown
  rw [partner_eqRec, ColoredHalfDiagram.capAdjacent_partner,
    (snocUp_openList_lastOpen H).1, (snocUp_openList_lastOpen H).2]
@[simp] theorem snocDown_partner_last {n : ℕ} {col : Fin (n + 1) → α} {w : List α}
    (H : ColoredHalfDiagram (Fin.init col) (w ++ [col (Fin.last n)])) :
    (snocDown H).partner (Fin.last n) = H.lastOpen.castSucc := by
  rw [snocDown_partner_eq]; simp [Ne.symm (Fin.castSucc_ne_last _)]
@[simp] theorem snocDown_partner_lastOpen {n : ℕ} {col : Fin (n + 1) → α} {w : List α}
    (H : ColoredHalfDiagram (Fin.init col) (w ++ [col (Fin.last n)])) :
    (snocDown H).partner H.lastOpen.castSucc = Fin.last n := by rw [snocDown_partner_eq]; simp
theorem snocDown_partner_castSucc_of_ne {n : ℕ} {col : Fin (n + 1) → α} {w : List α}
    (H : ColoredHalfDiagram (Fin.init col) (w ++ [col (Fin.last n)])) {i : Fin n}
    (hi : i ≠ H.lastOpen) : (snocDown H).partner i.castSucc = (H.partner i).castSucc := by
  rw [snocDown_partner_eq]; simp [Fin.castSucc_ne_last, hi]
private lemma toFinpartition_snocDown {n : ℕ} {col : Fin (n + 1) → α} {w : List α}
    (H : ColoredHalfDiagram (Fin.init col) (w ++ [col (Fin.last n)])) :
    (snocDown H).toFinpartition = embedPart H.toFinpartition ⊔
      pairPartition (univ : Finset (Fin (n + 1))) H.lastOpen.castSucc (Fin.last n)
        (subset_univ _) := by
  unfold snocDown; rw [toFinpartition_eqRec, ColoredHalfDiagram.toFinpartition_capAdjacent,
    toFinpartition_snocUp, (snocUp_openList_lastOpen H).1, (snocUp_openList_lastOpen H).2]
private lemma snocUp_injective {n : ℕ} {col : Fin (n + 1) → α} {w₀ : List α} :
    Function.Injective (snocUp (col := col) (w₀ := w₀)) := fun _ _ h ↦ by
  apply ColoredHalfDiagram.ext; funext i; simpa using congrArg (fun H ↦ H.partner i.castSucc) h
private lemma snocDown_injective {n : ℕ} {col : Fin (n + 1) → α} {w : List α} :
    Function.Injective (snocDown (col := col) (w := w)) := fun H₁ H₂ h ↦ by
  have hlast : H₁.lastOpen = H₂.lastOpen := by
    simpa using congrArg (fun H ↦ H.partner (Fin.last n)) h
  apply ColoredHalfDiagram.ext; funext i
  by_cases hi : i = H₁.lastOpen; · subst hi; rw [H₁.partner_lastOpen, hlast, H₂.partner_lastOpen]
  have := congrArg (fun H ↦ H.partner i.castSucc) h
  rw [snocDown_partner_castSucc_of_ne H₁ hi,
    snocDown_partner_castSucc_of_ne H₂ (hlast ▸ hi)] at this
  exact Fin.castSucc_injective n this
private lemma exists_snocUp_of_partner_last_eq {n : ℕ} {col : Fin (n + 1) → α} {w₀ : List α}
    (H : ColoredHalfDiagram col (w₀ ++ [col (Fin.last n)]))
    (hfix : H.partner (Fin.last n) = Fin.last n) :
    ∃ H₀ : ColoredHalfDiagram (Fin.init col) w₀, snocUp H₀ = H := by
  have hne : ∀ i : Fin n, H.partner i.castSucc ≠ Fin.last n := fun i h ↦
    Fin.castSucc_ne_last i (by rw [← H.partner_partner i.castSucc, h, hfix])
  let p : Fin n → Fin n := fun i ↦ (H.partner i.castSucc).castPred (hne i)
  have hp_cast : ∀ i : Fin n, (p i).castSucc = H.partner i.castSucc :=
    fun i ↦ Fin.castSucc_castPred _ _
  refine ⟨⟨p, fun i ↦ Fin.castSucc_injective n (by rw [hp_cast, hp_cast, H.partner_partner]),
    fun a b c hab hbc hac ↦ ?_,
    fun i ↦ by simpa [Fin.init, ← hp_cast i] using H.color_partner i.castSucc, ?_⟩,
    ColoredHalfDiagram.ext (funext fun x ↦
      Fin.lastCases (by simp [hfix]) (fun i ↦ by simp [hp_cast i]) x)⟩
  · obtain ⟨h1, h2, h3⟩ := H.noncrossing a.castSucc b.castSucc c.castSucc
      (Fin.castSucc_lt_castSucc_iff.mpr hab) (Fin.castSucc_lt_castSucc_iff.mpr hbc)
      (by rw [← hp_cast, hac])
    rw [← hp_cast] at h1 h2 h3
    exact ⟨Fin.castSucc_lt_castSucc_iff.mp h1, Fin.castSucc_lt_castSucc_iff.mp h2,
      fun h ↦ h3 (congrArg Fin.castSucc h)⟩
  · have hopen := H.openWord
    rw [List.finRange_succ_last, List.filter_append, List.map_append, List.filter_map,
      List.map_map] at hopen
    dsimp only [Function.comp_def] at hopen
    have h1 : (List.finRange n).filter (fun i ↦ H.partner i.castSucc = i.castSucc) =
        (List.finRange n).filter (fun i ↦ p i = i) :=
      List.filter_congr fun i _ ↦ by simp [← hp_cast i]
    rw [h1] at hopen; change List.map (fun i : Fin n ↦ col i.castSucc) _ = w₀
    simpa [hfix] using hopen
private lemma exists_snocDown_of_partner_last_ne {n : ℕ} {col : Fin (n + 1) → α} {w : List α}
    (H : ColoredHalfDiagram col w) (hne : H.partner (Fin.last n) ≠ Fin.last n) :
    ∃ B : ColoredHalfDiagram (Fin.init col) (w ++ [col (Fin.last n)]), snocDown B = H := by
  set j : Fin n := (H.partner (Fin.last n)).castPred hne
  have hj_cast : j.castSucc = H.partner (Fin.last n) := Fin.castSucc_castPred _ hne
  have hj_partner : H.partner j.castSucc = Fin.last n := by rw [hj_cast, H.partner_partner]
  have hne_i : ∀ i : Fin n, i ≠ j → H.partner i.castSucc ≠ Fin.last n := fun i hi h ↦
    hi (Fin.castSucc_injective n (by rw [hj_cast, ← h, H.partner_partner]))
  let p : Fin n → Fin n :=
    fun i ↦ if hi : i = j then j else (H.partner i.castSucc).castPred (hne_i i hi)
  have hp_j : p j = j := dite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hp_ne : ∀ i : Fin n, i ≠ j → (p i).castSucc = H.partner i.castSucc := fun i hi ↦ by
    simp only [p, hi, ↓reduceDIte, Fin.castSucc_castPred]
  have hp_invol : Function.Involutive p := fun i ↦ by
    by_cases hi : i = j; · subst hi; simp [hp_j]
    have hpi : p i ≠ j := fun h ↦
      Fin.castSucc_ne_last i (H.partner_injective (by rw [← hp_ne i hi, h, hj_cast]))
    exact Fin.castSucc_injective n (by rw [hp_ne _ hpi, hp_ne i hi, H.partner_partner])
  have hp_nc : ∀ a b c : Fin n, a < b → b < c → p a = c → a < p b ∧ p b < c ∧ p b ≠ b := by
    intro a b c hab hbc hac
    have ha : a ≠ j := fun h ↦ by subst h; rw [hp_j] at hac; exact ne_of_lt (hab.trans hbc) hac
    have hb : b ≠ j := fun h ↦ by
      subst h; have := (H.noncrossing a.castSucc j.castSucc c.castSucc
        (Fin.castSucc_lt_castSucc_iff.mpr hab) (Fin.castSucc_lt_castSucc_iff.mpr hbc)
        (by rw [← hp_ne a ha, hac])).2.1
      rw [hj_partner] at this; exact not_lt.mpr (Fin.le_last _) this
    obtain ⟨h1, h2, h3⟩ := H.noncrossing a.castSucc b.castSucc c.castSucc
      (Fin.castSucc_lt_castSucc_iff.mpr hab) (Fin.castSucc_lt_castSucc_iff.mpr hbc)
      (by rw [← hp_ne a ha, hac])
    rw [← hp_ne b hb] at h1 h2 h3
    exact ⟨Fin.castSucc_lt_castSucc_iff.mp h1, Fin.castSucc_lt_castSucc_iff.mp h2,
      fun h ↦ h3 (congrArg Fin.castSucc h)⟩
  have hp_col : ∀ i : Fin n, Fin.init col (p i) = Fin.init col i := fun i ↦ by
    by_cases hi : i = j; · subst hi; simp [hp_j]
    simpa [Fin.init, ← hp_ne i hi] using H.color_partner i.castSucc
  have hopen_eq : (List.finRange n).filter (fun i ↦ p i = i) =
      ((List.finRange n).filter fun i ↦ H.partner i.castSucc = i.castSucc) ++ [j] := by
    apply List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ h1 h2 ↦ (lt_asymm h1 h2).elim)
      ((List.pairwise_lt_finRange n).filter _)
    · refine List.pairwise_append.mpr ⟨(List.pairwise_lt_finRange n).filter _,
        List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
      simp only [List.mem_singleton] at hy; subst hy
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
      by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
      · rw [hj_partner] at hx; exact Fin.castSucc_ne_last j hx.symm
      · exact (H.noncrossing j.castSucc x.castSucc (Fin.last n)
          (Fin.castSucc_lt_castSucc_iff.mpr hlt) (Fin.castSucc_lt_last x) hj_partner).2.2 hx
    · rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _)
        (((List.nodup_finRange n).filter _).append (List.nodup_singleton j) (fun x hx hxj ↦ by
          simp only [List.mem_singleton] at hxj; subst hxj
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
          rw [hj_partner] at hx; exact Fin.castSucc_ne_last j hx.symm))]
      intro i; simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        List.mem_append, List.mem_singleton]
      by_cases hi : i = j; · subst hi; simp [hp_j]
      simp [hi, ← hp_ne i hi]
  have hp_word : ((List.finRange n).filter fun i ↦ p i = i).map (Fin.init col) =
      w ++ [col (Fin.last n)] := by
    rw [hopen_eq, List.map_append, List.map_singleton, show Fin.init col j = col (Fin.last n) by
      simpa [Fin.init, ← hj_cast] using H.color_partner (Fin.last n)]
    congr 1; have hw := H.openWord
    rw [List.finRange_succ_last, List.filter_append, List.map_append] at hw
    have hlast : [Fin.last n].filter (fun x ↦ H.partner x = x) = [] := by simp [hne]
    rw [hlast, List.map_nil, List.append_nil, List.filter_map, List.map_map] at hw; exact hw
  let B : ColoredHalfDiagram (Fin.init col) (w ++ [col (Fin.last n)]) :=
    ⟨p, hp_invol, hp_nc, hp_col, hp_word⟩
  have hBlast : B.lastOpen = j := by unfold lastOpen; simp [B.openList_def.trans hopen_eq]
  refine ⟨B, ColoredHalfDiagram.ext (funext fun x ↦
    Fin.lastCases (by simp [hBlast, hj_cast]) (fun i ↦ ?_) x)⟩
  by_cases hi : i = j; · subst hi; rw [← hBlast, snocDown_partner_lastOpen, hBlast, hj_partner]
  rw [snocDown_partner_castSucc_of_ne B (hBlast ▸ hi)]; exact hp_ne i hi

/-- Equivalence decomposing `ColoredHalfDiagram col (w₀ ++ [col (Fin.last n)])` into `snocUp` and
`snocDown` diagrams. -/
noncomputable def snocEquivAppend {n : ℕ} (col : Fin (n + 1) → α) (w₀ : List α) :
    ColoredHalfDiagram col (w₀ ++ [col (Fin.last n)]) ≃
      ColoredHalfDiagram (Fin.init col) w₀ ⊕
        ColoredHalfDiagram (Fin.init col) ((w₀ ++ [col (Fin.last n)]) ++ [col (Fin.last n)]) := by
  classical
  refine (Equiv.ofBijective (Sum.elim snocUp snocDown) ⟨?_, fun H ↦ ?_⟩).symm
  · rintro (H₁ | B₁) (H₂ | B₂) h
    · exact congrArg Sum.inl (snocUp_injective h)
    · have hp : Fin.last n = B₂.lastOpen.castSucc := by
        simpa using congrArg (fun H ↦ H.partner (Fin.last n)) h
      exact (Fin.castSucc_ne_last _ hp.symm).elim
    · have hp : B₁.lastOpen.castSucc = Fin.last n := by
        simpa using congrArg (fun H ↦ H.partner (Fin.last n)) h
      exact (Fin.castSucc_ne_last _ hp).elim
    · exact congrArg Sum.inr (snocDown_injective h)
  · by_cases hfix : H.partner (Fin.last n) = Fin.last n
    · obtain ⟨H₀, rfl⟩ := exists_snocUp_of_partner_last_eq H hfix; exact ⟨Sum.inl H₀, rfl⟩
    · obtain ⟨B, rfl⟩ := exists_snocDown_of_partner_last_ne H hfix; exact ⟨Sum.inr B, rfl⟩

/-- Equivalence identifying `ColoredHalfDiagram col w` with `snocDown` diagrams when `w` does not
end with `col (Fin.last n)`. -/
noncomputable def snocEquivZero {n : ℕ} (col : Fin (n + 1) → α) {w : List α}
    (h0 : coloredTrailingRun (col (Fin.last n)) w = 0) :
    ColoredHalfDiagram col w ≃ ColoredHalfDiagram (Fin.init col) (w ++ [col (Fin.last n)]) :=
  (Equiv.ofBijective snocDown ⟨snocDown_injective, fun H ↦ exists_snocDown_of_partner_last_ne H
    (fun hfix ↦ by
      have hw := H.openWord; rw [List.finRange_succ_last, List.filter_append, List.map_append] at hw
      simp [hfix] at hw; exact (coloredTrailingRun_eq_zero_iff _ _).mp h0 _ hw.symm)⟩).symm
private lemma capAt_idx_lt (c : α) (w₀ : List α) (j : Fin (coloredTrailingRun c (w₀ ++ [c]))) :
    w₀.length + 1 - coloredTrailingRun c (w₀ ++ [c]) + j.1 + 1 < ((w₀ ++ [c]) ++ [c]).length := by
  have hk := coloredTrailingRun_le_length c (w₀ ++ [c])
  simp only [List.length_append, List.length_singleton] at hk ⊢; omega
private lemma capAt_getElem_eq (c : α) (w₀ : List α) (i : ℕ) (hi : i < ((w₀ ++ [c]) ++ [c]).length)
    (hge : w₀.length + 1 - coloredTrailingRun c (w₀ ++ [c]) ≤ i) : ((w₀ ++ [c]) ++ [c])[i]'hi =
      c := by
  apply getElem_of_trailingRun c ((w₀ ++ [c]) ++ [c]) i hi
  rw [coloredTrailingRun_append_singleton]; simp only [↓reduceIte, List.length_append,
    List.length_singleton]; omega
private lemma capAt_word_eq (c : α) (w₀ : List α) (j : Fin (coloredTrailingRun c (w₀ ++ [c]))) :
    ((w₀ ++ [c]) ++ [c]).take (w₀.length + 1 - coloredTrailingRun c (w₀ ++ [c]) + j.1) ++
      ((w₀ ++ [c]) ++ [c]).drop (w₀.length + 1 - coloredTrailingRun c (w₀ ++ [c]) + j.1 + 2) =
        w₀ := by
  have hk0 := coloredTrailingRun_le_length c w₀
  have htr1 : coloredTrailingRun c (w₀ ++ [c]) = coloredTrailingRun c w₀ + 1 := by simp
  set b := w₀.length + 1 - coloredTrailingRun c (w₀ ++ [c]) + j.1
  have hlen : (((w₀ ++ [c]) ++ [c]).take b ++ ((w₀ ++ [c]) ++ [c]).drop (b + 2)).length =
    w₀.length := by
    rw [List.length_append, List.length_take, List.length_drop, List.length_append,
      List.length_append]; simp only [List.length_singleton]; omega
  apply List.ext_getElem hlen; intro i _ hi2
  have htake : (((w₀ ++ [c]) ++ [c]).take b).length = b := by
    rw [List.length_take, List.length_append,
      List.length_append]; simp only [List.length_singleton]; omega
  by_cases hi : i < b
  · rw [List.getElem_append_left (by omega), List.getElem_take,
      List.getElem_append_left (by simp; omega), List.getElem_append_left hi2]
  · rw [List.getElem_append_right (by omega), List.getElem_drop]
    simp only [show b + 2 + (i - (((w₀ ++ [c]) ++ [c]).take b).length) = i + 2 by omega]
    have h2 := getElem_of_trailingRun c (w₀ ++ [c]) i (by simp; omega)
      (by rw [List.length_append, List.length_singleton]; omega)
    rw [List.getElem_append_left hi2] at h2
    rw [capAt_getElem_eq c w₀ (i + 2) (by simp; omega) (by omega), h2]

/-- Cap the `j`-th adjacent pair of trailing `c`-colored open strands in `B`, producing a colored
half-diagram with open word `w₀`. -/
def capAt {n : ℕ} {col : Fin n → α} {w₀ : List α} {c : α}
    (B : ColoredHalfDiagram col ((w₀ ++ [c]) ++ [c]))
    (j : Fin (coloredTrailingRun c (w₀ ++ [c]))) : ColoredHalfDiagram col w₀ :=
  capAt_word_eq c w₀ j ▸
    B.capAdjacent (w₀.length + 1 - coloredTrailingRun c (w₀ ++ [c]) + j.1) (capAt_idx_lt c w₀ j)
      (by rw [capAt_getElem_eq c w₀ _ _ (by omega), capAt_getElem_eq c w₀ _ _ (by omega)])
private lemma toFinpartition_capAt {n : ℕ} {col : Fin n → α} {w₀ : List α} {c : α}
    (B : ColoredHalfDiagram col ((w₀ ++ [c]) ++ [c])) (j : Fin (coloredTrailingRun c (w₀ ++ [c]))) :
    (B.capAt j).toFinpartition = B.toFinpartition ⊔ pairPartition (univ : Finset (Fin n))
      (B.openList[w₀.length + 1 - coloredTrailingRun c (w₀ ++ [c]) + j.1]'(by
        rw [B.openList_length]; have := capAt_idx_lt c w₀ j; omega))
      (B.openList[w₀.length + 1 - coloredTrailingRun c (w₀ ++ [c]) + j.1 + 1]'(by
        rw [B.openList_length]; exact capAt_idx_lt c w₀ j)) (subset_univ _) := by
  unfold capAt; rw [toFinpartition_eqRec, ColoredHalfDiagram.toFinpartition_capAdjacent]
end DiagramOps
end ColoredHalfDiagram

/-- The number of colored half-diagrams on `col : Fin n → α` with open word `w` equals
`coloredWalkCount col w`. -/
theorem card_coloredHalfDiagram_eq_coloredWalkCount {α : Type*} [DecidableEq α] :
    ∀ {n : ℕ} (col : Fin n → α) (w : List α),
      Fintype.card (ColoredHalfDiagram col w) = coloredWalkCount col w
  | 0, col, w => by
    rw [coloredWalkCount_zero]; by_cases hw : w = []
    · subst hw; simp only [↓reduceIte]
      have : Unique (ColoredHalfDiagram col []) :=
        ⟨⟨⟨Fin.elim0, fun i ↦ i.elim0, fun a ↦ a.elim0, fun i ↦ i.elim0, rfl⟩⟩,
          fun H ↦ ColoredHalfDiagram.ext (funext fun i ↦ i.elim0)⟩
      exact Fintype.card_unique
    · simp only [hw, ↓reduceIte]
      have : IsEmpty (ColoredHalfDiagram col w) := ⟨fun H ↦ hw (by simpa using H.openWord.symm)⟩
      exact Fintype.card_eq_zero
  | n + 1, col, w => by
    by_cases h0 : coloredTrailingRun (col (Fin.last n)) w = 0
    · rw [Fintype.card_congr (ColoredHalfDiagram.snocEquivZero col h0),
        card_coloredHalfDiagram_eq_coloredWalkCount,
          coloredWalkCount_succ_of_trailingRun_eq_zero col h0]
    · obtain ⟨w₀, rfl⟩ := (coloredTrailingRun_pos_iff _ _).mp (Nat.pos_of_ne_zero h0)
      rw [Fintype.card_congr (ColoredHalfDiagram.snocEquivAppend col w₀), Fintype.card_sum,
        card_coloredHalfDiagram_eq_coloredWalkCount, card_coloredHalfDiagram_eq_coloredWalkCount,
        coloredWalkCount_succ_append]

/-! ### Section 4: Chebyshev Evaluation and Telescoping -/

/-- Evaluation of the `r`-th Chebyshev polynomial `meanderChebyshev R r` at `x : R`. -/
noncomputable def chebEval (R : Type*) [CommRing R] (x : R) (r : ℕ) : R :=
  (meanderChebyshev R r).eval x
theorem chebEval_def (R : Type*) [CommRing R] (x : R) (r : ℕ) :
    chebEval R x r = (meanderChebyshev R r).eval x := by unfold chebEval; rfl
@[simp] theorem chebEval_zero (R : Type*) [CommRing R] (x : R) : chebEval R x 0 = 1 := by
  simp [chebEval_def, meanderChebyshev_zero]
@[simp] theorem chebEval_one (R : Type*) [CommRing R] (x : R) : chebEval R x 1 = x := by
  simp [chebEval_def, meanderChebyshev_one]
theorem chebEval_add_two (R : Type*) [CommRing R] (x : R) (r : ℕ) :
    chebEval R x (r + 2) = x * chebEval R x (r + 1) - chebEval R x r := by
  simp [chebEval_def, meanderChebyshev_add_two]
theorem chebEval_polynomial_X (R : Type*) [CommRing R] :
    ∀ r : ℕ, chebEval R[X] Polynomial.X r = meanderChebyshev R r
  | 0 => by simp [meanderChebyshev_zero]
  | 1 => by simp [meanderChebyshev_one]
  | r + 2 => by
    rw [chebEval_add_two, chebEval_polynomial_X R (r + 1), chebEval_polynomial_X R r,
      meanderChebyshev_add_two]
private lemma cheb_telescope {R : Type*} [CommRing R] (x : R) : ∀ {k : ℕ}, 1 ≤ k → ∀ s : Fin k,
    (∑ j : Fin k, (-1 : R) ^ (k - 1 - j.1) * chebEval R x j.1 *
      (if j.1 = s.1 then x else if j.1 + 1 = s.1 ∨ s.1 + 1 = j.1 then (1 : R) else 0)) =
      if s.1 = k - 1 then chebEval R x k else 0
  | 0, hk, _ => by omega
  | 1, _, s => by have hs : s = 0 := Subsingleton.elim s 0; subst hs; simp
  | k + 2, _, s => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have hsub0 : k + 2 - 1 = k + 1 := by omega
    by_cases hsl : s.1 = k + 1
    · have h1 : (∑ j : Fin (k + 1), (-1 : R) ^ (k + 2 - 1 - j.1) * chebEval R x j.1 *
          (if j.1 = s.1 then x else if j.1 + 1 = s.1 ∨ s.1 + 1 = j.1 then 1 else 0)) =
          -chebEval R x k := by
        rw [Finset.sum_eq_single (Fin.last k) (fun j _ hne ↦ by
            have hj : j.1 < k :=
              lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h ↦ hne (Fin.ext h))
            simp [show j.1 ≠ s.1 by omega, show ¬(j.1 + 1 = s.1 ∨ s.1 + 1 = j.1) by omega])
          (fun h ↦ (h (mem_univ _)).elim)]
        simp [hsl]
      rw [h1, hsub0, Nat.sub_self, pow_zero, one_mul, chebEval_add_two]
      simp only [hsl, ↓reduceIte]; ring
    · have hsub : (∑ j : Fin (k + 1), (-1 : R) ^ (k + 2 - 1 - j.1) * chebEval R x j.1 *
          (if j.1 = s.1 then x else if j.1 + 1 = s.1 ∨ s.1 + 1 = j.1 then 1 else 0)) =
          (-1 : R) * (if s.1 = k then chebEval R x (k + 1) else 0) := by
        have ih := cheb_telescope x (by omega : 1 ≤ k + 1) ⟨s.1, by omega⟩
        simp only [Nat.add_sub_cancel] at ih; rw [← ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show k + 2 - 1 - j.1 = (k - j.1) + 1 by omega, pow_succ']; ring
      rw [hsub, hsub0, Nat.sub_self, pow_zero, one_mul]
      simp only [hsl, ↓reduceIte, show k + 1 ≠ s.1 by omega, show k + 1 + 1 ≠ s.1 by omega,
        false_or]
      by_cases hsk : s.1 = k <;> simp [hsk]

/-! ### Section 5: Planar Block-Matrix Identities -/

section BlockIdentities
private lemma sameBlock_embedPart_sup_last_cast {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (u i j : Fin n) : (embedPart P ⊔ pairPartition (univ : Finset (Fin (n + 1))) u.castSucc
      (Fin.last n) (subset_univ _)).SameBlock i.castSucc j.castSucc ↔ P.SameBlock i j := by
  rw [sameBlock_sup_pairPartition_iff, sameBlock_embedPart_castSucc]
  exact ⟨fun h ↦ h.elim id fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ (not_sameBlock_embedPart_last P j h2).elim)
    (fun ⟨h1, _⟩ ↦ (not_sameBlock_embedPart_last P i h1).elim), Or.inl⟩
private lemma sameBlock_embedPart_sup_last_right {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (u i : Fin n) : (embedPart P ⊔ pairPartition (univ : Finset (Fin (n + 1))) u.castSucc
      (Fin.last n) (subset_univ _)).SameBlock i.castSucc (Fin.last n) ↔ P.SameBlock i u := by
  rw [sameBlock_sup_pairPartition_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ (not_sameBlock_embedPart_last P i h).elim) fun h ↦
    h.elim (fun ⟨h1, _⟩ ↦ (sameBlock_embedPart_castSucc P i u).mp h1)
      (fun ⟨h1, _⟩ ↦ (not_sameBlock_embedPart_last P i h1).elim),
    fun h ↦ Or.inr (Or.inl ⟨(sameBlock_embedPart_castSucc P i u).mpr h,
      (embedPart P).sameBlock_refl (mem_univ _)⟩)⟩
private lemma card_parts_embedPart_sup_last {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (u : Fin n) : #(embedPart P ⊔ pairPartition (univ : Finset (Fin (n + 1))) u.castSucc
      (Fin.last n) (subset_univ _)).parts = #P.parts := by
  have h := card_parts_sup_pairPartition_add_one (P := embedPart P) (x := u.castSucc)
    (y := Fin.last n) (subset_univ _) (not_sameBlock_embedPart_last P u)
  rw [card_parts_embedPart] at h; omega
private lemma sameBlock_embedPart_sup_two_last_cast {n : ℕ}
    (P : Finpartition (univ : Finset (Fin n))) (u v i j : Fin n) :
    ((embedPart P ⊔ pairPartition (univ : Finset (Fin (n + 1))) u.castSucc (Fin.last n)
        (subset_univ _)) ⊔ pairPartition (univ : Finset (Fin (n + 1))) v.castSucc (Fin.last n)
        (subset_univ _)).SameBlock i.castSucc j.castSucc ↔
      (P ⊔ pairPartition (univ : Finset (Fin n)) u v (subset_univ _)).SameBlock i j := by
  set Q := embedPart P ⊔ pairPartition (univ : Finset (Fin (n + 1))) u.castSucc (Fin.last n)
    (subset_univ _)
  rw [sameBlock_sup_pairPartition_iff Q (subset_univ _) i.castSucc j.castSucc]; dsimp only [Q]
  rw [sameBlock_embedPart_sup_last_cast P u i j, sameBlock_embedPart_sup_last_cast P u i v,
    sameBlock_embedPart_sup_last_cast P u j v, sameBlock_embedPart_sup_last_right P u i,
    sameBlock_embedPart_sup_last_right P u j, sameBlock_sup_pairPartition_iff P (subset_univ _) i j]
  tauto
private lemma card_parts_embedPart_sup_two_last {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (u v : Fin n) : #((embedPart P ⊔ pairPartition (univ : Finset (Fin (n + 1))) u.castSucc
        (Fin.last n) (subset_univ _)) ⊔ pairPartition (univ : Finset (Fin (n + 1))) v.castSucc
        (Fin.last n) (subset_univ _)).parts =
      #(P ⊔ pairPartition (univ : Finset (Fin n)) u v (subset_univ _)).parts := by
  set Q := embedPart P ⊔ pairPartition (univ : Finset (Fin (n + 1))) u.castSucc (Fin.last n)
    (subset_univ _)
  have hQcard : #Q.parts = #P.parts := card_parts_embedPart_sup_last P u
  by_cases huv : P.SameBlock u v
  · rw [sup_pairPartition_eq_left.mpr ((sameBlock_embedPart_sup_last_right P u v).mpr huv.symm),
      sup_pairPartition_eq_left.mpr huv, hQcard]
  have hQv : ¬Q.SameBlock v.castSucc (Fin.last n) := fun h ↦
    huv ((sameBlock_embedPart_sup_last_right P u v).mp h).symm
  have h1 := card_parts_sup_pairPartition_add_one (P := Q) (subset_univ _) hQv
  have h2 := card_parts_sup_pairPartition_add_one (P := P) (subset_univ _) huv; omega

section EndMatchHelpers
variable {α : Type*} [DecidableEq α]
private lemma open_f {n : ℕ} {col : Fin n → α} {w₁ w₂ : List α} (H₁ : ColoredHalfDiagram col w₁)
    (H₂ : ColoredHalfDiagram col w₂) {i : Fin n} (hi : H₁.partner i = i) :
    H₁.IsOpenEndpoint H₂ (i, false) := (H₁.isOpenEndpoint_false H₂ i).mpr hi
private lemma open_t {n : ℕ} {col : Fin n → α} {w₁ w₂ : List α} (H₁ : ColoredHalfDiagram col w₁)
    (H₂ : ColoredHalfDiagram col w₂) {i : Fin n} (hi : H₂.partner i = i) :
    H₁.IsOpenEndpoint H₂ (i, true) := (H₁.isOpenEndpoint_true H₂ i).mpr hi
private lemma snocDown_open_iff {n : ℕ} {col : Fin (n + 1) → α} {w : List α}
    (B : ColoredHalfDiagram (Fin.init col) (w ++ [col (Fin.last n)])) (a : Fin (n + 1)) :
    B.snocDown.partner a = a ↔ ∃ i ∈ B.openList.toFinset.erase B.lastOpen, a = i.castSucc := by
  by_cases ha : a = Fin.last n; · subst ha; simp [Ne.symm (Fin.castSucc_ne_last _)]
  obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last ha
  simp only [Fin.castSucc_inj, mem_erase, List.mem_toFinset, B.mem_openList_iff]
  by_cases hi : i = B.lastOpen
  · subst hi; rw [ColoredHalfDiagram.snocDown_partner_lastOpen]
    exact ⟨fun h ↦ (Fin.castSucc_ne_last _ h.symm).elim, fun ⟨_, ⟨hne, _⟩, h⟩ ↦ (hne h.symm).elim⟩
  rw [ColoredHalfDiagram.snocDown_partner_castSucc_of_ne B hi]
  exact ⟨fun h ↦ ⟨i, ⟨hi, Fin.castSucc_injective n h⟩, rfl⟩,
    fun ⟨_, ⟨_, h⟩, hEq⟩ ↦ congrArg Fin.castSucc (hEq ▸ h)⟩
private lemma exists_self_match_lastOpen {n : ℕ} {col : Fin n → α} {w : List α} {c : α}
    (B₁ B₂ : ColoredHalfDiagram col (w ++ [c]))
    (hSub : ∀ a ∈ B₁.openList.toFinset.erase B₁.lastOpen,
      ∀ b ∈ B₁.openList.toFinset.erase B₁.lastOpen,
        (B₁.toFinpartition ⊔ B₂.toFinpartition).SameBlock a b → a = b)
    (hNotFull : ¬∀ i j : Fin n, B₁.partner i = i → B₁.partner j = j →
      (B₁.toFinpartition ⊔ B₂.toFinpartition).SameBlock i j → i = j) :
    ∃ a ∈ B₁.openList.toFinset.erase B₁.lastOpen,
      (B₁.toFinpartition ⊔ B₂.toFinpartition).SameBlock a B₁.lastOpen ∧
        B₁.endMatch B₂ (B₁.lastOpen, false) = (a, false) := by
  set P := B₁.toFinpartition ⊔ B₂.toFinpartition; set j₁ := B₁.lastOpen
  set S₁ := B₁.openList.toFinset.erase j₁
  have hS₁ : ∀ i, i ∈ S₁ ↔ i ≠ j₁ ∧ B₁.partner i = i := fun i ↦ by simp [S₁, B₁.mem_openList_iff]
  push Not at hNotFull; obtain ⟨u, v, hu, hv, huv, hne⟩ := hNotFull
  obtain ⟨a, haS₁, haj⟩ : ∃ a ∈ S₁, P.SameBlock a j₁ := by
    by_cases hu1 : u = j₁
    · exact ⟨v, (hS₁ v).mpr ⟨fun h ↦ hne (hu1.trans h.symm), hv⟩,
        huv.symm.trans (hu1 ▸ P.sameBlock_refl (mem_univ _))⟩
    by_cases hv1 : v = j₁
    · exact ⟨u, (hS₁ u).mpr ⟨hu1, hu⟩, huv.trans (hv1 ▸ P.sameBlock_refl (mem_univ _))⟩
    exact (hne (hSub u ((hS₁ u).mpr ⟨hu1, hu⟩) v ((hS₁ v).mpr ⟨hv1, hv⟩) huv)).elim
  exact ⟨a, haS₁, haj, B₁.endMatch_of_sameBlock_ne B₂ (open_f B₁ B₂ B₁.partner_lastOpen)
    (open_f B₁ B₂ ((hS₁ a).mp haS₁).2) haj.symm
    (fun h ↦ ((hS₁ a).mp haS₁).1 (congrArg Prod.fst h).symm)⟩
private lemma endMatch_lastOpen_of_noSelf {n : ℕ} {col : Fin n → α} {w : List α} {c : α}
    (B₁ B₂ : ColoredHalfDiagram col (w ++ [c]))
    (hFull : ∀ i j : Fin n, B₁.partner i = i → B₁.partner j = j →
      (B₁.toFinpartition ⊔ B₂.toFinpartition).SameBlock i j → i = j) :
    (∀ b : Fin n, B₂.partner b = b → (B₁.endMatch B₂ (b, true)).2 = false) ∧
      B₁.endMatch B₂ (B₁.lastOpen, false) = (B₂.lastOpen, true) := by
  have h12 : ∀ i, B₁.partner i = i → (B₁.endMatch B₂ (i, false)).2 = true := fun i hi ↦ by
    rcases heq : B₁.endMatch B₂ (i, false) with ⟨v, fl⟩
    have hop := heq ▸ B₁.endMatch_isOpenEndpoint B₂ (open_f B₁ B₂ hi); cases fl
    · exact (B₁.endMatch_ne_self B₂ (open_f B₁ B₂ hi) (by rw [heq, hFull i v hi
        ((B₁.isOpenEndpoint_false B₂ v).mp hop)
        (B₁.sameBlock_of_endMatch B₂ (open_f B₁ B₂ hi) heq)])).elim
    · rfl
  have h21 : ∀ b, B₂.partner b = b → (B₁.endMatch B₂ (b, true)).2 = false := by
    have hinj : Set.InjOn (fun i ↦ (B₁.endMatch B₂ (i, false)).1)
        (B₁.openList.toFinset : Set (Fin n)) := fun a ha b hb hab ↦ by
      have ha' := B₁.mem_openList_iff.mp (List.mem_toFinset.mp ha)
      have hb' := B₁.mem_openList_iff.mp (List.mem_toFinset.mp hb)
      have hinv := congrArg (B₁.endMatch B₂) (Prod.ext hab ((h12 a ha').trans (h12 b hb').symm))
      rw [B₁.endMatch_endMatch B₂ (open_f B₁ B₂ ha'),
        B₁.endMatch_endMatch B₂ (open_f B₁ B₂ hb')] at hinv; exact congrArg Prod.fst hinv
    have himg : B₁.openList.toFinset.image (fun i ↦ (B₁.endMatch B₂ (i, false)).1) =
        B₂.openList.toFinset := eq_of_subset_of_card_le (fun z hz ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      have ha' := B₁.mem_openList_iff.mp (List.mem_toFinset.mp ha); have ht := h12 a ha'
      have hop := B₁.endMatch_isOpenEndpoint B₂ (open_f B₁ B₂ ha')
      rcases hae : B₁.endMatch B₂ (a, false) with ⟨z',
        fl'⟩; rw [hae] at ht hop; dsimp at ht; subst ht
      exact List.mem_toFinset.mpr (B₂.mem_openList_iff.mpr ((B₁.isOpenEndpoint_true B₂ z').mp hop)))
      (by rw [card_image_of_injOn hinj, List.toFinset_card_of_nodup B₁.openList_nodup,
        List.toFinset_card_of_nodup B₂.openList_nodup, B₁.openList_length, B₂.openList_length])
    intro b hb
    obtain ⟨a, ha, ha_eq⟩ :=
      mem_image.mp (himg.symm ▸ List.mem_toFinset.mpr (B₂.mem_openList_iff.mpr hb))
    have ha' := B₁.mem_openList_iff.mp (List.mem_toFinset.mp ha)
    have hinv := B₁.endMatch_endMatch B₂ (open_f B₁ B₂ ha')
    rw [show B₁.endMatch B₂ (a, false) = (b, true) from Prod.ext ha_eq (h12 a ha')] at hinv
    simp [hinv]
  refine ⟨h21, ?_⟩
  have ht := h12 B₁.lastOpen B₁.partner_lastOpen
  rcases heq : B₁.endMatch B₂ (B₁.lastOpen, false) with ⟨v, fl⟩
  have hop := B₁.endMatch_isOpenEndpoint B₂ (open_f B₁ B₂ B₁.partner_lastOpen)
  rw [heq] at ht hop; dsimp at ht; subst ht; by_contra hne
  have hv_lt : v < B₂.lastOpen := lt_of_le_of_ne
    (B₂.le_lastOpen_of_partner_eq ((B₁.isOpenEndpoint_true B₂ v).mp hop)) (fun h ↦ hne (by rw [h]))
  have hf2 := h21 B₂.lastOpen B₂.partner_lastOpen
  rcases he2 : B₁.endMatch B₂ (B₂.lastOpen, true) with ⟨u, fl2⟩
  have hop2 := B₁.endMatch_isOpenEndpoint B₂ (open_t B₁ B₂ B₂.partner_lastOpen)
  rw [he2] at hf2 hop2; dsimp at hf2; subst hf2
  have hinv2 := B₁.endMatch_endMatch B₂ (open_t B₁ B₂ B₂.partner_lastOpen); rw [he2] at hinv2
  have hu_lt : u < B₁.lastOpen := lt_of_le_of_ne
    (B₁.le_lastOpen_of_partner_eq ((B₁.isOpenEndpoint_false B₂ u).mp hop2)) (fun h ↦ by
      subst h; rw [heq] at hinv2; exact ne_of_lt hv_lt (congrArg Prod.fst hinv2))
  exact B₁.endMatch_noncrossing B₂ hop2 (open_f B₁ B₂ B₁.partner_lastOpen)
    (open_t B₁ B₂ B₂.partner_lastOpen) hop
    (by simp only [ColoredHalfDiagram.boundaryIdx_false]; exact hu_lt)
    (by simp only [ColoredHalfDiagram.boundaryIdx_false,
      ColoredHalfDiagram.boundaryIdx_true]; omega)
    (by simp only [ColoredHalfDiagram.boundaryIdx_true]; omega) hinv2 heq
end EndMatchHelpers

section RingIdentities
variable {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]

private lemma coloredCellInner_snocUp_snocUp {n : ℕ} {col : Fin (n + 1) → α} {w₀ : List α} (x : R)
    (A₁ A₂ : ColoredHalfDiagram (Fin.init col) w₀) :
    coloredCellInner x A₁.snocUp A₂.snocUp = coloredCellInner x A₁ A₂ := by
  rw [coloredCellInner_def, coloredCellInner_def, ColoredHalfDiagram.toFinpartition_snocUp,
    ColoredHalfDiagram.toFinpartition_snocUp, ← embedPart_sup, card_parts_embedPart]
  simp only [List.length_append, List.length_singleton, Nat.add_sub_add_right]
  congr 1; rw [eq_iff_iff]
  refine ⟨fun h i j hi hj hsb ↦ Fin.castSucc_injective n (h i.castSucc j.castSucc (by simp [hi])
      (by simp [hj]) ((sameBlock_embedPart_castSucc _ i j).mpr hsb)), fun h a b ha hb hsb ↦ ?_⟩
  rcases (sameBlock_embedPart_iff _ a b).mp hsb with ⟨rfl, rfl⟩ | ⟨i, j, rfl, rfl, hij⟩
  · rfl
  · exact congrArg Fin.castSucc (h i j (Fin.castSucc_injective n (by simpa using ha))
      (Fin.castSucc_injective n (by simpa using hb)) hij)
private lemma coloredCellInner_snocDown_snocDown_eq {n : ℕ} {col : Fin (n + 1) → α} {w : List α}
    (x : R) (B₁ B₂ : ColoredHalfDiagram (Fin.init col) (w ++ [col (Fin.last n)])) :
    let P := B₁.toFinpartition ⊔ B₂.toFinpartition
    let Q := P ⊔ pairPartition (univ : Finset (Fin n)) B₁.lastOpen B₂.lastOpen (subset_univ _)
    let S₁ := B₁.openList.toFinset.erase B₁.lastOpen
    coloredCellInner x B₁.snocDown B₂.snocDown =
      if ∀ i ∈ S₁, ∀ j ∈ S₁, Q.SameBlock i j → i = j then x ^ (#Q.parts - w.length) else 0 := by
  intro P Q S₁
  rw [coloredCellInner_def, ColoredHalfDiagram.toFinpartition_snocDown,
    ColoredHalfDiagram.toFinpartition_snocDown]
  have hsup : (embedPart B₁.toFinpartition ⊔
      pairPartition univ B₁.lastOpen.castSucc (Fin.last n) (subset_univ _)) ⊔
    (embedPart B₂.toFinpartition ⊔
      pairPartition univ B₂.lastOpen.castSucc (Fin.last n) (subset_univ _)) =
    (embedPart P ⊔ pairPartition univ B₁.lastOpen.castSucc (Fin.last n) (subset_univ _)) ⊔
      pairPartition univ B₂.lastOpen.castSucc (Fin.last n) (subset_univ _) := by
    rw [embedPart_sup]; ac_rfl
  rw [hsup, card_parts_embedPart_sup_two_last]; congr 1; rw [eq_iff_iff]
  refine ⟨fun h i hi j hj hsb ↦ Fin.castSucc_injective n (h i.castSucc j.castSucc
      ((snocDown_open_iff B₁ _).mpr ⟨i, hi, rfl⟩) ((snocDown_open_iff B₁ _).mpr ⟨j, hj, rfl⟩)
      ((sameBlock_embedPart_sup_two_last_cast P _ _ i j).mpr hsb)), fun h a b ha hb hsb ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := (snocDown_open_iff B₁ a).mp ha
  obtain ⟨j, hj, rfl⟩ := (snocDown_open_iff B₁ b).mp hb
  exact congrArg Fin.castSucc
    (h i hi j hj ((sameBlock_embedPart_sup_two_last_cast P _ _ i j).mp hsb))

private lemma sum_cheb_of_adj_self_pair {n : ℕ} {col : Fin n → α} {w₀ : List α} {c : α} (x C : R)
    (B : ColoredHalfDiagram col ((w₀ ++ [c]) ++ [c])) {p : ℕ} (hp : p + 1 < B.openList.length)
    (hcol_p : col (B.openList[p]'(by omega)) = col (B.openList[p + 1]'hp))
    (f : Fin (coloredTrailingRun c (w₀ ++ [c])) → R)
    (hf : ∀ j : Fin (coloredTrailingRun c (w₀ ++ [c])), f j =
      C * (if w₀.length + 1 - coloredTrailingRun c (w₀ ++ [c]) + j.1 = p then x
        else if w₀.length + 1 - coloredTrailingRun c (w₀ ++ [c]) + j.1 + 1 = p ∨
            p + 1 = w₀.length + 1 - coloredTrailingRun c (w₀ ++ [c]) + j.1 then 1 else 0)) :
    let k := coloredTrailingRun c (w₀ ++ [c])
    (∑ j : Fin k, (-1 : R) ^ (k - 1 - j.1) * chebEval R x j.1 * f j) =
      if p = w₀.length then chebEval R x k * C else 0 := by
  intro k
  have hk_pos : 1 ≤ k := by rw [show k = coloredTrailingRun c w₀ + 1 by simp [k]]; omega
  have hk_le : k ≤ w₀.length + 1 := by
    have := coloredTrailingRun_le_length c (w₀ ++ [c]); simp only [List.length_append,
      List.length_singleton] at this; exact this
  set base := w₀.length + 1 - k
  have hp_len : p + 1 < ((w₀ ++ [c]) ++ [c]).length := by rwa [← B.openList_length]
  have hp_not_pred : p + 1 ≠ base := fun hEq ↦ by
    have hne_c := getElem_before_trailingRun c (w₀ ++ [c])
      (by simp only [List.length_append, List.length_singleton]; omega)
    have hcol1 := B.col_openList_getElem (i := p) (by omega)
    have hcol2 := B.col_openList_getElem (i := p + 1) hp_len
    have htr2 : coloredTrailingRun c ((w₀ ++ [c]) ++ [c]) = k + 1 := by
      rw [coloredTrailingRun_append_singleton]; simp [k]
    have h2c : ((w₀ ++ [c]) ++ [c])[p + 1]'hp_len = c :=
      getElem_of_trailingRun c ((w₀ ++ [c]) ++ [c]) (p + 1) hp_len
        (by rw [htr2]; simp only [List.length_append, List.length_singleton]; omega)
    have h1w : ((w₀ ++ [c]) ++ [c])[p]'(by omega) = (w₀ ++ [c])[p]'(by simp; omega) :=
      List.getElem_append_left (by simp; omega)
    have hidx_eq : (w₀ ++ [c]).length - coloredTrailingRun c (w₀ ++ [c]) - 1 = p := by
      simp only [List.length_append, List.length_singleton]; omega
    exact hne_c (by simpa only [hidx_eq, ← h1w, ← hcol1, hcol_p, hcol2] using h2c)
  by_cases hbase : base ≤ p
  · let s : Fin k := ⟨p - base, by simp at hp_len; omega⟩
    calc (∑ j : Fin k, (-1 : R) ^ (k - 1 - j.1) * chebEval R x j.1 * f j)
        = C * ∑ j : Fin k, (-1 : R) ^ (k - 1 - j.1) * chebEval R x j.1 *
            (if j.1 = s.1 then x else if j.1 + 1 = s.1 ∨ s.1 + 1 = j.1 then 1 else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hf j]
          simp only [show (base + j.1 = p) ↔ (j.1 = s.1) by dsimp [s]; omega,
            show (base + j.1 + 1 = p ∨ p + 1 = base + j.1) ↔ (j.1 + 1 = s.1 ∨ s.1 + 1 = j.1) by
              dsimp [s]; omega]; ring
      _ = C * (if s.1 = k - 1 then chebEval R x k else 0) := by rw [cheb_telescope x hk_pos s]
      _ = if p = w₀.length then chebEval R x k * C else 0 := by
          simp only [show (s.1 = k - 1) ↔ (p = w₀.length) by dsimp [s]; omega]; split_ifs <;> ring
  · have hzero : ∀ j : Fin k, f j = 0 := fun j ↦ by
      rw [hf j]
      simp [show base + j.1 ≠ p by omega, show ¬(base + j.1 + 1 = p ∨ p + 1 = base + j.1) by omega]
    simp only [hzero, mul_zero, Finset.sum_const_zero, show p ≠ w₀.length by omega, ↓reduceIte]
private lemma card_parts_ge_openList {n : ℕ} {col : Fin n → α} {w : List α}
    (H : ColoredHalfDiagram col w) (P : Finpartition (univ : Finset (Fin n)))
    (hfull : ∀ i j : Fin n, H.partner i = i → H.partner j = j → P.SameBlock i j → i = j) :
    w.length ≤ #P.parts := by
  have := card_parts_ge_of_inj P H.openList.toFinset (fun a ha b hb hsb ↦ hfull a b
    (H.mem_openList_iff.mp (List.mem_toFinset.mp ha))
    (H.mem_openList_iff.mp (List.mem_toFinset.mp hb)) hsb)
  rwa [List.toFinset_card_of_nodup H.openList_nodup, H.openList_length] at this
private lemma coloredCellInner_snocDown_snocDown_of_trailingRun_eq_zero {n : ℕ}
    {col : Fin (n + 1) → α} {w : List α} (x : R) (h0 : coloredTrailingRun (col (Fin.last n)) w = 0)
    (B₁ B₂ : ColoredHalfDiagram (Fin.init col) (w ++ [col (Fin.last n)])) :
    coloredCellInner x B₁.snocDown B₂.snocDown = x * coloredCellInner x B₁ B₂ := by
  rw [coloredCellInner_snocDown_snocDown_eq x B₁ B₂, coloredCellInner_def]
  set P := B₁.toFinpartition ⊔ B₂.toFinpartition; set j₁ := B₁.lastOpen; set j₂ := B₂.lastOpen
  set S₁ := B₁.openList.toFinset.erase j₁
  have hS₁ : ∀ i, i ∈ S₁ ↔ i ≠ j₁ ∧ B₁.partner i = i := fun i ↦ by simp [S₁, B₁.mem_openList_iff]
  by_cases hfull : ∀ i j : Fin n, B₁.partner i = i → B₁.partner j = j → P.SameBlock i j → i = j
  · have hPjj : P.SameBlock j₁ j₂ := B₁.sameBlock_of_endMatch B₂
      (open_f B₁ B₂ B₁.partner_lastOpen) (endMatch_lastOpen_of_noSelf B₁ B₂ hfull).2
    have hcard_ge : w.length + 1 ≤ #P.parts := by simpa using card_parts_ge_openList B₁ P hfull
    rw [sup_pairPartition_eq_left.mpr hPjj, ite_eq_left_iff.mpr (fun h ↦ (h (fun i hi j hj hsb ↦
        hfull i j ((hS₁ i).mp hi).2 ((hS₁ j).mp hj).2 hsb)).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hfull).elim)]
    simp only [List.length_append, List.length_singleton, ← pow_succ']; congr 1; omega
  rw [ite_eq_right_iff.mpr (fun h ↦ (hfull h).elim), mul_zero,
    ite_eq_right_iff]; intro hsub; exfalso
  have hno_sub : ∀ a ∈ S₁, ∀ b ∈ S₁, P.SameBlock a b → a = b := fun a ha b hb hsb ↦
    hsub a ha b hb (sameBlock_of_le le_sup_left (mem_univ _) (mem_univ _) hsb)
  obtain ⟨a, haS₁, _, hmatch_aj⟩ := exists_self_match_lastOpen B₁ B₂ hno_sub hfull
  obtain ⟨ha1, ha⟩ := (hS₁ a).mp haS₁
  obtain ⟨qa, hqa, ha_eq⟩ := List.getElem_of_mem (B₁.mem_openList_iff.mpr ha)
  have hqa_lt : qa < w.length := by
    rw [B₁.openList_length, List.length_append, List.length_singleton] at hqa
    by_contra hge
    exact ha1 (by dsimp only [j₁]; rw [← ha_eq, B₁.lastOpen_eq_getElem]; congr 1; omega)
  have hqa_eq : qa + 1 = w.length := by
    by_contra hne_q
    let b := B₁.openList[qa + 1]'(by rw [B₁.openList_length]; simp; omega)
    have hb_open : B₁.partner b = b := B₁.partner_openList_getElem _
    have hab : a < b := by
      rw [← ha_eq]; exact (B₁.openList_getElem_lt_iff _ _).mpr (Nat.lt_succ_self _)
    have hbj : b < j₁ := by
      dsimp only [j₁]; rw [B₁.lastOpen_eq_getElem]
      exact (B₁.openList_getElem_lt_iff _ _).mpr (by omega)
    rcases hbm : B₁.endMatch B₂ (b, false) with ⟨y, fl⟩
    have hopy := hbm ▸ B₁.endMatch_isOpenEndpoint B₂ (open_f B₁ B₂ hb_open); cases fl
    · have hsb := B₁.sameBlock_of_endMatch B₂ (open_f B₁ B₂ hb_open) hbm
      by_cases hy1 : y = j₁
      · subst hy1; have hinv := B₁.endMatch_endMatch B₂ (open_f B₁ B₂ hb_open)
        rw [hbm, hmatch_aj] at hinv; exact ne_of_gt hab (congrArg Prod.fst hinv).symm
      exact B₁.endMatch_ne_self B₂ (open_f B₁ B₂ hb_open) (by rw [hbm, hno_sub b
        ((hS₁ b).mpr ⟨ne_of_lt hbj, hb_open⟩) y
        ((hS₁ y).mpr ⟨hy1, (B₁.isOpenEndpoint_false B₂ y).mp hopy⟩) hsb])
    · have hinv_aj := B₁.endMatch_endMatch B₂ (open_f B₁ B₂ B₁.partner_lastOpen)
      rw [hmatch_aj] at hinv_aj
      exact B₁.endMatch_noncrossing B₂ (open_f B₁ B₂ ha) (open_f B₁ B₂ hb_open)
        (open_f B₁ B₂ B₁.partner_lastOpen) hopy
        (by simp only [ColoredHalfDiagram.boundaryIdx_false]; exact hab)
        (by simp only [ColoredHalfDiagram.boundaryIdx_false]; exact hbj)
        (by simp only [ColoredHalfDiagram.boundaryIdx_false,
          ColoredHalfDiagram.boundaryIdx_true]; omega)
        hinv_aj hbm
  have hcol_eq : Fin.init col a = col (Fin.last n) := by
    have hc := B₁.col_endMatch B₂ (j₁, false); rw [hmatch_aj, B₁.col_lastOpen] at hc; exact hc
  have hw_ne : w ≠ [] := fun h ↦ by subst h; simp at hqa_lt
  have hw_last : w = w.dropLast ++ [col (Fin.last n)] := by
    conv_lhs => rw [← List.dropLast_append_getLast hw_ne]
    congr 2; rw [List.getLast_eq_getElem]
    have ha_col := B₁.col_openList_getElem (i := qa) (by simp; omega)
    rw [ha_eq, hcol_eq, List.getElem_append_left hqa_lt] at ha_col
    simpa only [show w.length - 1 = qa by omega] using ha_col.symm
  exact (coloredTrailingRun_eq_zero_iff _ _).mp h0 w.dropLast hw_last
private lemma sum_capAt_eq_chebEval_mul_snocUp_snocDown {n : ℕ} {col : Fin (n + 1) → α}
    {w₀ : List α} (x : R) (A : ColoredHalfDiagram (Fin.init col) w₀)
    (B : ColoredHalfDiagram (Fin.init col) ((w₀ ++ [col (Fin.last n)]) ++ [col (Fin.last n)])) :
    let c := col (Fin.last n); let k := coloredTrailingRun c (w₀ ++ [c])
    (∑ j : Fin k, (-1 : R) ^ (k - 1 - j.1) * chebEval R x j.1 * coloredCellInner x A (B.capAt j)) =
      chebEval R x k * coloredCellInner x A.snocUp B.snocDown := by
  intro c k; set P := A.toFinpartition ⊔ B.toFinpartition
  have hUD : coloredCellInner x A.snocUp B.snocDown =
      if (∀ i j : Fin n, A.partner i = i → A.partner j = j → P.SameBlock i j → i = j) ∧
         (∀ i : Fin n, A.partner i = i → ¬P.SameBlock i B.lastOpen)
      then x ^ (#P.parts - (w₀.length + 1)) else 0 := by
    rw [coloredCellInner_def, ColoredHalfDiagram.toFinpartition_snocUp,
      ColoredHalfDiagram.toFinpartition_snocDown, ← sup_assoc, ← embedPart_sup,
      card_parts_embedPart_sup_last]; simp only [List.length_append, List.length_singleton]
    congr 1; rw [eq_iff_iff]
    refine ⟨fun h ↦ ⟨fun i j hi hj hsb ↦ Fin.castSucc_injective n (h i.castSucc j.castSucc
        (by simp [hi]) (by simp [hj]) ((sameBlock_embedPart_sup_last_cast P _ i j).mpr hsb)),
      fun i hi hsb ↦ Fin.castSucc_ne_last i (h i.castSucc (Fin.last n) (by simp [hi]) (by simp)
        ((sameBlock_embedPart_sup_last_right P _ i).mpr hsb))⟩, fun ⟨h1, h2⟩ a b ha hb hsb ↦ ?_⟩
    by_cases ha' : a = Fin.last n <;> by_cases hb' : b = Fin.last n
    · exact ha'.trans hb'.symm
    · subst ha'; obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hb'
      exact (h2 j (Fin.castSucc_injective n (by simpa using hb))
        ((sameBlock_embedPart_sup_last_right P _ j).mp hsb.symm)).elim
    · subst hb'; obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last ha'
      exact (h2 i (Fin.castSucc_injective n (by simpa using ha))
        ((sameBlock_embedPart_sup_last_right P _ i).mp hsb)).elim
    · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last ha'
      obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hb'
      exact congrArg Fin.castSucc (h1 i j (Fin.castSucc_injective n (by simpa using ha))
        (Fin.castSucc_injective n (by simpa using hb))
        ((sameBlock_embedPart_sup_last_cast P _ i j).mp hsb))
  rw [hUD]
  by_cases hNoSelf : ∀ i j : Fin n, A.partner i = i → A.partner j = j → P.SameBlock i j → i = j
  · have hS_two : ∀ i ∈ A.openList.toFinset, (A.endMatch B (i, false)).2 = true := fun i hi ↦ by
      have hi' := A.mem_openList_iff.mp (List.mem_toFinset.mp hi)
      rcases heq : A.endMatch B (i, false) with ⟨v, fl⟩
      have hop := heq ▸ A.endMatch_isOpenEndpoint B (open_f A B hi'); cases fl
      · exact (A.endMatch_ne_self B (open_f A B hi') (by rw [heq, hNoSelf i v hi'
          ((A.isOpenEndpoint_false B v).mp hop)
          (A.sameBlock_of_endMatch B (open_f A B hi') heq)])).elim
      · rfl
    obtain ⟨p, hp, hmatch, hothers, hcol_p⟩ := A.exists_unique_adj_self_pair B A.openList.toFinset
      (fun i hi ↦ A.mem_openList_iff.mp (List.mem_toFinset.mp hi))
      (by rw [List.toFinset_card_of_nodup A.openList_nodup, A.openList_length]; simp)
      hS_two (fun i hi hnot ↦ (hnot (List.mem_toFinset.mpr (A.mem_openList_iff.mpr hi))).elim)
    have hcap_eq : ∀ j : Fin k, coloredCellInner x A (B.capAt j) =
      x ^ (#P.parts - (w₀.length + 1)) * (if w₀.length + 1 - k + j.1 = p then x
        else if w₀.length + 1 - k + j.1 + 1 = p ∨ p + 1 = w₀.length + 1 - k + j.1 then 1 else 0) :=
      fun j ↦ by
        rw [coloredCellInner_def, ColoredHalfDiagram.toFinpartition_capAt, ← sup_assoc]
        have hcap := A.capAdjacent_cellInner_eq x B A.openList.toFinset w₀.length
          (fun i hi ↦ A.mem_openList_iff.mp (List.mem_toFinset.mp hi))
          (by rw [List.toFinset_card_of_nodup A.openList_nodup, A.openList_length])
          (fun i hi j hj hsb ↦ hNoSelf i j (A.mem_openList_iff.mp (List.mem_toFinset.mp hi))
            (A.mem_openList_iff.mp (List.mem_toFinset.mp hj)) hsb)
          hp hmatch hothers (r := w₀.length + 1 - k + j.1)
          (by rw [B.openList_length]; exact ColoredHalfDiagram.capAt_idx_lt c w₀ j)
        rw [← hcap]; congr 1
        exact propext ⟨fun h i hi j' hj' hsb ↦ h i j'
            (A.mem_openList_iff.mp (List.mem_toFinset.mp hi))
            (A.mem_openList_iff.mp (List.mem_toFinset.mp hj')) hsb,
          fun h i j' hi hj' hsb ↦ h i (List.mem_toFinset.mpr (A.mem_openList_iff.mpr hi)) j'
            (List.mem_toFinset.mpr (A.mem_openList_iff.mpr hj')) hsb⟩
    have hlast_disj : (∀ i : Fin n, A.partner i = i →
      ¬P.SameBlock i B.lastOpen) ↔ p = w₀.length := by
      rw [B.lastOpen_eq_getElem]; simp only [List.length_append, List.length_singleton]
      refine ⟨fun hall ↦ by_contra fun hne ↦ ?_, fun hpeq i hi hsb ↦ ?_⟩
      · have hp_lt : p < w₀.length := by rw [B.openList_length] at hp; simp at hp; omega
        obtain ⟨hf, haS⟩ :=
          hothers (w₀.length + 1) (by rw [B.openList_length]; simp) (by omega) (by omega)
        rcases heq : A.endMatch B (B.openList[w₀.length +
          1]'(by rw [B.openList_length]; simp), true)
          with ⟨a, fl⟩
        rw [heq] at hf haS; dsimp at hf haS; subst hf
        exact hall a (A.mem_openList_iff.mp (List.mem_toFinset.mp haS))
          (A.sameBlock_of_endMatch B (open_t A B (B.partner_openList_getElem _)) heq).symm
      · rw [show B.openList[w₀.length + 1]'(by rw [B.openList_length]; simp) = B.openList[p + 1]'hp
          by congr 1; omega] at hsb
        have h := A.endMatch_of_sameBlock_ne B (open_t A B (B.partner_openList_getElem hp))
          (open_f A B hi) hsb.symm (by simp)
        have hinv := A.endMatch_endMatch B
          (open_t A B (B.partner_openList_getElem (by omega : p < _)))
        rw [hmatch] at hinv; rw [hinv] at h; simp at h
    rw [sum_cheb_of_adj_self_pair x _ B hp hcol_p
      (fun j ↦ coloredCellInner x A (B.capAt j)) hcap_eq]
    by_cases hpw : p = w₀.length
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hpw).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨hNoSelf, hlast_disj.mpr hpw⟩).elim)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hpw h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hpw (hlast_disj.mp h.2)).elim), mul_zero]
  · have hzero : ∀ j : Fin k, coloredCellInner x A (B.capAt j) = 0 := fun j ↦ by
      rw [coloredCellInner_def, ColoredHalfDiagram.toFinpartition_capAt, ← sup_assoc,
        ite_eq_right_iff]
      exact fun hcond ↦ (hNoSelf fun i₁ i₂ h1 h2 hsb ↦
        hcond i₁ i₂ h1 h2 (sameBlock_of_le le_sup_left (mem_univ _) (mem_univ _) hsb)).elim
    rw [ite_eq_right_iff.mpr (fun h ↦ (hNoSelf h.1).elim)]; simp [hzero]
private lemma chebEval_mul_snocDown_sub_sum_capAt {n : ℕ} {col : Fin (n + 1) → α} {w₀ : List α}
    (x : R)
    (B₁ B₂ : ColoredHalfDiagram (Fin.init col) ((w₀ ++ [col (Fin.last n)]) ++ [col (Fin.last n)])) :
    let c := col (Fin.last n); let k := coloredTrailingRun c (w₀ ++ [c])
    chebEval R x k * coloredCellInner x B₁.snocDown B₂.snocDown -
      (∑ j : Fin k, (-1 : R) ^ (k - 1 - j.1) * chebEval R x j.1 *
          coloredCellInner x B₁.snocDown (B₂.capAt j).snocUp) =
      chebEval R x (k + 1) * coloredCellInner x B₁ B₂ := by
  intro c k
  have hk_pos : 1 ≤ k := by rw [show k = coloredTrailingRun c w₀ + 1 by simp [k]]; omega
  have hk_le : k ≤ w₀.length + 1 := by
    have := coloredTrailingRun_le_length c (w₀ ++ [c])
    rw [List.length_append, List.length_singleton] at this; exact this
  set base := w₀.length + 1 - k; set P := B₁.toFinpartition ⊔ B₂.toFinpartition
  set j₁ := B₁.lastOpen; set j₂ := B₂.lastOpen; set S₁ := B₁.openList.toFinset.erase j₁
  have hS₁ : ∀ i : Fin n, i ∈ S₁ ↔ i ≠ j₁ ∧ B₁.partner i = i := fun i ↦ by
    simp [S₁, B₁.mem_openList_iff]
  have hS₁_card : #S₁ = w₀.length + 1 := by
    rw [card_erase_of_mem (List.mem_toFinset.mpr (B₁.mem_openList_iff.mpr B₁.partner_lastOpen)),
      List.toFinset_card_of_nodup B₁.openList_nodup, B₁.openList_length]; simp
  have hidx_lt : ∀ j : Fin k, base + j.1 + 1 < B₂.openList.length := fun j ↦ by
    rw [B₂.openList_length]; exact ColoredHalfDiagram.capAt_idx_lt c w₀ j
  have hDD := coloredCellInner_snocDown_snocDown_eq x B₁ B₂
  simp only [List.length_append, List.length_singleton] at hDD
  have hDU : ∀ j : Fin k, coloredCellInner x B₁.snocDown (B₂.capAt j).snocUp =
      let Q := P ⊔ pairPartition (univ : Finset (Fin n))
        (B₂.openList[base + j.1]'(by have := hidx_lt j; omega))
        (B₂.openList[base + j.1 + 1]'(hidx_lt j)) (subset_univ _)
      if ∀ a ∈ S₁, ∀ b ∈ S₁, Q.SameBlock a b → a = b then x ^ (#Q.parts - (w₀.length + 1))
      else 0 := fun j ↦ by
    rw [coloredCellInner_def, ColoredHalfDiagram.toFinpartition_snocDown,
      ColoredHalfDiagram.toFinpartition_snocUp, ColoredHalfDiagram.toFinpartition_capAt]
    have hsup : (embedPart B₁.toFinpartition ⊔
        pairPartition univ j₁.castSucc (Fin.last n) (subset_univ _)) ⊔
      embedPart (B₂.toFinpartition ⊔ pairPartition univ
        (B₂.openList[base + j.1]'(by have := hidx_lt j; omega))
        (B₂.openList[base + j.1 + 1]'(hidx_lt j)) (subset_univ _)) =
      embedPart (P ⊔ pairPartition univ (B₂.openList[base + j.1]'(by have := hidx_lt j; omega))
        (B₂.openList[base + j.1 + 1]'(hidx_lt j)) (subset_univ _)) ⊔
        pairPartition univ j₁.castSucc (Fin.last n) (subset_univ _) := by
      rw [embedPart_sup, embedPart_sup, embedPart_sup]; ac_rfl
    rw [hsup, card_parts_embedPart_sup_last]; simp only [List.length_append, List.length_singleton]
    congr 1; rw [eq_iff_iff]
    refine ⟨fun h a ha b hb hsb ↦ Fin.castSucc_injective n (h a.castSucc b.castSucc
        ((snocDown_open_iff B₁ _).mpr ⟨a, ha, rfl⟩) ((snocDown_open_iff B₁ _).mpr ⟨b, hb, rfl⟩)
        ((sameBlock_embedPart_sup_last_cast _ j₁ a b).mpr hsb)), fun h a b ha hb hsb ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := (snocDown_open_iff B₁ a).mp ha
    obtain ⟨j', hj', rfl⟩ := (snocDown_open_iff B₁ b).mp hb
    exact congrArg Fin.castSucc
      (h i hi j' hj' ((sameBlock_embedPart_sup_last_cast _ j₁ i j').mp hsb))
  by_cases hSub : ∀ a ∈ S₁, ∀ b ∈ S₁, P.SameBlock a b → a = b
  · by_cases hFull : ∀ i j : Fin n, B₁.partner i = i → B₁.partner j = j → P.SameBlock i j → i = j
    · obtain ⟨hB2_to_B1, hjj⟩ := endMatch_lastOpen_of_noSelf B₁ B₂ hFull
      have hPjj : P.SameBlock j₁ j₂ :=
        B₁.sameBlock_of_endMatch B₂ (open_f B₁ B₂ B₁.partner_lastOpen) hjj
      have hparts_ge : w₀.length + 2 ≤ #P.parts := by simpa using card_parts_ge_openList B₁ P hFull
      have hDD_val : coloredCellInner x B₁.snocDown B₂.snocDown =
          x * x ^ (#P.parts - (w₀.length + 2)) := by
        rw [hDD, sup_pairPartition_eq_left.mpr hPjj, ite_eq_left_iff.mpr (fun h ↦ (h hSub).elim),
          ← pow_succ']; congr 1; omega
      have hG_val : coloredCellInner x B₁ B₂ = x ^ (#P.parts - (w₀.length + 2)) := by
        rw [coloredCellInner_def, ite_eq_left_iff.mpr (fun h ↦ (h hFull).elim)]
        simp only [List.length_append, List.length_singleton]; rfl
      have hDU_term : ∀ j : Fin k, coloredCellInner x B₁.snocDown (B₂.capAt j).snocUp =
          if j.1 = k - 1 then x ^ (#P.parts - (w₀.length + 2)) else 0 := fun j ↦ by
        rw [hDU j]; dsimp only
        set u := B₂.openList[base + j.1]'(by have := hidx_lt j; omega)
        set v := B₂.openList[base + j.1 + 1]'(hidx_lt j)
        have hPuv_not : ¬P.SameBlock u v := fun hsb ↦ by
          have h := B₁.endMatch_of_sameBlock_ne B₂ (open_t B₁ B₂ (B₂.partner_openList_getElem _))
            (open_t B₁ B₂ (B₂.partner_openList_getElem _)) hsb (fun heq ↦
              ne_of_lt ((B₂.openList_getElem_lt_iff _ _).mpr (Nat.lt_succ_self _))
                (congrArg Prod.fst heq))
          have hf := hB2_to_B1 u (B₂.partner_openList_getElem _); rw [h] at hf; simp at hf
        by_cases hjk : j.1 = k - 1
        · have hv_eq_j2 : v = j₂ := by
            dsimp only [v, j₂]; rw [B₂.lastOpen_eq_getElem]
            simp only [List.length_append, List.length_singleton]; congr 1; omega
          have hcard :=
            card_parts_sup_pairPartition_add_one (P := P) (x := u) (y := v) (subset_univ _) hPuv_not
          have hcond : ∀ a ∈ S₁, ∀ b ∈ S₁,
              (P ⊔ pairPartition univ u v (subset_univ _)).SameBlock a b → a = b :=
            fun a ha b hb hsb ↦ by
              rcases (sameBlock_sup_pairPartition_iff P (subset_univ _) a b).mp hsb with
                h | ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hSub a ha b hb h
              · exact (((hS₁ b).mp hb).1 (hFull b j₁ ((hS₁ b).mp hb).2 B₁.partner_lastOpen
                  ((hv_eq_j2 ▸ h2).trans hPjj.symm))).elim
              · exact (((hS₁ a).mp ha).1 (hFull a j₁ ((hS₁ a).mp ha).2 B₁.partner_lastOpen
                  ((hv_eq_j2 ▸ h1).trans hPjj.symm))).elim
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hjk).elim)]; congr 1; omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim), ite_eq_right_iff]; intro hcond; exfalso
          have hconn : ∀ idx (hidx : idx < B₂.openList.length), idx < w₀.length + 1 →
              ∃ a ∈ S₁, P.SameBlock a (B₂.openList[idx]'hidx) := fun idx hidx hlt ↦ by
            have hw := B₂.partner_openList_getElem hidx; have hf := hB2_to_B1 _ hw
            rcases heq : B₁.endMatch B₂ (B₂.openList[idx]'hidx, true) with ⟨a, fl⟩
            have hop := B₁.endMatch_isOpenEndpoint B₂ (open_t B₁ B₂ hw)
            rw [heq] at hf hop; dsimp at hf; subst hf
            have hsb := (B₁.sameBlock_of_endMatch B₂ (open_t B₁ B₂ hw) heq).symm
            refine ⟨a, (hS₁ a).mpr ⟨fun hEq ↦ ?_, (B₁.isOpenEndpoint_false B₂ a).mp hop⟩, hsb⟩
            subst hEq
            have hlt' : B₂.openList[idx]'hidx < j₂ := by
              dsimp only [j₂]; rw [B₂.lastOpen_eq_getElem]
              exact (B₂.openList_getElem_lt_iff _ _).mpr (by simp; omega)
            have h := B₁.endMatch_of_sameBlock_ne B₂ (open_t B₁ B₂ hw)
              (open_t B₁ B₂ B₂.partner_lastOpen) (hsb.symm.trans hPjj)
              (fun heq' ↦ ne_of_lt hlt' (congrArg Prod.fst heq'))
            have hf' := hB2_to_B1 _ hw; rw [h] at hf'; simp at hf'
          obtain ⟨au, hau, hau_sb⟩ := hconn (base + j.1) _ (by omega)
          obtain ⟨av, hav, hav_sb⟩ := hconn (base + j.1 + 1) _ (by omega)
          have haeq := hcond au hau av hav ((sameBlock_sup_pairPartition_iff P (subset_univ _)
            au av).mpr (Or.inr (Or.inl ⟨hau_sb, hav_sb⟩)))
          subst haeq; exact hPuv_not (hau_sb.symm.trans hav_sb)
      have hsum : (∑ j : Fin k, (-1 : R) ^ (k - 1 - j.1) * chebEval R x j.1 *
          coloredCellInner x B₁.snocDown (B₂.capAt j).snocUp) =
          chebEval R x (k - 1) * x ^ (#P.parts - (w₀.length + 2)) := by
        rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin k)
          (fun j _ hne ↦ by simp [hDU_term, show j.1 ≠ k - 1 from fun h ↦ hne (Fin.ext h)])
          (fun h ↦ (h (mem_univ _)).elim), hDU_term]; simp
      have hrec : chebEval R x (k + 1) = x * chebEval R x k - chebEval R x (k - 1) := by
        conv_lhs => rw [show k + 1 = (k - 1) + 2 by omega]
        rw [chebEval_add_two, show k - 1 + 1 = k by omega]
      rw [hDD_val, hG_val, hsum, hrec]; ring
    · rw [show coloredCellInner x B₁ B₂ = 0 by
        rw [coloredCellInner_def, ite_eq_right_iff.mpr (fun h ↦ (hFull h).elim)], mul_zero]
      obtain ⟨a, haS₁, haj, hmatch_aj⟩ := exists_self_match_lastOpen B₁ B₂ hSub hFull
      set S₀ : Finset (Fin n) := S₁.erase a
      have hS₀_two : ∀ i ∈ S₀, (B₁.endMatch B₂ (i, false)).2 = true := fun i hi ↦ by
        have hiS₁ := (mem_erase.mp hi).2; have hi_open := ((hS₁ i).mp hiS₁).2
        rcases heq : B₁.endMatch B₂ (i, false) with ⟨y, fl⟩
        have hop := heq ▸ B₁.endMatch_isOpenEndpoint B₂ (open_f B₁ B₂ hi_open); cases fl
        · have hsb := B₁.sameBlock_of_endMatch B₂ (open_f B₁ B₂ hi_open) heq
          by_cases hy1 : y = j₁
          · subst hy1; have hinv := B₁.endMatch_endMatch B₂ (open_f B₁ B₂ hi_open)
            rw [heq, hmatch_aj] at hinv
            exact ((mem_erase.mp hi).1 (congrArg Prod.fst hinv).symm).elim
          exact (B₁.endMatch_ne_self B₂ (open_f B₁ B₂ hi_open) (by rw [heq, hSub i hiS₁ y
            ((hS₁ y).mpr ⟨hy1, (B₁.isOpenEndpoint_false B₂ y).mp hop⟩) hsb])).elim
        · rfl
      have hother : ∀ i, B₁.partner i = i → i ∉ S₀ → (B₁.endMatch B₂ (i, false)).2 = false :=
        fun i hi hnot ↦ by
          by_cases hij : i = j₁; · subst hij; dsimp only [j₁]; simp [hmatch_aj]
          have hia : i = a := by_contra fun hne ↦ hnot (mem_erase.mpr ⟨hne, (hS₁ i).mpr ⟨hij, hi⟩⟩)
          subst hia; have hinv := B₁.endMatch_endMatch B₂ (open_f B₁ B₂ B₁.partner_lastOpen)
          rw [hmatch_aj] at hinv; simp [hinv]
      obtain ⟨p, hp, hmatch_p, hothers_p, hcol_p⟩ := B₁.exists_unique_adj_self_pair B₂ S₀
        (fun i hi ↦ ((hS₁ i).mp (mem_erase.mp hi).2).2)
        (by rw [card_erase_of_mem haS₁, hS₁_card]; simp) hS₀_two hother
      have hDU_cap : ∀ j : Fin k, coloredCellInner x B₁.snocDown (B₂.capAt j).snocUp =
          x ^ (#P.parts - (w₀.length + 2)) * (if base + j.1 = p then x
            else if base + j.1 + 1 = p ∨ p + 1 = base + j.1 then 1 else 0) := fun j ↦ by
        rw [hDU j]; exact B₁.capAdjacent_cellInner_eq x B₂ S₁ (w₀.length + 1)
          (fun i hi ↦ ((hS₁ i).mp hi).2) hS₁_card.symm hSub hp hmatch_p
          (fun q hq h1 h2 ↦ ⟨(hothers_p q hq h1 h2).1, (mem_erase.mp (hothers_p q hq h1 h2).2).2⟩)
          (r := base + j.1) (hidx_lt j)
      have hDD_val : coloredCellInner x B₁.snocDown B₂.snocDown =
          if p = w₀.length then x ^ (#P.parts - (w₀.length + 2)) else 0 := by
        rw [hDD]
        have hPnot : ¬P.SameBlock j₁ j₂ := fun hsb ↦ by
          have h := B₁.endMatch_of_sameBlock_ne B₂ (open_f B₁ B₂ B₁.partner_lastOpen)
            (open_t B₁ B₂ B₂.partner_lastOpen) hsb (by simp)
          rw [hmatch_aj] at h; simp at h
        have hcard :=
          card_parts_sup_pairPartition_add_one (P := P) (x := j₁) (y := j₂) (subset_univ _) hPnot
        by_cases hpw : p = w₀.length
        · have hj₂_eq : j₂ = B₂.openList[p + 1]'hp := by
            dsimp only [j₂]; rw [B₂.lastOpen_eq_getElem]
            simp only [List.length_append, List.length_singleton]; congr 1; omega
          have hj₂_disj : ∀ b ∈ S₁, ¬P.SameBlock b j₂ := fun b hb hsb ↦ by
            rw [hj₂_eq] at hsb
            have h := B₁.endMatch_of_sameBlock_ne B₂ (open_t B₁ B₂ (B₂.partner_openList_getElem hp))
              (open_f B₁ B₂ ((hS₁ b).mp hb).2) hsb.symm (by simp)
            have hinv := B₁.endMatch_endMatch B₂
              (open_t B₁ B₂ (B₂.partner_openList_getElem (by omega : p < _)))
            rw [hmatch_p] at hinv; rw [hinv] at h; simp at h
          have hparts_ge : w₀.length + 2 ≤ #P.parts := by
            have := card_parts_ge_of_distinct_blocks P S₁ j₂ hSub hj₂_disj; rwa [hS₁_card] at this
          have hcond : ∀ u ∈ S₁, ∀ v ∈ S₁,
              (P ⊔ pairPartition univ j₁ j₂ (subset_univ _)).SameBlock u v → u = v :=
            fun u hu v hv hsb ↦ by
              rcases (sameBlock_sup_pairPartition_iff P (subset_univ _) u v).mp hsb with
                h | ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hSub u hu v hv h
              · exact (hj₂_disj v hv h2).elim
              · exact (hj₂_disj u hu h1).elim
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hpw).elim)]; congr 1
          change #(P ⊔ pairPartition univ j₁ j₂ (subset_univ _)).parts - (w₀.length + 1) =
            #P.parts - (w₀.length + 2); omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hpw h).elim), ite_eq_right_iff]; intro hcond; exfalso
          have hp_lt : p < w₀.length := by rw [B₂.openList_length] at hp; simp at hp; omega
          obtain ⟨hf, ha₀⟩ :=
            hothers_p (w₀.length + 1) (by rw [B₂.openList_length]; simp) (by omega) (by omega)
          have hj₂_get : B₂.openList[w₀.length + 1]'(by rw [B₂.openList_length]; simp) = j₂ := by
            dsimp only [j₂]; rw [B₂.lastOpen_eq_getElem]; simp only [List.length_append,
              List.length_singleton]
          rw [hj₂_get] at hf ha₀; rcases heq : B₁.endMatch B₂ (j₂, true) with ⟨y, fl⟩
          rw [heq] at hf ha₀; dsimp at hf ha₀; subst hf
          have hyj₂ := (B₁.sameBlock_of_endMatch B₂ (open_t B₁ B₂ B₂.partner_lastOpen) heq).symm
          exact (mem_erase.mp ha₀).1 (hcond a haS₁ y (mem_erase.mp ha₀).2
            ((sameBlock_sup_pairPartition_iff P (subset_univ _) a y).mpr
              (Or.inr (Or.inl ⟨haj, hyj₂⟩)))).symm
      rw [hDD_val, sum_cheb_of_adj_self_pair x _ B₂ hp hcol_p
        (fun j ↦ coloredCellInner x B₁.snocDown (B₂.capAt j).snocUp) hDU_cap]
      split_ifs <;> ring
  · have hDD0 : coloredCellInner x B₁.snocDown B₂.snocDown = 0 := by
      rw [hDD, ite_eq_right_iff]
      exact fun h ↦ (hSub fun a ha b hb hsb ↦
        h a ha b hb (sameBlock_of_le le_sup_left (mem_univ _) (mem_univ _) hsb)).elim
    have hDU0 : ∀ j : Fin k, coloredCellInner x B₁.snocDown (B₂.capAt j).snocUp = 0 := fun j ↦ by
      rw [hDU j]; dsimp only; rw [ite_eq_right_iff]
      exact fun h ↦ (hSub fun a ha b hb hsb ↦
        h a ha b hb (sameBlock_of_le le_sup_left (mem_univ _) (mem_univ _) hsb)).elim
    have hG0 : coloredCellInner x B₁ B₂ = 0 := by
      rw [coloredCellInner_def, ite_eq_right_iff]
      exact fun h ↦ (hSub fun a ha b hb hsb ↦ h a b ((hS₁ a).mp ha).2 ((hS₁ b).mp hb).2 hsb).elim
    simp [hDD0, hDU0, hG0]
end RingIdentities
end BlockIdentities

/-! ### Section 6: Division-Free Block Schur-Complement Recurrences -/

/-- Determinant recurrence when the trailing run length of `col (Fin.last n)` in `w` is zero. -/
theorem det_coloredGramMatrix_snoc_zero {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]
    {n : ℕ} (x : R) (col : Fin (n + 1) → α) {w : List α}
    (h0 : coloredTrailingRun (col (Fin.last n)) w = 0) :
    (coloredGramMatrix R x col w).det =
      x ^ coloredWalkCount (Fin.init col) (w ++ [col (Fin.last n)]) *
        (coloredGramMatrix R x (Fin.init col) (w ++ [col (Fin.last n)])).det := by
  let e := ColoredHalfDiagram.snocEquivZero col h0
  have hmat : (coloredGramMatrix R x col w).reindex e e =
      x • coloredGramMatrix R x (Fin.init col) (w ++ [col (Fin.last n)]) := by
    ext B₁ B₂; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      smul_eq_mul, coloredGramMatrix_apply]
    exact coloredCellInner_snocDown_snocDown_of_trailingRun_eq_zero x h0 B₁ B₂
  rw [← Matrix.det_reindex_self e, hmat, Matrix.det_smul,
    card_coloredHalfDiagram_eq_coloredWalkCount]

/-- Division-free Chebyshev Schur-complement determinant recurrence when `w` ends with
`col (Fin.last n)`. -/
theorem det_coloredGramMatrix_snoc_pos {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]
    {n : ℕ} (x : R) (col : Fin (n + 1) → α) (w₀ : List α) :
    let c := col (Fin.last n); let k := coloredTrailingRun c (w₀ ++ [c])
    (coloredGramMatrix R x col (w₀ ++ [c])).det *
        (chebEval R x k) ^ coloredWalkCount (Fin.init col) ((w₀ ++ [c]) ++ [c]) =
      (coloredGramMatrix R x (Fin.init col) w₀).det *
        (coloredGramMatrix R x (Fin.init col) ((w₀ ++ [c]) ++ [c])).det *
        (chebEval R x (k + 1)) ^ coloredWalkCount (Fin.init col) ((w₀ ++ [c]) ++ [c]) := by
  intro c k; let U := ColoredHalfDiagram (Fin.init col) w₀
  let D := ColoredHalfDiagram (Fin.init col) ((w₀ ++ [c]) ++ [c])
  let e : ColoredHalfDiagram col (w₀ ++ [c]) ≃ U ⊕ D := ColoredHalfDiagram.snocEquivAppend col w₀
  let G_UU : Matrix U U R := coloredGramMatrix R x (Fin.init col) w₀
  let G_UD : Matrix U D R := Matrix.of fun A B ↦ coloredCellInner x A.snocUp B.snocDown
  let G_DU : Matrix D U R := Matrix.of fun B A ↦ coloredCellInner x B.snocDown A.snocUp
  let G_DD : Matrix D D R := Matrix.of fun B₁ B₂ ↦ coloredCellInner x B₁.snocDown B₂.snocDown
  let M : Matrix U D R := Matrix.of fun A B ↦
    ∑ j : Fin k, if A = B.capAt j then (-1 : R) ^ (k - 1 - j.1) * chebEval R x j.1 else 0
  have hreindex : (coloredGramMatrix R x col (w₀ ++ [c])).reindex e e =
      Matrix.fromBlocks G_UU G_UD G_DU G_DD := by
    ext (A₁ | B₁) (A₂ | B₂) <;> simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, coloredGramMatrix_apply, Matrix.of_apply, G_UU, G_UD, G_DU, G_DD]
    · exact coloredCellInner_snocUp_snocUp x A₁ A₂
    all_goals rfl
  have hmul_sum : ∀ (f : U → R) (B : D), (∑ A : U, f A * M A B) =
      ∑ j : Fin k, (-1 : R) ^ (k - 1 - j.1) * chebEval R x j.1 * f (B.capAt j) := fun f B ↦ by
    simp only [M, Matrix.of_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (B.capAt j)
      (fun _ _ h ↦ by simp [ite_eq_right_iff.mpr fun e ↦ (h e).elim])
      (fun h ↦ (h (mem_univ _)).elim)]; simp [mul_comm]
  have h1 : G_UU * M = chebEval R x k • G_UD := by
    ext A B; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, G_UU, G_UD,
      coloredGramMatrix_apply, Matrix.of_apply]; rw [hmul_sum]
    exact sum_capAt_eq_chebEval_mul_snocUp_snocDown x A B
  have h2 : chebEval R x k • G_DD - G_DU * M =
      chebEval R x (k + 1) • coloredGramMatrix R x (Fin.init col) ((w₀ ++ [c]) ++ [c]) := by
    ext B₁ B₂; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      G_DD, G_DU, Matrix.of_apply, coloredGramMatrix_apply]; rw [hmul_sum]
    exact chebEval_mul_snocDown_sub_sum_capAt x B₁ B₂
  let T : Matrix (U ⊕ D) (U ⊕ D) R := Matrix.fromBlocks 1 (-M) 0 (chebEval R x k • 1)
  have hdet_prod := congrArg Matrix.det
    (show Matrix.fromBlocks G_UU G_UD G_DU G_DD * T = Matrix.fromBlocks G_UU 0 G_DU
        (chebEval R x (k + 1) • coloredGramMatrix R x (Fin.init col) ((w₀ ++ [c]) ++ [c])) by
      simp only [T, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero,
        Matrix.mul_neg, Matrix.mul_smul, h1, neg_add_cancel, ← sub_eq_neg_add, h2])
  rw [Matrix.det_mul, ← hreindex, Matrix.det_reindex_self,
    show T.det = (chebEval R x k) ^ coloredWalkCount (Fin.init col) ((w₀ ++ [c]) ++ [c]) by
      simp only [T, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_smul,
        mul_one, D, card_coloredHalfDiagram_eq_coloredWalkCount],
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, card_coloredHalfDiagram_eq_coloredWalkCount]
    at hdet_prod
  rw [hdet_prod]; ring

/-! ### Section 7: Universal Colored Meander Determinant Theorem -/

/-- Universal colored meander determinant identity over an arbitrary commutative ring `R` and loop
parameter `x : R`. -/
theorem det_coloredGramMatrix_mul_prod_chebEval {α : Type*} [DecidableEq α] {R : Type*}
    [CommRing R] {n : ℕ} (x : R) (col : Fin n → α) (w : List α) :
    (coloredGramMatrix R x col w).det *
        ∏ r ∈ Icc 1 n, (chebEval R x (r - 1)) ^ (coloredWalkDownSteps col w r) =
      ∏ r ∈ Icc 1 n, (chebEval R x r) ^ (coloredWalkDownSteps col w r) := by
  induction n generalizing w with
  | zero =>
    simp only [Finset.Icc_eq_empty (by decide : ¬(1 : ℕ) ≤ 0), prod_empty, mul_one]
    by_cases hw : w = []
    · subst hw
      have huniq : Unique (ColoredHalfDiagram col []) :=
        ⟨⟨⟨Fin.elim0, fun i ↦ i.elim0, fun a ↦ a.elim0, fun i ↦ i.elim0, rfl⟩⟩,
          fun H ↦ ColoredHalfDiagram.ext (funext fun i ↦ i.elim0)⟩
      have hparts : #huniq.default.toFinpartition.parts = 0 := Finset.card_eq_zero.mpr
        (Finset.eq_empty_iff_forall_notMem.mpr fun _ hs ↦
          (huniq.default.toFinpartition.nonempty_of_mem_parts hs).choose.elim0)
      rw [Matrix.det_unique]; simp [coloredGramMatrix_apply, coloredCellInner_def, hparts]
    · have : IsEmpty (ColoredHalfDiagram col w) := ⟨fun H ↦ hw (by simpa using H.openWord.symm)⟩
      exact Matrix.det_isEmpty
  | succ n ih =>
    set c := col (Fin.last n); set col' := Fin.init col
    set k := coloredTrailingRun c w; set d := coloredWalkCount col' (w ++ [c])
    have hprod_ext : ∀ (f : ℕ → R) (w' : List α),
        ∏ r ∈ Icc 1 (n + 1), f r ^ coloredWalkDownSteps col' w' r =
          ∏ r ∈ Icc 1 n, f r ^ coloredWalkDownSteps col' w' r := fun f w' ↦ by
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1),
        Finset.prod_insert (by simp), coloredWalkDownSteps_eq_zero_of_gt col' w' (by omega),
        pow_zero, one_mul]
    have hprod_ite : ∀ (f : ℕ → R),
        ∏ r ∈ Icc 1 (n + 1), f r ^ (if k + 1 = r then d else 0) = f (k + 1) ^ d := fun f ↦ by
      by_cases hd : d = 0; · simp [hd]
      have hlen : (w ++ [c]).length ≤ n := by_contra fun hlt ↦
        hd (coloredWalkCount_eq_zero_of_lt_length col' (w ++ [c]) (not_le.mp hlt))
      have hkle := coloredTrailingRun_le_length c w
      have hmem : k + 1 ∈ Icc 1 (n + 1) := by simp at hlen ⊢; omega
      rw [Finset.prod_eq_single (k + 1) (fun r _ hne ↦ by simp [Ne.symm hne])
        (fun h ↦ (h hmem).elim)]; simp
    by_cases hk0 : k = 0
    · have hstep : ∀ f : ℕ → R, ∏ r ∈ Icc 1 (n + 1), f r ^ coloredWalkDownSteps col w r =
          (∏ r ∈ Icc 1 n, f r ^ coloredWalkDownSteps col' (w ++ [c]) r) * f 1 ^ d := fun f ↦ by
        rw [Finset.prod_congr rfl fun r _ ↦ by
          rw [coloredWalkDownSteps_succ_of_trailingRun_eq_zero col hk0 r, pow_add],
          Finset.prod_mul_distrib, hprod_ext]
        have hi := hprod_ite f; simp only [hk0, zero_add] at hi; rw [hi]
      rw [hstep (fun r ↦ chebEval R x (r - 1)), hstep (fun r ↦ chebEval R x r),
        det_coloredGramMatrix_snoc_zero x col hk0]
      simp only [Nat.sub_self, chebEval_zero, chebEval_one, one_pow, mul_one]
      have hih := ih col' (w ++ [c]); rw [mul_comm (x ^ d), mul_assoc, mul_comm (x ^ d),
        ← mul_assoc, hih]
    · obtain ⟨w₀, rfl⟩ := (coloredTrailingRun_pos_iff c w).mp (Nat.pos_of_ne_zero hk0)
      have hrec_det := det_coloredGramMatrix_snoc_pos x col w₀; dsimp only at hrec_det
      have hstep : ∀ f : ℕ → R, ∏ r ∈ Icc 1 (n + 1), f r ^ coloredWalkDownSteps col (w₀ ++ [c]) r =
          (∏ r ∈ Icc 1 n, f r ^ coloredWalkDownSteps col' w₀ r) *
          (∏ r ∈ Icc 1 n, f r ^ coloredWalkDownSteps col' ((w₀ ++ [c]) ++ [c]) r) *
          f (k + 1) ^ d := fun f ↦ by
        rw [Finset.prod_congr rfl fun r _ ↦ by
          rw [coloredWalkDownSteps_succ_append col w₀ r, pow_add, pow_add],
          Finset.prod_mul_distrib, Finset.prod_mul_distrib, hprod_ext, hprod_ext, hprod_ite]
      rw [hstep (fun r ↦ chebEval R x (r - 1)), hstep (fun r ↦ chebEval R x r)]
      simp only [Nat.add_sub_cancel]
      set A₁ := ∏ r ∈ Icc 1 n, chebEval R x (r - 1) ^ coloredWalkDownSteps col' w₀ r
      set A₂ := ∏ r ∈ Icc 1 n, chebEval R x (r -
        1) ^ coloredWalkDownSteps col' ((w₀ ++ [c]) ++ [c]) r
      have hih₁ := ih col' w₀; have hih₂ := ih col' ((w₀ ++ [c]) ++ [c])
      calc (coloredGramMatrix R x col (w₀ ++ [c])).det * (A₁ * A₂ * chebEval R x k ^ d)
          = ((coloredGramMatrix R x col (w₀ ++ [c])).det * chebEval R x k ^ d) * A₁ * A₂ := by ring
        _ = ((coloredGramMatrix R x col' w₀).det * A₁) *
            ((coloredGramMatrix R x col' ((w₀ ++ [c]) ++ [c])).det * A₂) *
            chebEval R x (k + 1) ^ d := by rw [hrec_det]; ring
        _ = _ := by rw [hih₁, hih₂]

/-- Di Francesco's universal colored meander determinant identity in `ℤ[X]`: the colored meander
Gram determinant multiplies the previous-index Chebyshev product to the current-index Chebyshev
product, with exponents given by `coloredWalkDownSteps col w r`. -/
theorem det_coloredGramMatrix_mul_prod_meanderChebyshev
    {α : Type*} [DecidableEq α] {n : ℕ} (col : Fin n → α) (w : List α) :
    (coloredGramMatrix ℤ[X] Polynomial.X col w).det *
        ∏ r ∈ Icc 1 n, (meanderChebyshev ℤ (r - 1)) ^ (coloredWalkDownSteps col w r) =
      ∏ r ∈ Icc 1 n, (meanderChebyshev ℤ r) ^ (coloredWalkDownSteps col w r) := by
  simpa only [chebEval_polynomial_X] using
    det_coloredGramMatrix_mul_prod_chebEval (R := ℤ[X]) Polynomial.X col w

end
end PaperLib.Finpartition
