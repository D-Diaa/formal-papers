module

public import TauCeti.Combinatorics.PlanarMatching.Glue
public import TauCeti.Combinatorics.PlanarMatching.HalfDiagram.Glue

import TauCeti.Data.Fin.Basic

/-!
# Reflections, Defect Barriers, and Juxtaposition of Half-Diagrams

This module develops horizontal reflection, defect-barrier order separation, extremal defect parity,
and horizontal juxtaposition for Temperley–Lieb half-diagrams (`TauCeti.HalfDiagram`).

Reversing the linear order of `Fin n` via `Fin.revPerm` preserves the noncrossing and
defect-avoidance axioms of `Equiv.Perm.IsHalfDiagram` and induces an involutive permutation
`PaperLib.HalfDiagram.reflect n k` on `HalfDiagram n k`. This reflection commutes with the
zero-defect equivalence `TauCeti.HalfDiagram.zeroEquivPlanarMatching` to planar matchings and with
taking the bottom and top cut halves of a horizontally reflected Temperley–Lieb diagram.

Because no arc of a half-diagram may pass strictly over a defect, every defect acts as an
impenetrable order barrier: an endpoint lies strictly to the left (or strictly to the right) of a
defect if and only if its partner does. Consequently, all points strictly to the left of the
leftmost defect (and strictly to the right of the rightmost defect) are paired among themselves by
fixed-point-free involutions, forcing the index of the leftmost defect and the coindex of the
rightmost defect to be even.

Finally, placing two half-diagrams side by side via `finSumFinEquiv` defines the injective
juxtaposition `PaperLib.HalfDiagram.append`, yielding supermultiplicativity of `TauCeti.halfCount`
and characterizing split half-diagrams as those whose left prefix is closed under the underlying
involution.

## Main declarations

* `PaperLib.Equiv.Perm.IsHalfDiagram.permCongr_revPerm`,
  `PaperLib.Equiv.Perm.isHalfDiagram_permCongr_revPerm_iff`,
  `PaperLib.Equiv.Perm.exists_isHalfDiagram`,
  `PaperLib.Equiv.Perm.exists_isNoncrossingMatching_not_isHalfDiagram`: invariance of half-diagram
  involutions under `Fin.revPerm` and nontrivial separation from general noncrossing matchings.
* `PaperLib.HalfDiagram.ext`, `PaperLib.HalfDiagram.id`, `PaperLib.HalfDiagram.id_val`,
  `PaperLib.HalfDiagram.instUniqueSelf`, `PaperLib.HalfDiagram.glue_id_id`: extensionality, the
  all-defect identity half-diagram, uniqueness of `HalfDiagram n n`, and gluing to the fully
  nested planar matching.
* `PaperLib.HalfDiagram.reflect`, `PaperLib.HalfDiagram.reflect_def`,
  `PaperLib.HalfDiagram.val_reflect`, `PaperLib.HalfDiagram.reflect_val_apply`,
  `PaperLib.HalfDiagram.reflect_reflect`, `PaperLib.HalfDiagram.reflect_symm`,
  `PaperLib.HalfDiagram.zeroEquivPlanarMatching_reflect`: horizontal reflection of half-diagrams and
  compatibility with `PlanarMatching.reflect`.
* `PaperLib.TLDiagram.through_reflect`, `PaperLib.TLDiagram.bottomHalf_reflect_val`,
  `PaperLib.TLDiagram.topHalf_reflect_val`: compatibility of horizontal reflection of Temperley–Lieb
  diagrams with through-strand counts and horizontal cuts.
* `PaperLib.HalfDiagram.lt_iff_apply_lt_of_defect`,
  `PaperLib.HalfDiagram.gt_iff_lt_apply_of_defect`: the defect barrier theorem.
* `PaperLib.HalfDiagram.leftmostDefect`, `PaperLib.HalfDiagram.leftmostDefect_def`,
  `PaperLib.HalfDiagram.val_leftmostDefect`, `PaperLib.HalfDiagram.leftmostDefect_le`,
  `PaperLib.HalfDiagram.eq_leftmostDefect`, `PaperLib.HalfDiagram.rev_rightmostDefect`,
  `PaperLib.HalfDiagram.rev_leftmostDefect`, `PaperLib.HalfDiagram.even_val_leftmostDefect`,
  `PaperLib.HalfDiagram.even_sub_val_rightmostDefect`: the leftmost defect, reflection duality with
  `rightmostDefect`, and extremal defect parity.
* `PaperLib.HalfDiagram.append`, `PaperLib.HalfDiagram.append_def`,
  `PaperLib.HalfDiagram.append_val_castAdd`, `PaperLib.HalfDiagram.append_val_natAdd`,
  `PaperLib.HalfDiagram.append_injective`, `PaperLib.HalfDiagram.zeroEquivPlanarMatching_append`,
  `PaperLib.HalfDiagram.reflect_append`, `PaperLib.HalfDiagram.exists_append_iff`,
  `PaperLib.HalfDiagram.instNontrivialAddThreeAddOne`,
  `PaperLib.HalfDiagram.mul_halfCount_le_halfCount_add`,
  `PaperLib.HalfDiagram.exists_mul_halfCount_lt_halfCount_add`: horizontal juxtaposition of
  half-diagrams, supermultiplicativity of `halfCount` with strict inequality witness, and
  prefix-closure characterization of split half-diagrams.
-/

public section

open Equiv Finset

namespace PaperLib.Equiv.Perm

open _root_.Equiv.Perm

/-- Transporting a half-diagram involution of `Fin n` along the order reversal `Fin.revPerm`
yields a half-diagram involution. -/
theorem IsHalfDiagram.permCongr_revPerm {n : ℕ} {σ : Perm (Fin n)} (hσ : σ.IsHalfDiagram) :
    (Fin.revPerm.permCongr σ).IsHalfDiagram := by
  obtain ⟨hinv, hnc, hdef⟩ := isHalfDiagram_iff.mp hσ
  refine isHalfDiagram_iff.mpr ⟨fun x ↦ by simp [hinv (Fin.rev x)], hnc.permCongr_revPerm hinv, ?_⟩
  intro a x hax hxa hx
  simp only [permCongr_apply, Fin.revPerm_symm, Fin.revPerm_apply] at hxa hx
  have hx' : σ (Fin.rev x) = Fin.rev x := by simpa using congrArg Fin.rev hx
  have hlt₁ : σ (Fin.rev a) < Fin.rev x := Fin.lt_rev_iff.mp hxa
  have hlt₂ : Fin.rev x < σ (σ (Fin.rev a)) := by
    rw [hinv (Fin.rev a)]
    exact Fin.rev_lt_rev.mpr hax
  exact hdef hlt₁ hlt₂ hx'

/-- Conjugating a permutation of `Fin n` by `Fin.revPerm` preserves and reflects the
half-diagram property. -/
@[scoped grind =]
theorem isHalfDiagram_permCongr_revPerm_iff {n : ℕ} {σ : Perm (Fin n)} :
    (Fin.revPerm.permCongr σ).IsHalfDiagram ↔ σ.IsHalfDiagram := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsHalfDiagram.permCongr_revPerm h⟩
  have hσ : Fin.revPerm.permCongr (Fin.revPerm.permCongr σ) = σ := Equiv.ext fun x ↦ by simp
  exact hσ ▸ IsHalfDiagram.permCongr_revPerm h

/-- There exists a non-identity half-diagram involution on four points, namely `Equiv.swap 0 1`,
which pairs `0` with `1` and leaves `2` and `3` as defects outside that arc. -/
theorem exists_isHalfDiagram : ∃ σ : Perm (Fin 4), σ ≠ 1 ∧ σ.IsHalfDiagram :=
  ⟨Equiv.swap 0 1, by decide, by decide⟩

/-- Not every noncrossing involution of `Fin 4` is a half-diagram: `Equiv.swap 0 3` is a
noncrossing involution whose arc `{0, 3}` encloses the fixed points `1` and `2`. -/
theorem exists_isNoncrossingMatching_not_isHalfDiagram :
    ∃ σ : Perm (Fin 4), Function.Involutive σ ∧ σ.IsNoncrossingMatching ∧ ¬ σ.IsHalfDiagram :=
  ⟨Equiv.swap 0 3, fun x ↦ by revert x; decide, by decide, by decide⟩

end PaperLib.Equiv.Perm

namespace PaperLib.HalfDiagram

open TauCeti
open TauCeti.HalfDiagram

/-- Two half-diagrams with the same parameters are equal when their underlying involutions agree
on every boundary point. -/
@[scoped ext]
theorem ext {n k : ℕ} {D E : HalfDiagram n k} (h : ∀ i, D.val i = E.val i) : D = E :=
  Subtype.ext (Equiv.ext h)

/-! ### The all-defect identity half-diagram -/

/-- The **identity half-diagram** on `n` points, with `n` defects and no arcs. -/
def id (n : ℕ) : HalfDiagram n n :=
  ⟨1, Perm.isHalfDiagram_iff.mpr ⟨fun _ ↦ rfl, Perm.isNoncrossingMatching_one,
    fun _ _ hax hxa ↦ (lt_asymm hax hxa).elim⟩, by simp⟩

/-- The underlying permutation of the identity half-diagram is `1`. -/
@[simp, grind =]
theorem id_val (n : ℕ) : (id n).val = 1 :=
  (rfl)

/-- There is a unique half-diagram on `n` points with `n` defects, namely
`PaperLib.HalfDiagram.id n`. -/
scoped instance instUniqueSelf (n : ℕ) : Unique (HalfDiagram n n) where
  default := id n
  uniq D := by
    refine ext fun i ↦ ?_
    rw [id_val, Perm.one_apply]
    have hcard : ({x : Fin n | D.val x = x} : Finset (Fin n)) = Finset.univ :=
      Finset.eq_univ_of_card _ (D.property.2.trans (Fintype.card_fin n).symm)
    have hi : i ∈ ({x : Fin n | D.val x = x} : Finset (Fin n)) := by
      rw [hcard]
      exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2

/-- Gluing the all-defect half-diagram on `n` points to itself produces the fully nested planar
matching on `n + n` boundary points. -/
@[simp]
theorem glue_id_id (n : ℕ) : (id n).glue (id n) = PlanarMatching.nested n := by
  have h := TLDiagram.matching_eq_of_halves
    (D := TLDiagram.mk ((id n).glue (id n)) 0) (E := TLDiagram.id n)
    (by rw [bottomHalf_glue_val, id_val, TLDiagram.bottomHalf_id_val])
    (by rw [topHalf_glue_val, id_val, TLDiagram.topHalf_id_val])
  rwa [TLDiagram.matching_id] at h

/-! ### Horizontal reflection -/

/-- **Horizontal reflection** of half-diagrams on `n` points with `k` defects, conjugating the
underlying involution by the order reversal `Fin.revPerm`. -/
def reflect (n k : ℕ) : Perm (HalfDiagram n k) :=
  Fin.revPerm.permCongr.subtypeEquiv fun σ ↦ by
    refine and_congr PaperLib.Equiv.Perm.isHalfDiagram_permCongr_revPerm_iff.symm ?_
    have hcard : #{x : Fin n | (Fin.revPerm.permCongr σ) x = x} = #{x : Fin n | σ x = x} := by
      refine Finset.card_equiv Fin.revPerm fun x ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, permCongr_apply, Fin.revPerm_symm,
        Fin.revPerm_apply]
      exact ⟨fun h ↦ by simpa using congrArg Fin.rev h, fun h ↦ by rw [h, Fin.rev_rev]⟩
    rw [hcard]

/-- Pointwise formula for the reflected half-diagram on `Fin n`. -/
theorem reflect_def (n k : ℕ) (D : HalfDiagram n k) (i : Fin n) :
    (reflect n k D).val i = Fin.rev (D.val (Fin.rev i)) :=
  (rfl)

/-- The involution underlying a reflected half-diagram is the `Fin.revPerm` conjugate of the
original involution. -/
@[simp, grind =]
theorem val_reflect (n k : ℕ) (D : HalfDiagram n k) :
    (reflect n k D).val = Fin.revPerm.permCongr D.val :=
  (rfl)

/-- Evaluating a reflected half-diagram at `Fin.rev i` reverses the partner of `i`. -/
theorem reflect_val_apply {n k : ℕ} (D : HalfDiagram n k) (i : Fin n) :
    (reflect n k D).val (Fin.rev i) = Fin.rev (D.val i) := by
  simp

/-- Horizontal reflection of half-diagrams is an involution. -/
@[simp, grind =]
theorem reflect_reflect {n k : ℕ} (D : HalfDiagram n k) :
    reflect n k (reflect n k D) = D := by
  ext i
  simp

/-- Horizontal reflection of half-diagrams is its own inverse. -/
@[simp]
theorem reflect_symm (n k : ℕ) : (reflect n k).symm = reflect n k :=
  Equiv.ext fun D ↦ (Equiv.symm_apply_eq _).mpr (reflect_reflect D).symm

/-- On defect-free half-diagrams, horizontal reflection commutes with the canonical equivalence to
planar matchings. -/
theorem zeroEquivPlanarMatching_reflect (n : ℕ) (D : HalfDiagram n 0) :
    zeroEquivPlanarMatching n (reflect n 0 D) =
      PlanarMatching.reflect n (zeroEquivPlanarMatching n D) := by
  apply PlanarMatching.ext
  intro i
  rw [zeroEquivPlanarMatching_apply_val, val_reflect, PlanarMatching.coe_reflect_apply,
    PerfectMatching.congr_val, zeroEquivPlanarMatching_apply_val]

end PaperLib.HalfDiagram

namespace PaperLib.TLDiagram

open TauCeti
open TauCeti.TLDiagram

/-- Action of the horizontal reflection relabelling `Fin.revPerm.trans (finRotate (n + m) ^ n)` on
the bottom boundary indices `j.castAdd m`. -/
private theorem finRotate_pow_rev_castAdd {n m : ℕ} (j : Fin n) :
    (finRotate (n + m) ^ n) (Fin.rev (j.castAdd m)) = (Fin.rev j).castAdd m := by
  apply Fin.ext
  rw [Fin.coe_finRotate_pow, Fin.val_rev, Fin.val_castAdd, Fin.val_castAdd, Fin.val_rev]
  have hj := j.isLt
  rw [show n + m - (j + 1) + n = (n - (j + 1)) + (n + m) by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- The horizontal reflection relabelling preserves the set of top boundary labels `≥ n`. -/
private theorem le_finRotate_pow_rev_iff {n m : ℕ} (a : Fin (n + m)) :
    n ≤ ((finRotate (n + m) ^ n) (Fin.rev a) : ℕ) ↔ n ≤ (a : ℕ) := by
  rw [Fin.coe_finRotate_pow, Fin.val_rev]
  have ha := a.isLt
  by_cases h : (a : ℕ) < n
  · rw [show n + m - (a + 1) + n = (n - (a + 1)) + (n + m) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Partner of a bottom boundary point after horizontal reflection of a Temperley–Lieb diagram. -/
private theorem reflect_matching_val_castAdd {n m : ℕ} (D : TLDiagram n m) (i : Fin n) :
    (TauCeti.TLDiagram.reflect n m D).matching.1.val (i.castAdd m) =
      (finRotate (n + m) ^ n) (Fin.rev (D.matching.1.val ((Fin.rev i).castAdd m))) := by
  have hcast : i.castAdd m = (finRotate (n + m) ^ n) (Fin.rev ((Fin.rev i).castAdd m)) := by
    rw [finRotate_pow_rev_castAdd, Fin.rev_rev]
  rw [matching_reflect, PlanarMatching.coe_rotate_pow_apply, PlanarMatching.coe_reflect_apply,
    PerfectMatching.congr_val_apply, PerfectMatching.congr_val_apply]
  have hsymm : Fin.revPerm.symm ((finRotate (n + m) ^ n : Perm (Fin (n + m))).symm (i.castAdd m)) =
      (Fin.rev i).castAdd m := by
    rw [Fin.revPerm_symm, Fin.revPerm_apply]
    have h1 : (finRotate (n + m) ^ n : Perm (Fin (n + m))).symm (i.castAdd m) =
        Fin.rev ((Fin.rev i).castAdd m) :=
      (Equiv.symm_apply_eq _).mpr hcast
    rw [h1, Fin.rev_rev]
  rw [hsymm, Fin.revPerm_apply]

/-- Horizontal reflection of a Temperley–Lieb diagram preserves its number of through strands. -/
@[scoped simp, scoped grind =]
theorem through_reflect {n m : ℕ} (D : TLDiagram n m) :
    (TauCeti.TLDiagram.reflect n m D).through = D.through := by
  rw [through_def, through_def]
  refine Finset.card_equiv Fin.revPerm fun i ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply,
    reflect_matching_val_castAdd, le_finRotate_pow_rev_iff]

/-- Cutting the bottom half of a horizontally reflected Temperley–Lieb diagram reflects the bottom
half of the original diagram. -/
@[scoped simp]
theorem bottomHalf_reflect_val {n m : ℕ} (D : TLDiagram n m) :
    (TauCeti.TLDiagram.reflect n m D).bottomHalf.val =
      (PaperLib.HalfDiagram.reflect n D.through D.bottomHalf).val := by
  apply Equiv.ext
  intro i
  rw [bottomHalf_apply, PaperLib.HalfDiagram.val_reflect, Equiv.permCongr_apply, Fin.revPerm_symm,
    Fin.revPerm_apply, Fin.revPerm_apply, bottomHalf_apply]
  by_cases h : (D.matching.1.val ((Fin.rev i).castAdd m) : ℕ) < n
  · set j : Fin n := ⟨D.matching.1.val ((Fin.rev i).castAdd m), h⟩
    have hj : D.matching.1.val ((Fin.rev i).castAdd m) = j.castAdd m := Fin.ext rfl
    have href : (TauCeti.TLDiagram.reflect n m D).matching.1.val (i.castAdd m) =
        (Fin.rev j).castAdd m := by
      rw [reflect_matching_val_castAdd, hj, finRotate_pow_rev_castAdd]
    have hlt : ((TauCeti.TLDiagram.reflect n m D).matching.1.val (i.castAdd m) : ℕ) < n := by
      rw [href, Fin.val_castAdd]
      exact (Fin.rev j).isLt
    rw [dite_eq_left hlt, dite_eq_left h]
    apply Fin.ext
    rw [Fin.val_mk, href, Fin.val_castAdd]
  · have hge : n ≤ ((TauCeti.TLDiagram.reflect n m D).matching.1.val (i.castAdd m) : ℕ) := by
      rw [reflect_matching_val_castAdd, le_finRotate_pow_rev_iff]
      exact not_lt.mp h
    rw [dite_eq_right (not_lt.mpr hge), dite_eq_right h, Fin.rev_rev]

/-- Cutting the top half of a horizontally reflected Temperley–Lieb diagram reflects the top half
of the original diagram. -/
@[scoped simp]
theorem topHalf_reflect_val {n m : ℕ} (D : TLDiagram n m) :
    (TauCeti.TLDiagram.reflect n m D).topHalf.val =
      (PaperLib.HalfDiagram.reflect m D.through D.topHalf).val := by
  rw [topHalf_val, ← reflect_verticalReflect, bottomHalf_reflect_val,
    PaperLib.HalfDiagram.val_reflect, ← topHalf_val, ← PaperLib.HalfDiagram.val_reflect]

end PaperLib.TLDiagram

namespace PaperLib.HalfDiagram

open TauCeti
open TauCeti.HalfDiagram

/-! ### The defect barrier theorem and extremal defects -/

private theorem apply_lt_of_lt_of_defect {n k : ℕ} {D : HalfDiagram n k} {i d : Fin n}
    (hd : D.val d = d) (hi : i < d) : D.val i < d := by
  obtain ⟨hinv, _, hdef⟩ := Perm.isHalfDiagram_iff.mp D.property.1
  by_contra hge
  rcases (not_lt.mp hge).eq_or_lt with heq | hgt
  · have hdi : d = i := by rw [← hd, heq, hinv]
    exact hi.ne' hdi
  · exact hdef hi hgt hd

private theorem lt_apply_of_lt_of_defect {n k : ℕ} {D : HalfDiagram n k} {i d : Fin n}
    (hd : D.val d = d) (hi : d < i) : d < D.val i := by
  obtain ⟨hinv, _, hdef⟩ := Perm.isHalfDiagram_iff.mp D.property.1
  by_contra hle
  rcases (not_lt.mp hle).eq_or_lt with heq | hlt
  · have hid : i = d := by rw [← hinv i, heq, hd]
    exact hi.ne' hid
  · exact hdef hlt (by rwa [hinv i]) hd

/-- **Defect barrier theorem (left side).** In a half-diagram, the partner of a point `i` lies
strictly to the left of a defect `d` if and only if `i` itself lies strictly to the left of `d`. -/
theorem lt_iff_apply_lt_of_defect {n k : ℕ} {D : HalfDiagram n k} {i d : Fin n}
    (hd : D.val d = d) : D.val i < d ↔ i < d := by
  obtain ⟨hinv, _, _⟩ := Perm.isHalfDiagram_iff.mp D.property.1
  refine ⟨fun h ↦ ?_, apply_lt_of_lt_of_defect hd⟩
  simpa [hinv i] using apply_lt_of_lt_of_defect hd h

/-- **Defect barrier theorem (right side).** In a half-diagram, the partner of a point `i` lies
strictly to the right of a defect `d` if and only if `i` itself lies strictly to the right of
`d`. -/
theorem gt_iff_lt_apply_of_defect {n k : ℕ} {D : HalfDiagram n k} {i d : Fin n}
    (hd : D.val d = d) : d < D.val i ↔ d < i := by
  obtain ⟨hinv, _, _⟩ := Perm.isHalfDiagram_iff.mp D.property.1
  refine ⟨fun h ↦ ?_, lt_apply_of_lt_of_defect hd⟩
  simpa [hinv i] using lt_apply_of_lt_of_defect hd h

/-- The **leftmost defect** of a half-diagram with at least one defect. -/
def leftmostDefect {n k : ℕ} (D : HalfDiagram n (k + 1)) : Fin n :=
  ({i : Fin n | D.val i = i} : Finset (Fin n)).min'
    (Finset.card_pos.mp (D.property.2.symm ▸ k.succ_pos))

/-- Defining formula for `PaperLib.HalfDiagram.leftmostDefect` as the minimum of the defect finset.
-/
theorem leftmostDefect_def {n k : ℕ} (D : HalfDiagram n (k + 1)) :
    leftmostDefect D = ({i : Fin n | D.val i = i} : Finset (Fin n)).min'
      (Finset.card_pos.mp (D.property.2.symm ▸ k.succ_pos)) :=
  (rfl)

/-- The leftmost defect of a half-diagram is fixed by its underlying involution. -/
@[simp, grind =]
theorem val_leftmostDefect {n k : ℕ} (D : HalfDiagram n (k + 1)) :
    D.val (leftmostDefect D) = leftmostDefect D := by
  have h := Finset.min'_mem ({i : Fin n | D.val i = i} : Finset (Fin n))
    (Finset.card_pos.mp (D.property.2.symm ▸ k.succ_pos))
  exact (Finset.mem_filter.mp h).2

/-- The leftmost defect lies weakly to the left of every defect. -/
theorem leftmostDefect_le {n k : ℕ} (D : HalfDiagram n (k + 1)) {i : Fin n} (hi : D.val i = i) :
    leftmostDefect D ≤ i :=
  Finset.min'_le ({x : Fin n | D.val x = x} : Finset (Fin n)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

/-- A defect lying weakly to the left of every defect is the leftmost defect. -/
theorem eq_leftmostDefect {n k : ℕ} (D : HalfDiagram n (k + 1)) {j : Fin n} (hj : D.val j = j)
    (h : ∀ i, D.val i = i → j ≤ i) : j = leftmostDefect D :=
  le_antisymm (h _ (val_leftmostDefect D)) (leftmostDefect_le D hj)

/-- Reversing the rightmost defect of `D` yields the leftmost defect of the horizontally reflected
half-diagram. -/
@[scoped simp]
theorem rev_rightmostDefect {n k : ℕ} (D : HalfDiagram n (k + 1)) :
    Fin.rev (rightmostDefect D) = leftmostDefect (reflect n (k + 1) D) := by
  refine eq_leftmostDefect (reflect n (k + 1) D) ?_ fun i hi ↦ ?_
  · rw [reflect_val_apply, val_rightmostDefect]
  · rw [reflect_def] at hi
    have hfix : D.val (Fin.rev i) = Fin.rev i := by simpa using congrArg Fin.rev hi
    exact Fin.rev_le_iff.mpr (le_rightmostDefect D hfix)

/-- Reversing the leftmost defect of `D` yields the rightmost defect of the horizontally reflected
half-diagram. -/
@[simp]
theorem rev_leftmostDefect {n k : ℕ} (D : HalfDiagram n (k + 1)) :
    Fin.rev (leftmostDefect D) = rightmostDefect (reflect n (k + 1) D) := by
  have h := congrArg Fin.rev (rev_rightmostDefect (reflect n (k + 1) D))
  rwa [Fin.rev_rev, reflect_reflect, eq_comm] at h

/-- **Leftmost defect parity.** The `0`-based index of the leftmost defect of any half-diagram
with at least one defect is even, since the points strictly to its left are paired by arcs among
themselves. -/
theorem even_val_leftmostDefect {n k : ℕ} (D : HalfDiagram n (k + 1)) :
    Even (leftmostDefect D : ℕ) := by
  obtain ⟨hinv, _, _⟩ := Perm.isHalfDiagram_iff.mp D.property.1
  let d := leftmostDefect D
  let f : Finset.Iio d → Finset.Iio d := fun x ↦
    ⟨D.val x.1, Finset.mem_Iio.mpr
      ((lt_iff_apply_lt_of_defect (val_leftmostDefect D)).mpr (Finset.mem_Iio.mp x.2))⟩
  have hf_inv : Function.Involutive f := fun x ↦ Subtype.ext (hinv x.1)
  have hf_ne : ∀ x : Finset.Iio d, f x ≠ x := fun x hx ↦
    (not_le_of_gt (Finset.mem_Iio.mp x.2)) (leftmostDefect_le D (congrArg Subtype.val hx))
  have heven := even_card_of_nonempty_perfectMatching (Finset.Iio d)
    ⟨PerfectMatching.ofInvolutive hf_inv hf_ne⟩
  rwa [Fintype.card_coe, Fin.card_Iio] at heven

/-- **Rightmost defect parity.** The number `n - 1 - rightmostDefect D` of points strictly to the
right of the rightmost defect is even (note `(rightmostDefect D : ℕ) < n`, so `1 ≤ n` and the
subtraction is exact). -/
theorem even_sub_val_rightmostDefect {n k : ℕ} (D : HalfDiagram n (k + 1)) :
    Even (n - 1 - (rightmostDefect D : ℕ)) := by
  have h := even_val_leftmostDefect (reflect n (k + 1) D)
  rw [← rev_rightmostDefect, Fin.val_rev] at h
  convert h using 1
  omega

/-! ### Horizontal juxtaposition -/

/-- **Horizontal juxtaposition** of half-diagrams: place `D₁` on the first `n₁` points and `D₂`,
shifted by `n₁`, on the remaining `n₂` points. -/
def append {n₁ k₁ n₂ k₂ : ℕ} (D₁ : HalfDiagram n₁ k₁) (D₂ : HalfDiagram n₂ k₂) :
    HalfDiagram (n₁ + n₂) (k₁ + k₂) := by
  let σ : Perm (Fin (n₁ + n₂)) := finSumFinEquiv.permCongr (D₁.val.sumCongr D₂.val)
  have hcast : ∀ i : Fin n₁, σ (Fin.castAdd n₂ i) = Fin.castAdd n₂ (D₁.val i) := fun i ↦ by
    simp [σ]
  have hnat : ∀ j : Fin n₂, σ (Fin.natAdd n₁ j) = Fin.natAdd n₁ (D₂.val j) := fun j ↦ by
    simp [σ]
  obtain ⟨hinv₁, hnc₁, hdef₁⟩ := Perm.isHalfDiagram_iff.mp D₁.property.1
  obtain ⟨hinv₂, hnc₂, hdef₂⟩ := Perm.isHalfDiagram_iff.mp D₂.property.1
  refine ⟨σ, Perm.isHalfDiagram_iff.mpr ⟨?_, Perm.isNoncrossingMatching_iff.mpr ?_, ?_⟩, ?_⟩
  · intro x
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
    · rw [hcast, hcast, hinv₁]
    · rw [hnat, hnat, hinv₂]
  · intro a b hab hba hlt
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left i' =>
        simp only [hcast, Fin.lt_def, Fin.val_castAdd] at hab hba hlt
        exact Perm.isNoncrossingMatching_iff.mp hnc₁ (Fin.lt_def.mpr hab) (Fin.lt_def.mpr hba)
          (Fin.lt_def.mpr hlt)
      | right j' =>
        simp only [hcast, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hba
        have := (D₁.val i).isLt
        omega
    | right j =>
      induction b using Fin.addCases with
      | left i' =>
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hab
        have := i'.isLt
        omega
      | right j' =>
        simp only [hnat, Fin.lt_def, Fin.val_natAdd] at hab hba hlt
        have hjj' : j < j' := Fin.lt_def.mpr (by omega)
        have hj'd : j' < D₂.val j := Fin.lt_def.mpr (by omega)
        have hdd' : D₂.val j < D₂.val j' := Fin.lt_def.mpr (by omega)
        exact Perm.isNoncrossingMatching_iff.mp hnc₂ hjj' hj'd hdd'
  · intro a x hax hxa hx
    induction a using Fin.addCases with
    | left i =>
      induction x using Fin.addCases with
      | left i' =>
        simp only [hcast, Fin.lt_def, Fin.val_castAdd] at hax hxa
        exact hdef₁ (Fin.lt_def.mpr hax) (Fin.lt_def.mpr hxa)
          (Fin.castAdd_injective _ _ (hcast i' ▸ hx))
      | right j' =>
        simp only [hcast, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hxa
        have := (D₁.val i).isLt
        omega
    | right j =>
      induction x using Fin.addCases with
      | left i' =>
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hax
        have := i'.isLt
        omega
      | right j' =>
        simp only [hnat, Fin.lt_def, Fin.val_natAdd] at hax hxa
        exact hdef₂ (a := j) (x := j') (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
          (Fin.natAdd_injective _ _ (hnat j' ▸ hx))
  · have hcard : #{x : Fin (n₁ + n₂) | σ x = x} =
        #{i : Fin n₁ | D₁.val i = i} + #{j : Fin n₂ | D₂.val j = j} := by
      simp only [Finset.card_filter]
      rw [Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ ?_
      · simp [hcast, (Fin.castAdd_injective _ _).eq_iff]
      · simp [hnat, (Fin.natAdd_injective _ _).eq_iff]
    rw [hcard, D₁.property.2, D₂.property.2]

/-- Permutation-level defining formula for `PaperLib.HalfDiagram.append`. -/
theorem append_def {n₁ k₁ n₂ k₂ : ℕ} (D₁ : HalfDiagram n₁ k₁) (D₂ : HalfDiagram n₂ k₂) :
    (append D₁ D₂).val = finSumFinEquiv.permCongr (D₁.val.sumCongr D₂.val) :=
  (rfl)

/-- Juxtaposition preserves partners in the left block. -/
@[simp, grind =]
theorem append_val_castAdd {n₁ k₁ n₂ k₂ : ℕ} (D₁ : HalfDiagram n₁ k₁) (D₂ : HalfDiagram n₂ k₂)
    (i : Fin n₁) :
    (append D₁ D₂).val (Fin.castAdd n₂ i) = Fin.castAdd n₂ (D₁.val i) := by
  simp [append_def]

/-- Juxtaposition preserves partners in the right block, shifted by `n₁`. -/
@[simp, grind =]
theorem append_val_natAdd {n₁ k₁ n₂ k₂ : ℕ} (D₁ : HalfDiagram n₁ k₁) (D₂ : HalfDiagram n₂ k₂)
    (j : Fin n₂) :
    (append D₁ D₂).val (Fin.natAdd n₁ j) = Fin.natAdd n₁ (D₂.val j) := by
  simp [append_def]

/-- Horizontal juxtaposition of half-diagrams is jointly injective in both factors. -/
theorem append_injective {n₁ k₁ n₂ k₂ : ℕ} :
    Function.Injective2 (append (n₁ := n₁) (k₁ := k₁) (n₂ := n₂) (k₂ := k₂)) := by
  intro D₁ D₁' D₂ D₂' h
  refine ⟨ext fun i ↦ ?_, ext fun j ↦ ?_⟩
  · have hi := congrArg (fun E ↦ E.val (Fin.castAdd n₂ i)) h
    simp only [append_val_castAdd] at hi
    exact Fin.castAdd_injective _ _ hi
  · have hj := congrArg (fun E ↦ E.val (Fin.natAdd n₁ j)) h
    simp only [append_val_natAdd] at hj
    exact Fin.natAdd_injective _ _ hj

/-- On defect-free half-diagrams, horizontal juxtaposition commutes with the canonical equivalence
to planar matchings. -/
theorem zeroEquivPlanarMatching_append {n₁ n₂ : ℕ} (D₁ : HalfDiagram n₁ 0)
    (D₂ : HalfDiagram n₂ 0) :
    zeroEquivPlanarMatching (n₁ + n₂) (append D₁ D₂) =
      (zeroEquivPlanarMatching n₁ D₁).append (zeroEquivPlanarMatching n₂ D₂) := by
  apply PlanarMatching.ext
  intro x
  induction x using Fin.addCases with
  | left i =>
    rw [zeroEquivPlanarMatching_apply_val, append_val_castAdd, PlanarMatching.append_val_castAdd,
      zeroEquivPlanarMatching_apply_val]
  | right j =>
    rw [zeroEquivPlanarMatching_apply_val, append_val_natAdd, PlanarMatching.append_val_natAdd,
      zeroEquivPlanarMatching_apply_val]

/-- Reflecting a juxtaposed half-diagram reverses the order of the two factors and reflects each
factor individually. -/
theorem reflect_append {n₁ k₁ n₂ k₂ : ℕ} (D₁ : HalfDiagram n₁ k₁) (D₂ : HalfDiagram n₂ k₂) :
    (reflect (n₁ + n₂) (k₁ + k₂) (append D₁ D₂)).val =
      (finCongr (Nat.add_comm n₂ n₁)).permCongr
        (append (reflect n₂ k₂ D₂) (reflect n₁ k₁ D₁)).val := by
  apply Equiv.ext
  intro x
  obtain ⟨y, rfl⟩ := Fin.revPerm.surjective x
  rw [Fin.revPerm_apply]
  induction y using Fin.addCases with
  | left i =>
    rw [reflect_val_apply, append_val_castAdd, Equiv.permCongr_apply]
    have hsymm : (finCongr (Nat.add_comm n₂ n₁)).symm (Fin.rev (Fin.castAdd n₂ i)) =
        Fin.natAdd n₂ (Fin.rev i) := by
      apply Fin.ext
      simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_rev, Fin.val_castAdd,
        Fin.val_natAdd]
      have := i.isLt
      omega
    rw [hsymm, append_val_natAdd, reflect_val_apply]
    apply Fin.ext
    simp only [finCongr_apply, Fin.val_cast, Fin.val_rev, Fin.val_castAdd, Fin.val_natAdd]
    have := (D₁.val i).isLt
    omega
  | right j =>
    rw [reflect_val_apply, append_val_natAdd, Equiv.permCongr_apply]
    have hsymm : (finCongr (Nat.add_comm n₂ n₁)).symm (Fin.rev (Fin.natAdd n₁ j)) =
        Fin.castAdd n₁ (Fin.rev j) := by
      apply Fin.ext
      simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_rev, Fin.val_natAdd,
        Fin.val_castAdd]
      have := j.isLt
      omega
    rw [hsymm, append_val_castAdd, reflect_val_apply]
    apply Fin.ext
    simp only [finCongr_apply, Fin.val_cast, Fin.val_rev, Fin.val_natAdd, Fin.val_castAdd]
    have := (D₂.val j).isLt
    omega

/-- **Splitting characterization for half-diagrams.** A half-diagram on `n₁ + n₂` points splits as
the horizontal juxtaposition of a half-diagram on `n₁` points and one on `n₂` points if and only if
its underlying involution maps the first `n₁` points into themselves. -/
theorem exists_append_iff {n₁ n₂ k : ℕ} (D : HalfDiagram (n₁ + n₂) k) :
    (∃ k₁ k₂, k₁ + k₂ = k ∧ ∃ (D₁ : HalfDiagram n₁ k₁) (D₂ : HalfDiagram n₂ k₂),
      D.val = (append D₁ D₂).val) ↔
      ∀ i : Fin n₁, (D.val (i.castAdd n₂) : ℕ) < n₁ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨k₁, k₂, _, D₁, D₂, hval⟩ i
    rw [hval, append_val_castAdd, Fin.val_castAdd]
    exact (D₁.val i).isLt
  · obtain ⟨hinv, hnc, hdef⟩ := Perm.isHalfDiagram_iff.mp D.property.1
    have hright : ∀ j : Fin n₂, n₁ ≤ (D.val (j.natAdd n₁) : ℕ) := by
      intro j
      by_contra! hlt
      have hpartner := h ⟨D.val (j.natAdd n₁), hlt⟩
      have heq : (⟨(D.val (j.natAdd n₁) : ℕ), hlt⟩ : Fin n₁).castAdd n₂ =
          D.val (j.natAdd n₁) := Fin.ext rfl
      rw [heq, hinv, Fin.val_natAdd] at hpartner
      omega
    let f₁ : Fin n₁ → Fin n₁ := fun i ↦ ⟨D.val (i.castAdd n₂), h i⟩
    let f₂ : Fin n₂ → Fin n₂ := fun j ↦
      ⟨(D.val (j.natAdd n₁) : ℕ) - n₁, by
        have := (D.val (j.natAdd n₁)).isLt
        have := hright j
        omega⟩
    have hf₁_cast : ∀ i : Fin n₁, (f₁ i).castAdd n₂ = D.val (i.castAdd n₂) :=
      fun _ ↦ Fin.ext rfl
    have hf₂_nat : ∀ j : Fin n₂, (f₂ j).natAdd n₁ = D.val (j.natAdd n₁) := fun j ↦ by
      apply Fin.ext
      simp only [f₂, Fin.val_natAdd]
      have := hright j
      omega
    have hf₁_inv : Function.Involutive f₁ := fun i ↦ Fin.castAdd_injective _ _ <| by
      rw [hf₁_cast, hf₁_cast, hinv]
    have hf₂_inv : Function.Involutive f₂ := fun j ↦ Fin.natAdd_injective _ _ <| by
      rw [hf₂_nat, hf₂_nat, hinv]
    let σ₁ : Perm (Fin n₁) := hf₁_inv.toPerm f₁
    let σ₂ : Perm (Fin n₂) := hf₂_inv.toPerm f₂
    have hσ₁_cast : Function.Semiconj (Fin.castAdd n₂) σ₁ D.val := fun i ↦ hf₁_cast i
    have hσ₂_nat : Function.Semiconj (Fin.natAdd n₁) σ₂ D.val := fun j ↦ hf₂_nat j
    have hmono₁ : StrictMono (Fin.castAdd n₂ : Fin n₁ → Fin (n₁ + n₂)) :=
      fun _ _ hab ↦ Fin.lt_def.mpr (by simpa only [Fin.val_castAdd] using Fin.lt_def.mp hab)
    have hmono₂ : StrictMono (Fin.natAdd n₁ : Fin n₂ → Fin (n₁ + n₂)) :=
      fun _ _ hab ↦ Fin.lt_def.mpr (by simp only [Fin.val_natAdd]; exact Nat.add_lt_add_left hab n₁)
    have hσ₁ : σ₁.IsHalfDiagram := by
      refine Perm.isHalfDiagram_iff.mpr ⟨hf₁_inv, hnc.of_semiconj hmono₁ hσ₁_cast, ?_⟩
      intro a x hax hxa hx
      exact hdef (hmono₁ hax) (by rw [← hσ₁_cast a]; exact hmono₁ hxa)
        (by rw [← hσ₁_cast x, hx])
    have hσ₂ : σ₂.IsHalfDiagram := by
      refine Perm.isHalfDiagram_iff.mpr ⟨hf₂_inv, hnc.of_semiconj hmono₂ hσ₂_nat, ?_⟩
      intro a x hax hxa hx
      exact hdef (hmono₂ hax) (by rw [← hσ₂_nat a]; exact hmono₂ hxa)
        (by rw [← hσ₂_nat x, hx])
    let D₁ : HalfDiagram n₁ #{i : Fin n₁ | σ₁ i = i} := ⟨σ₁, hσ₁, rfl⟩
    let D₂ : HalfDiagram n₂ #{j : Fin n₂ | σ₂ j = j} := ⟨σ₂, hσ₂, rfl⟩
    have hval : D.val = (append D₁ D₂).val := by
      apply Equiv.ext
      intro x
      induction x using Fin.addCases with
      | left i => rw [append_val_castAdd]; exact (hσ₁_cast i).symm
      | right j => rw [append_val_natAdd]; exact (hσ₂_nat j).symm
    have hk : #{i : Fin n₁ | σ₁ i = i} + #{j : Fin n₂ | σ₂ j = j} = k :=
      (append D₁ D₂).property.2.symm.trans (hval ▸ D.property.2)
    exact ⟨_, _, hk, D₁, D₂, hval⟩

/-- For every `n`, `HalfDiagram (n + 3) (n + 1)` has at least two distinct half-diagrams,
obtained by juxtaposing `PaperLib.HalfDiagram.id n` with the two single-arc half-diagrams of
`HalfDiagram 3 1`. -/
scoped instance instNontrivialAddThreeAddOne (n : ℕ) :
    Nontrivial (HalfDiagram (n + 3) (n + 1)) := by
  let D₁ : HalfDiagram 3 1 := ⟨Equiv.swap 0 1, by decide, by decide⟩
  let D₂ : HalfDiagram 3 1 := reflect 3 1 D₁
  refine ⟨⟨append (id n) D₁, append (id n) D₂, fun h ↦ ?_⟩⟩
  have hD : D₁.val 0 = D₂.val 0 :=
    congrArg (fun E : HalfDiagram 3 1 ↦ E.val 0) (append_injective h).2
  exact absurd hD (by decide)

/-- **Supermultiplicativity of half-diagram counts.** Juxtaposing half-diagrams embeds
`HalfDiagram n₁ k₁ × HalfDiagram n₂ k₂` injectively into `HalfDiagram (n₁ + n₂) (k₁ + k₂)`. -/
theorem mul_halfCount_le_halfCount_add (n₁ k₁ n₂ k₂ : ℕ) :
    halfCount n₁ k₁ * halfCount n₂ k₂ ≤ halfCount (n₁ + n₂) (k₁ + k₂) := by
  rw [← card_halfDiagram, ← card_halfDiagram, ← card_halfDiagram, ← Fintype.card_prod]
  refine Fintype.card_le_of_injective (Function.uncurry append) ?_
  rintro ⟨D₁, D₂⟩ ⟨D₁', D₂'⟩ h
  exact Prod.ext (append_injective h).1 (append_injective h).2

/-- Supermultiplicativity of `halfCount` can be strict on nonempty half-diagram spaces: for
`n₁ = 2`, `k₁ = 0`, `n₂ = 2`, `k₂ = 0`, both factors have size `1` while `halfCount 4 0 = 2`. -/
theorem exists_mul_halfCount_lt_halfCount_add :
    ∃ n₁ k₁ n₂ k₂ : ℕ, 0 < halfCount n₁ k₁ ∧ 0 < halfCount n₂ k₂ ∧
      halfCount n₁ k₁ * halfCount n₂ k₂ < halfCount (n₁ + n₂) (k₁ + k₂) := by
  have hc₁ : halfCount 2 0 = 1 := by
    rw [show (2 : ℕ) = 2 * 1 from rfl, halfCount_two_mul_zero, catalan_eq_centralBinom_div]
    decide
  have hc₂ : halfCount (2 + 2) (0 + 0) = 2 := by
    rw [show (2 : ℕ) + 2 = 2 * 2 from rfl, show (0 : ℕ) + 0 = 0 from rfl,
      halfCount_two_mul_zero, catalan_eq_centralBinom_div]
    decide
  refine ⟨2, 0, 2, 0, ?_, ?_, ?_⟩ <;> simp [hc₁, hc₂]

end PaperLib.HalfDiagram
