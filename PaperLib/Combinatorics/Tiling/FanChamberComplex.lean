/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Tiling.DelaneyDress.Symbol
public import PaperLib.Combinatorics.Enumerative.ConwayCoxeterFrieze.Basic

import PaperLib.Combinatorics.Enumerative.ConwayCoxeterFrieze.Triangulation
import PaperLib.Combinatorics.Polytope.PolygonTriangulation.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Triangulated Fan Chamber Complexes and Frieze Chamber Quiddities

This module constructs the triangulated fan chamber complex `fanChamberComplex m` of an
`(m + 3)`-gon with internal diagonal gluing and studies frieze chamber quiddities
`friezeChamberQuiddity F c` on polygonal chamber complexes together with their
Euler–Gauss–Bonnet curvature conservation law.

## Main definitions

- `PaperLib.Combinatorics.Tiling.polyVertexFin`: vertex index in `Fin (m + 3)` attached to a
  chamber of `polygonChamberComplex (m + 3)` (unfolded by `polyVertexFin_def`,
  `polyVertexFin_true`, `polyVertexFin_false`).
- `PaperLib.Combinatorics.Tiling.friezeChamberQuiddity`: triangle-incidence count (quiddity)
  assigned to each polygonal chamber by a classical frieze pattern `F` (unfolded by
  `friezeChamberQuiddity_def`).
- `PaperLib.Combinatorics.Tiling.fanChamberComplex`: explicit connected triangulated fan chamber
  complex on `Fin (m + 1) × ZMod 3 × Bool` with evaluation lemmas `fanChamberComplex_s₀`,
  `fanChamberComplex_s₁`, `fanChamberComplex_s₂_zero_of_pos`, `fanChamberComplex_s₂_zero_zero`,
  `fanChamberComplex_s₂_one`, `fanChamberComplex_s₂_two_of_lt`, `fanChamberComplex_s₂_two_last`.
- `PaperLib.Combinatorics.Tiling.fanChamberVertex`: vertex projection
  `Fin (m + 1) × ZMod 3 × Bool → Fin (m + 3)` (unfolded by `fanChamberVertex_def`).

## Main results

- **Frieze chamber quiddities and curvature conservation**: `polyVertexFin_s₁`,
  `friezeChamberQuiddity_pos`, `friezeChamberQuiddity_s₁`, `friezeChamberQuiddity_mirror_s₂`,
  `friezeChamberQuiddity_shift_one`, `sum_quiddityFin_eq`, `sum_friezeChamberQuiddity`,
  `polygonDelaneySymbol_curvature_add_quiddity_sum`, `exists_friezeChamberQuiddity_eq_one`, and
  `exists_two_friezeChamberQuiddity_eq_one`.
- **Fan chamber complex structure**: `fanChamberComplex_triangle_order_three`,
  `fanChamberComplex_isConnected`, `fanChamberVertex_s₁`, `fanChamberVertex_s₂`,
  `fanChamberVertex_ne_s₀`, and `isEmpty_delaneyEquiv_polygon_cuspPolygon_five`.

## References

- A. W. M. Dress, *Presentations of discrete groups, acting on simply connected manifolds, in terms
  of parametrized systems of Coxeter matrices—A systematic approach*, Advances in Mathematics 63
  (1987), 196–212.
- O. Delgado-Friedrichs, *Data structures and algorithms for tilings I*, Theoretical Computer
  Science 303 (2003), 431–445.
- V. A. Blatov, M. O'Keeffe, and D. M. Proserpio, *Vertex-, face-, point-, Schläfli-, and
  Delaney-symbols in nets, polyhedra and tilings: recommended terminology*, CrystEngComm 12 (2010),
  44–48.
- J. H. Conway and H. S. M. Coxeter, *Triangulated polygons and frieze patterns*, The Mathematical
  Gazette 57 (1973), 87–94 and 175–183.
- R. P. Stanley, *Catalan Numbers*, Cambridge University Press, 2015, Chapter 1.

## Tags

Delaney-Dress symbol, chamber complex, polygon triangulation, frieze quiddity, Euler curvature
-/

public section

namespace PaperLib.Combinatorics.Tiling

open PaperLib

section FriezeChamberQuiddity

/-- Canonical vertex index in `Fin (m + 3)` attached to a chamber `c : ZMod (m + 3) × Bool` of
an `(m + 3)`-gon. -/
def polyVertexFin (m : ℕ) (c : ZMod (m + 3) × Bool) : Fin (m + 3) :=
  ⟨(if c.2 then c.1 + 1 else c.1).val, ZMod.val_lt _⟩

/-- Definitional unfolding of `polyVertexFin`. -/
lemma polyVertexFin_def (m : ℕ) (c : ZMod (m + 3) × Bool) :
    polyVertexFin m c = ⟨(if c.2 then c.1 + 1 else c.1).val, ZMod.val_lt _⟩ := by
  unfold polyVertexFin; rfl

/-- Evaluation of `polyVertexFin` on `(i, true)`. -/
@[simp] lemma polyVertexFin_true (m : ℕ) (i : ZMod (m + 3)) :
    polyVertexFin m (i, true) = ⟨(i + 1).val, ZMod.val_lt _⟩ := by rw [polyVertexFin_def]; rfl

/-- Evaluation of `polyVertexFin` on `(i, false)`. -/
@[simp] lemma polyVertexFin_false (m : ℕ) (i : ZMod (m + 3)) :
    polyVertexFin m (i, false) = ⟨i.val, ZMod.val_lt _⟩ := by
  rw [polyVertexFin_def]; rfl

/-- `polyVertexFin` is invariant under the corner-step involution `s₁` of
`polygonChamberComplex (m + 3)`. -/
theorem polyVertexFin_s₁ (m : ℕ) (c : ZMod (m + 3) × Bool) :
    polyVertexFin m ((ChamberComplex.polygonChamberComplex (m + 3)).s₁ c) =
      polyVertexFin m c := by
  rcases c with ⟨i, b⟩
  cases b
  · change polyVertexFin m (i - 1, true) = polyVertexFin m (i, false)
    rw [polyVertexFin_true, polyVertexFin_false, sub_add_cancel]
  · change polyVertexFin m (i + 1, false) = polyVertexFin m (i, true)
    rw [polyVertexFin_false, polyVertexFin_true]

private lemma zmodFin_add_one {m : ℕ} (i : ZMod (m + 3)) :
    (⟨(i + 1).val, ZMod.val_lt _⟩ : Fin (m + 3)) = ⟨i.val, ZMod.val_lt _⟩ + 1 := by
  apply Fin.ext
  have h1 : (1 : ZMod (m + 3)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_eq_of_lt (by omega : 1 < m + 3)
  have hfin1 : (1 : Fin (m + 3)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < m + 3)
  change (i + 1).val = (i.val + (1 : Fin (m + 3)).val) % (m + 3)
  rw [ZMod.val_add, h1, hfin1]

private def zmodFinEquiv (m : ℕ) : ZMod (m + 3) ≃ Fin (m + 3) where
  toFun i := ⟨i.val, ZMod.val_lt i⟩
  invFun v := (v.val : ZMod (m + 3))
  left_inv i := by simp
  right_inv v := by
    ext
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt v.isLt]

/-- Vertex-triangle count (quiddity) assigned to a chamber `c` of the `(m + 3)`-gon via a
classical frieze `F : ClassicalFrieze m`, equal to `F.quiddityFin (polyVertexFin m c - 1)`. -/
def friezeChamberQuiddity {m : ℕ} (F : Combinatorics.ClassicalFrieze m)
    (c : ZMod (m + 3) × Bool) : ℤ :=
  F.quiddityFin (polyVertexFin m c - 1)

/-- Definitional unfolding of `friezeChamberQuiddity`. -/
lemma friezeChamberQuiddity_def {m : ℕ} (F : Combinatorics.ClassicalFrieze m)
    (c : ZMod (m + 3) × Bool) :
    friezeChamberQuiddity F c = F.quiddityFin (polyVertexFin m c - 1) := by
  unfold friezeChamberQuiddity; rfl

/-- Every chamber quiddity value is strictly positive. -/
theorem friezeChamberQuiddity_pos {m : ℕ} (F : Combinatorics.ClassicalFrieze m)
    (c : ZMod (m + 3) × Bool) : 0 < friezeChamberQuiddity F c := by
  rw [friezeChamberQuiddity_def, Combinatorics.ClassicalFrieze.quiddityFin_def]
  exact F.quiddity_pos _

/-- `friezeChamberQuiddity` is invariant under the corner-step involution `s₁`. -/
theorem friezeChamberQuiddity_s₁ {m : ℕ} (F : Combinatorics.ClassicalFrieze m)
    (c : ZMod (m + 3) × Bool) :
    friezeChamberQuiddity F ((ChamberComplex.polygonChamberComplex (m + 3)).s₁ c) =
      friezeChamberQuiddity F c := by
  rw [friezeChamberQuiddity_def, friezeChamberQuiddity_def, polyVertexFin_s₁]

/-- `friezeChamberQuiddity` is invariant under the mirror `s₂`-involution on
`mirrorPolygonChamberComplex (m + 3)`. -/
theorem friezeChamberQuiddity_mirror_s₂ {m : ℕ} (F : Combinatorics.ClassicalFrieze m)
    (c : ZMod (m + 3) × Bool) :
    friezeChamberQuiddity F ((ChamberComplex.mirrorPolygonChamberComplex (m + 3)).s₂ c) =
      friezeChamberQuiddity F c :=
  rfl

/-- Applying the polygonal tile monodromy `s₀ * s₁` at `(i, true)` shifts the chamber quiddity
equivalently to `F.shift 1`. -/
theorem friezeChamberQuiddity_shift_one {m : ℕ} (F : Combinatorics.ClassicalFrieze m)
    (i : ZMod (m + 3)) :
    friezeChamberQuiddity F
        (((ChamberComplex.polygonChamberComplex (m + 3)).s₀ *
          (ChamberComplex.polygonChamberComplex (m + 3)).s₁) (i, true)) =
      friezeChamberQuiddity (F.shift 1) (i, true) := by
  have hact : ((ChamberComplex.polygonChamberComplex (m + 3)).s₀ *
      (ChamberComplex.polygonChamberComplex (m + 3)).s₁) (i, true) = (i + 1, true) := by
    change (ChamberComplex.polyS₀ (m + 3)) (ChamberComplex.polyS₁ (m + 3) (i, true)) = _
    rfl
  rw [hact, friezeChamberQuiddity_def, friezeChamberQuiddity_def, polyVertexFin_true,
    polyVertexFin_true, zmodFin_add_one (i + 1)]
  have h1 : (⟨1, by omega⟩ : Fin (m + 3)) = 1 := by
    ext
    change 1 = 1 % (m + 3)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hsh := Combinatorics.ClassicalFrieze.quiddityFin_shift F
    (⟨(i + 1).val, ZMod.val_lt _⟩ - 1) ⟨1, by omega⟩
  rw [Nat.cast_one, h1] at hsh
  rw [hsh]
  congr 1
  abel

/-- Sum of one period of frieze quiddities equals `3 * (m + 1)`. -/
theorem sum_quiddityFin_eq {m : ℕ} (F : Combinatorics.ClassicalFrieze m) :
    ∑ i : Fin (m + 3), F.quiddityFin i = 3 * ((m : ℤ) + 1) := by
  have hq : ∀ i : Fin (m + 3),
      F.quiddityFin i = (F.toTriangulation.triangleCount (i + 1) : ℤ) :=
    F.quiddityFin_eq_triangleCount
  simp_rw [hq]
  have heq : (∑ i : Fin (m + 3), (F.toTriangulation.triangleCount (i + 1) : ℤ)) =
      ∑ v : Fin (m + 3), (F.toTriangulation.triangleCount v : ℤ) :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin (m + 3))) _ _ (fun _ ↦ rfl)
  rw [heq, ← Nat.cast_sum, PolygonTriangulation.sum_triangleCount_of_three_le (by omega)]
  push_cast
  ring

/-- Sum of `friezeChamberQuiddity F c` over all `2 * (m + 3)` polygonal chambers equals
`6 * (m + 1)`. -/
theorem sum_friezeChamberQuiddity {m : ℕ} (F : Combinatorics.ClassicalFrieze m) :
    ∑ c : ZMod (m + 3) × Bool, friezeChamberQuiddity F c = 6 * ((m : ℤ) + 1) := by
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ i : ZMod (m + 3),
      (∑ b : Bool, friezeChamberQuiddity F (i, b)) =
        friezeChamberQuiddity F (i, false) + friezeChamberQuiddity F (i, true) := fun i ↦ by
    rw [Fintype.sum_bool, add_comm]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hfalse : (∑ i : ZMod (m + 3), friezeChamberQuiddity F (i, false)) =
      ∑ v : Fin (m + 3), F.quiddityFin v := by
    refine Fintype.sum_equiv ((zmodFinEquiv m).trans (Equiv.subRight (1 : Fin (m + 3))))
      _ _ fun i ↦ ?_
    rw [friezeChamberQuiddity_def, polyVertexFin_false]
    rfl
  have htrue : (∑ i : ZMod (m + 3), friezeChamberQuiddity F (i, true)) =
      ∑ v : Fin (m + 3), F.quiddityFin v := by
    refine Fintype.sum_equiv (zmodFinEquiv m) _ _ fun i ↦ ?_
    rw [friezeChamberQuiddity_def, polyVertexFin_true, zmodFin_add_one i, add_sub_cancel_right]
    rfl
  rw [hfalse, htrue, sum_quiddityFin_eq]
  ring

/-- **Euler–Gauss–Bonnet Curvature Conservation**: twice the Delaney–Dress curvature of the
`(m + 3)`-gon plus one-third of the frieze quiddity sum equals `2`. -/
theorem polygonDelaneySymbol_curvature_add_quiddity_sum {m : ℕ}
    (F : Combinatorics.ClassicalFrieze m) :
    2 * (DelaneySymbol.polygonDelaneySymbol (m + 3)).curvature +
      (∑ i : Fin (m + 3), (F.quiddityFin i : ℚ)) / 3 = 2 := by
  have hcurv := DelaneySymbol.curvature_polygonDelaneySymbol (m + 3)
  have hsum : (∑ i : Fin (m + 3), (F.quiddityFin i : ℚ)) = 3 * ((m : ℚ) + 1) := by
    exact_mod_cast sum_quiddityFin_eq F
  rw [hcurv, hsum]; push_cast; ring

private lemma polyVertexFin_natCast_succ (m : ℕ) (i : Fin (m + 3)) :
    polyVertexFin m (((i + 1).val : ZMod (m + 3)), false) = i + 1 := by
  rw [polyVertexFin_false]
  exact Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt (i + 1).isLt])

/-- Every frieze pattern on an `(m + 3)`-gon has at least one ear chamber of quiddity `1`. -/
theorem exists_friezeChamberQuiddity_eq_one {m : ℕ} (F : Combinatorics.ClassicalFrieze m) :
    ∃ c : ZMod (m + 3) × Bool, friezeChamberQuiddity F c = 1 := by
  obtain ⟨i, hi⟩ := F.exists_quiddityFin_eq_one
  refine ⟨(((i + 1).val : ZMod (m + 3)), false), ?_⟩
  rw [friezeChamberQuiddity_def, polyVertexFin_natCast_succ, add_sub_cancel_right]
  exact hi

/-- For `1 ≤ m` (at least a quadrilateral), every frieze pattern admits two ear chambers with
distinct vertices and quiddity `1`. -/
theorem exists_two_friezeChamberQuiddity_eq_one {m : ℕ} (F : Combinatorics.ClassicalFrieze m)
    (hm : 1 ≤ m) :
    ∃ c₁ c₂ : ZMod (m + 3) × Bool,
      polyVertexFin m c₁ ≠ polyVertexFin m c₂ ∧
        friezeChamberQuiddity F c₁ = 1 ∧ friezeChamberQuiddity F c₂ = 1 := by
  obtain ⟨i, j, hij, hi, hj⟩ := F.exists_two_quiddityFin_eq_one hm
  refine ⟨(((i + 1).val : ZMod (m + 3)), false),
    (((j + 1).val : ZMod (m + 3)), false), ?_, ?_, ?_⟩
  · rw [polyVertexFin_natCast_succ, polyVertexFin_natCast_succ]
    exact fun h ↦ hij (add_right_cancel h)
  · rw [friezeChamberQuiddity_def, polyVertexFin_natCast_succ, add_sub_cancel_right]
    exact hi
  · rw [friezeChamberQuiddity_def, polyVertexFin_natCast_succ, add_sub_cancel_right]
    exact hj

end FriezeChamberQuiddity

section FanChamberComplex

private def fanS₀Fun (m : ℕ) (c : Fin (m + 1) × ZMod 3 × Bool) :
    Fin (m + 1) × ZMod 3 × Bool :=
  (c.1, c.2.1, !c.2.2)

private def fanS₁Fun (m : ℕ) (c : Fin (m + 1) × ZMod 3 × Bool) :
    Fin (m + 1) × ZMod 3 × Bool :=
  (c.1, ChamberComplex.polyS₁ 3 c.2)

private def fanS₂Fun (m : ℕ) (c : Fin (m + 1) × ZMod 3 × Bool) :
    Fin (m + 1) × ZMod 3 × Bool :=
  if c.2.1 = 0 then
    if _ : 0 < c.1.val then (⟨c.1.val - 1, by omega⟩, 2, !c.2.2) else c
  else if c.2.1 = 2 then
    if _ : c.1.val < m then (⟨c.1.val + 1, by omega⟩, 0, !c.2.2) else c
  else c

private lemma zmod3_cases (k : ZMod 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  revert k; decide

private lemma zmod3_two_ne_zero : (2 : ZMod 3) ≠ 0 := by decide

private lemma zmod3_one_ne_two : (1 : ZMod 3) ≠ 2 := by decide

private lemma fanS₀_involutive (m : ℕ) : Function.Involutive (fanS₀Fun m) := by
  rintro ⟨t, k, b⟩; cases b <;> rfl

private lemma fanS₁_involutive (m : ℕ) : Function.Involutive (fanS₁Fun m) := by
  rintro ⟨t, k, b⟩
  exact congrArg (t, ·) ((ChamberComplex.polygonChamberComplex 3).s₁_involutive (k, b))

private lemma fanS₂_involutive (m : ℕ) : Function.Involutive (fanS₂Fun m) := by
  rintro ⟨t, k, b⟩
  have ht := t.isLt
  rcases zmod3_cases k with rfl | rfl | rfl
  · by_cases h0 : 0 < t.val
    · have h0' : t.val - 1 < m := by omega
      simp [fanS₂Fun, h0, h0', zmod3_two_ne_zero, Nat.sub_add_cancel h0]
    · simp [fanS₂Fun, h0]
  · simp [fanS₂Fun, zmod3_one_ne_two]
  · by_cases hm : t.val < m
    · have hm' : 0 < t.val + 1 := by omega
      simp [fanS₂Fun, hm, hm', zmod3_two_ne_zero]
    · simp [fanS₂Fun, hm, zmod3_two_ne_zero]

private lemma fanS₀_s₂_comm (m : ℕ) (c : Fin (m + 1) × ZMod 3 × Bool) :
    fanS₀Fun m (fanS₂Fun m c) = fanS₂Fun m (fanS₀Fun m c) := by
  rcases c with ⟨t, k, b⟩
  rcases zmod3_cases k with rfl | rfl | rfl
  · by_cases h0 : 0 < t.val <;> simp [fanS₀Fun, fanS₂Fun, h0]
  · simp [fanS₀Fun, fanS₂Fun, zmod3_one_ne_two]
  · by_cases hm : t.val < m <;> simp [fanS₀Fun, fanS₂Fun, hm, zmod3_two_ne_zero]

private lemma fanS₀_s₂_involutive (m : ℕ) :
    Function.Involutive (fun c ↦ fanS₀Fun m (fanS₂Fun m c)) := fun c ↦ by
  dsimp only
  calc fanS₀Fun m (fanS₂Fun m (fanS₀Fun m (fanS₂Fun m c)))
      = fanS₀Fun m (fanS₀Fun m (fanS₂Fun m (fanS₂Fun m c))) :=
        congrArg (fanS₀Fun m) (fanS₀_s₂_comm m (fanS₂Fun m c)).symm
    _ = c := by rw [fanS₂_involutive, fanS₀_involutive]

/-- Explicit triangulated fan chamber complex of an `(m + 3)`-gon from vertex `0`, with `m + 1`
triangles on `Fin (m + 1) × ZMod 3 × Bool`, internal diagonals glued by `s₂`, and boundary edges
fixed as mirrors. -/
def fanChamberComplex (m : ℕ) : ChamberComplex (Fin (m + 1) × ZMod 3 × Bool) where
  s₀ := ⟨fanS₀Fun m, fanS₀Fun m, fanS₀_involutive m, fanS₀_involutive m⟩
  s₁ := ⟨fanS₁Fun m, fanS₁Fun m, fanS₁_involutive m, fanS₁_involutive m⟩
  s₂ := ⟨fanS₂Fun m, fanS₂Fun m, fanS₂_involutive m, fanS₂_involutive m⟩
  s₀_involutive := fanS₀_involutive m
  s₁_involutive := fanS₁_involutive m
  s₂_involutive := fanS₂_involutive m
  s₀_s₂_involutive := fanS₀_s₂_involutive m

/-- Action of `(fanChamberComplex m).s₀` flips the chamber orientation `b ↦ !b`. -/
@[simp] lemma fanChamberComplex_s₀ (m : ℕ) (t : Fin (m + 1)) (k : ZMod 3) (b : Bool) :
    (fanChamberComplex m).s₀ (t, k, b) = (t, k, !b) := by
  unfold fanChamberComplex fanS₀Fun; rfl

/-- Action of `(fanChamberComplex m).s₁` steps around triangle `t` via `polyS₁ 3`. -/
@[simp] lemma fanChamberComplex_s₁ (m : ℕ) (t : Fin (m + 1)) (k : ZMod 3) (b : Bool) :
    (fanChamberComplex m).s₁ (t, k, b) = (t, ChamberComplex.polyS₁ 3 (k, b)) := by
  unfold fanChamberComplex fanS₁Fun; rfl

/-- Action of `(fanChamberComplex m).s₂` across an internal edge `(t, 0, b)` (`0 < t.val`). -/
lemma fanChamberComplex_s₂_zero_of_pos {m : ℕ} {t : Fin (m + 1)} (ht : 0 < t.val) (b : Bool) :
    (fanChamberComplex m).s₂ (t, 0, b) = (⟨t.val - 1, by omega⟩, 2, !b) := by
  change fanS₂Fun m (t, 0, b) = _; simp [fanS₂Fun, ht]

/-- Action of `(fanChamberComplex m).s₂` on the boundary edge `(0, 0, b)`. -/
@[simp] lemma fanChamberComplex_s₂_zero_zero (m : ℕ) (b : Bool) :
    (fanChamberComplex m).s₂ (0, 0, b) = (0, 0, b) := by
  change fanS₂Fun m (0, 0, b) = _; simp [fanS₂Fun]

/-- Action of `(fanChamberComplex m).s₂` on any outer boundary edge `(t, 1, b)`. -/
@[simp] lemma fanChamberComplex_s₂_one (m : ℕ) (t : Fin (m + 1)) (b : Bool) :
    (fanChamberComplex m).s₂ (t, 1, b) = (t, 1, b) := by
  change fanS₂Fun m (t, 1, b) = _; simp [fanS₂Fun, zmod3_one_ne_two]

/-- Action of `(fanChamberComplex m).s₂` across an internal edge `(t, 2, b)` (`t.val < m`). -/
lemma fanChamberComplex_s₂_two_of_lt {m : ℕ} {t : Fin (m + 1)} (ht : t.val < m) (b : Bool) :
    (fanChamberComplex m).s₂ (t, 2, b) = (⟨t.val + 1, by omega⟩, 0, !b) := by
  change fanS₂Fun m (t, 2, b) = _; simp [fanS₂Fun, ht, zmod3_two_ne_zero]

/-- Action of `(fanChamberComplex m).s₂` on the final boundary edge `(⟨m, _⟩, 2, b)`. -/
@[simp] lemma fanChamberComplex_s₂_two_last (m : ℕ) (b : Bool) :
    (fanChamberComplex m).s₂ (⟨m, Nat.lt_succ_self m⟩, 2, b) =
      (⟨m, Nat.lt_succ_self m⟩, 2, b) := by
  change fanS₂Fun m (⟨m, Nat.lt_succ_self m⟩, 2, b) = _; simp [fanS₂Fun, zmod3_two_ne_zero]

/-- Every tile in `fanChamberComplex m` is a triangle: `(s₀ * s₁) ^ 3 = 1`. -/
theorem fanChamberComplex_triangle_order_three (m : ℕ)
    (c : Fin (m + 1) × ZMod 3 × Bool) :
    (((fanChamberComplex m).s₀ * (fanChamberComplex m).s₁) ^ 3) c = c := by
  rcases c with ⟨t, k, b⟩
  rw [pow_succ, pow_succ, pow_one]
  change (fanChamberComplex m).s₀ ((fanChamberComplex m).s₁
    ((fanChamberComplex m).s₀ ((fanChamberComplex m).s₁
      ((fanChamberComplex m).s₀ ((fanChamberComplex m).s₁ (t, k, b)))))) = (t, k, b)
  rcases zmod3_cases k with rfl | rfl | rfl <;> cases b <;>
    simp [fanChamberComplex_s₀, fanChamberComplex_s₁,
      show ChamberComplex.polyS₁ 3 (0, false) = (2, true) from rfl,
      show ChamberComplex.polyS₁ 3 (0, true) = (1, false) from rfl,
      show ChamberComplex.polyS₁ 3 (1, false) = (0, true) from rfl,
      show ChamberComplex.polyS₁ 3 (1, true) = (2, false) from rfl,
      show ChamberComplex.polyS₁ 3 (2, false) = (1, true) from rfl,
      show ChamberComplex.polyS₁ 3 (2, true) = (0, false) from rfl]

/-- `fanChamberComplex m` is connected for every width `m : ℕ`. -/
theorem fanChamberComplex_isConnected (m : ℕ) : (fanChamberComplex m).IsConnected := by
  rw [ChamberComplex.isConnected_iff]
  have hs₀ : (fanChamberComplex m).s₀ ∈ (fanChamberComplex m).monodromyGroup :=
    Subgroup.subset_closure (by simp)
  have hs₁ : (fanChamberComplex m).s₁ ∈ (fanChamberComplex m).monodromyGroup :=
    Subgroup.subset_closure (by simp)
  have hs₂ : (fanChamberComplex m).s₂ ∈ (fanChamberComplex m).monodromyGroup :=
    Subgroup.subset_closure (by simp)
  have hlocal : ∀ (t : Fin (m + 1)) (k : ZMod 3) (b : Bool),
      ∃ g ∈ (fanChamberComplex m).monodromyGroup, g (t, 0, false) = (t, k, b) := by
    intro t k b
    rcases zmod3_cases k with rfl | rfl | rfl <;> cases b
    · exact ⟨1, (fanChamberComplex m).monodromyGroup.one_mem, rfl⟩
    · exact ⟨(fanChamberComplex m).s₀, hs₀, by simp⟩
    · refine ⟨(fanChamberComplex m).s₁ * (fanChamberComplex m).s₀,
        (fanChamberComplex m).monodromyGroup.mul_mem hs₁ hs₀, ?_⟩
      change (fanChamberComplex m).s₁ ((fanChamberComplex m).s₀ (t, 0, false)) = (t, 1, false)
      simp [show ChamberComplex.polyS₁ 3 (0, true) = (1, false) from rfl]
    · refine ⟨(fanChamberComplex m).s₀ * (fanChamberComplex m).s₁ * (fanChamberComplex m).s₀,
        (fanChamberComplex m).monodromyGroup.mul_mem
          ((fanChamberComplex m).monodromyGroup.mul_mem hs₀ hs₁) hs₀, ?_⟩
      change (fanChamberComplex m).s₀ ((fanChamberComplex m).s₁
        ((fanChamberComplex m).s₀ (t, 0, false))) = (t, 1, true)
      simp [show ChamberComplex.polyS₁ 3 (0, true) = (1, false) from rfl]
    · refine ⟨(fanChamberComplex m).s₀ * (fanChamberComplex m).s₁,
        (fanChamberComplex m).monodromyGroup.mul_mem hs₀ hs₁, ?_⟩
      change (fanChamberComplex m).s₀ ((fanChamberComplex m).s₁ (t, 0, false)) = (t, 2, false)
      simp [show ChamberComplex.polyS₁ 3 (0, false) = (2, true) from rfl]
    · exact ⟨(fanChamberComplex m).s₁, hs₁, by
        simp [show ChamberComplex.polyS₁ 3 (0, false) = (2, true) from rfl]⟩
  have hreach : ∀ (n : ℕ) (hn : n < m + 1),
      ∃ g ∈ (fanChamberComplex m).monodromyGroup,
        g (0, 0, false) = (⟨n, hn⟩, 0, false) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨1, (fanChamberComplex m).monodromyGroup.one_mem, rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨g₁, hg₁, heq₁⟩ := ih (by omega)
      obtain ⟨g₂, hg₂, heq₂⟩ := hlocal ⟨n, by omega⟩ 2 true
      refine ⟨(fanChamberComplex m).s₂ * (g₂ * g₁),
        (fanChamberComplex m).monodromyGroup.mul_mem hs₂
          ((fanChamberComplex m).monodromyGroup.mul_mem hg₂ hg₁), ?_⟩
      change (fanChamberComplex m).s₂ (g₂ (g₁ (0, 0, false))) = (⟨n + 1, hn⟩, 0, false)
      rw [heq₁, heq₂, fanChamberComplex_s₂_two_of_lt (by simpa using (by omega : n < m)) true]
      rfl
  have hfrom0 : ∀ c : Fin (m + 1) × ZMod 3 × Bool,
      ∃ g ∈ (fanChamberComplex m).monodromyGroup, g (0, 0, false) = c := by
    rintro ⟨t, k, b⟩
    obtain ⟨g₁, hg₁, heq₁⟩ := hreach t.val t.isLt
    obtain ⟨g₂, hg₂, heq₂⟩ := hlocal t k b
    refine ⟨g₂ * g₁, (fanChamberComplex m).monodromyGroup.mul_mem hg₂ hg₁, ?_⟩
    change g₂ (g₁ (0, 0, false)) = (t, k, b)
    rw [heq₁]; exact heq₂
  intro c₁ c₂
  obtain ⟨g₁, hg₁, heq₁⟩ := hfrom0 c₁
  obtain ⟨g₂, hg₂, heq₂⟩ := hfrom0 c₂
  refine ⟨g₂ * g₁⁻¹, (fanChamberComplex m).monodromyGroup.mul_mem hg₂
    ((fanChamberComplex m).monodromyGroup.inv_mem hg₁), ?_⟩
  change g₂ (g₁⁻¹ c₁) = c₂
  have hinv : g₁⁻¹ c₁ = (0, 0, false) := by
    rw [← heq₁]; exact g₁.symm_apply_apply (0, 0, false)
  rw [hinv, heq₂]

/-- Vertex projection `Fin (m + 1) × ZMod 3 × Bool → Fin (m + 3)` of the triangulated fan
chamber complex, sending triangle `t` onto vertices `(0, t + 1, t + 2)`. -/
def fanChamberVertex (m : ℕ) (c : Fin (m + 1) × ZMod 3 × Bool) : Fin (m + 3) :=
  let k := if c.2.2 then c.2.1 + 1 else c.2.1
  if k = 0 then 0
  else if k = 1 then ⟨c.1.val + 1, Nat.lt_succ_of_lt (Nat.add_lt_add_right c.1.isLt 1)⟩
  else ⟨c.1.val + 2, Nat.add_lt_add_right c.1.isLt 2⟩

/-- Definitional unfolding of `fanChamberVertex`. -/
lemma fanChamberVertex_def (m : ℕ) (c : Fin (m + 1) × ZMod 3 × Bool) :
    fanChamberVertex m c =
      let k := if c.2.2 then c.2.1 + 1 else c.2.1
      if k = 0 then 0
      else if k = 1 then ⟨c.1.val + 1, Nat.lt_succ_of_lt (Nat.add_lt_add_right c.1.isLt 1)⟩
      else ⟨c.1.val + 2, Nat.add_lt_add_right c.1.isLt 2⟩ := by
  unfold fanChamberVertex; rfl

private lemma fanChamberVertex_zero_false (m : ℕ) (t : Fin (m + 1)) :
    fanChamberVertex m (t, 0, false) = 0 := by unfold fanChamberVertex; simp

private lemma fanChamberVertex_zero_true (m : ℕ) (t : Fin (m + 1)) :
    fanChamberVertex m (t, 0, true) =
      ⟨t.val + 1, Nat.lt_succ_of_lt (Nat.add_lt_add_right t.isLt 1)⟩ := by
  unfold fanChamberVertex; simp

private lemma fanChamberVertex_one_false (m : ℕ) (t : Fin (m + 1)) :
    fanChamberVertex m (t, 1, false) =
      ⟨t.val + 1, Nat.lt_succ_of_lt (Nat.add_lt_add_right t.isLt 1)⟩ := by
  unfold fanChamberVertex; simp

private lemma fanChamberVertex_one_true (m : ℕ) (t : Fin (m + 1)) :
    fanChamberVertex m (t, 1, true) = ⟨t.val + 2, Nat.add_lt_add_right t.isLt 2⟩ := by
  unfold fanChamberVertex
  simp [show (1 + 1 : ZMod 3) ≠ 0 by decide, show (1 + 1 : ZMod 3) ≠ 1 by decide]

private lemma fanChamberVertex_two_false (m : ℕ) (t : Fin (m + 1)) :
    fanChamberVertex m (t, 2, false) = ⟨t.val + 2, Nat.add_lt_add_right t.isLt 2⟩ := by
  unfold fanChamberVertex
  simp [zmod3_two_ne_zero, show (2 : ZMod 3) ≠ 1 by decide]

private lemma fanChamberVertex_two_true (m : ℕ) (t : Fin (m + 1)) :
    fanChamberVertex m (t, 2, true) = 0 := by
  unfold fanChamberVertex; simp [show (2 + 1 : ZMod 3) = 0 by decide]

/-- `fanChamberVertex` is invariant under the corner-step involution `s₁`. -/
theorem fanChamberVertex_s₁ (m : ℕ) (c : Fin (m + 1) × ZMod 3 × Bool) :
    fanChamberVertex m ((fanChamberComplex m).s₁ c) = fanChamberVertex m c := by
  rcases c with ⟨t, k, b⟩
  rcases zmod3_cases k with rfl | rfl | rfl <;> cases b <;>
    simp only [fanChamberComplex_s₁,
      show ChamberComplex.polyS₁ 3 (0, false) = (2, true) from rfl,
      show ChamberComplex.polyS₁ 3 (0, true) = (1, false) from rfl,
      show ChamberComplex.polyS₁ 3 (1, false) = (0, true) from rfl,
      show ChamberComplex.polyS₁ 3 (1, true) = (2, false) from rfl,
      show ChamberComplex.polyS₁ 3 (2, false) = (1, true) from rfl,
      show ChamberComplex.polyS₁ 3 (2, true) = (0, false) from rfl,
      fanChamberVertex_zero_false, fanChamberVertex_zero_true, fanChamberVertex_one_false,
      fanChamberVertex_one_true, fanChamberVertex_two_false, fanChamberVertex_two_true]

/-- `fanChamberVertex` is invariant under the diagonal-gluing involution `s₂`. -/
theorem fanChamberVertex_s₂ (m : ℕ) (c : Fin (m + 1) × ZMod 3 × Bool) :
    fanChamberVertex m ((fanChamberComplex m).s₂ c) = fanChamberVertex m c := by
  rcases c with ⟨t, k, b⟩
  rcases zmod3_cases k with rfl | rfl | rfl
  · by_cases h0 : 0 < t.val
    · rw [fanChamberComplex_s₂_zero_of_pos h0]
      cases b
      · simp only [Bool.not_false, fanChamberVertex_two_true, fanChamberVertex_zero_false]
      · simp only [Bool.not_true, fanChamberVertex_two_false, fanChamberVertex_zero_true]
        exact Fin.ext (by dsimp; omega)
    · have ht0 : t = 0 := Fin.ext (by have := Nat.eq_zero_of_not_pos h0; simpa)
      subst ht0; rw [fanChamberComplex_s₂_zero_zero]
  · rw [fanChamberComplex_s₂_one]
  · by_cases hm : t.val < m
    · rw [fanChamberComplex_s₂_two_of_lt hm]
      cases b <;> simp only [Bool.not_false, Bool.not_true, fanChamberVertex_zero_false,
        fanChamberVertex_zero_true, fanChamberVertex_two_false, fanChamberVertex_two_true]
    · have htm : t = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by change t.val = m; have := t.isLt; omega)
      subst htm; rw [fanChamberComplex_s₂_two_last]

/-- Every edge of `fanChamberComplex m` joins two distinct vertices of the `(m + 3)`-gon. -/
theorem fanChamberVertex_ne_s₀ (m : ℕ) (c : Fin (m + 1) × ZMod 3 × Bool) :
    fanChamberVertex m c ≠ fanChamberVertex m ((fanChamberComplex m).s₀ c) := by
  rcases c with ⟨t, k, b⟩
  have := t.isLt
  intro h
  have hv := congrArg Fin.val h
  rcases zmod3_cases k with rfl | rfl | rfl <;> cases b <;>
    simp only [fanChamberComplex_s₀, Bool.not_false, Bool.not_true,
      fanChamberVertex_zero_false, fanChamberVertex_zero_true, fanChamberVertex_one_false,
      fanChamberVertex_one_true, fanChamberVertex_two_false, fanChamberVertex_two_true,
      Fin.val_zero] at hv <;> omega

/-- Curvature distinguishes `DelaneySymbol.polygonDelaneySymbol 5` from
`DelaneySymbol.cuspPolygonDelaneySymbol 5`, so there is no Delaney equivalence between them. -/
theorem isEmpty_delaneyEquiv_polygon_cuspPolygon_five :
    IsEmpty (DelaneyEquiv (DelaneySymbol.polygonDelaneySymbol 5)
      (DelaneySymbol.cuspPolygonDelaneySymbol 5)) := by
  refine ⟨fun e ↦ ?_⟩
  have hcurv := e.curvature_eq
  rw [DelaneySymbol.curvature_polygonDelaneySymbol 5,
    DelaneySymbol.curvature_cuspPolygonDelaneySymbol 5] at hcurv
  norm_num at hcurv

end FanChamberComplex

end PaperLib.Combinatorics.Tiling

end
