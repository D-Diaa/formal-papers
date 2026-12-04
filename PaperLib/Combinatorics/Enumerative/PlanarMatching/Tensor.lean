module

public import TauCeti.Combinatorics.PlanarMatching.Compose
public import TauCeti.Combinatorics.PlanarMatching.TLDiagram
public import TauCeti.Combinatorics.PlanarMatching.Through

import PaperLib.Combinatorics.Enumerative.PlanarMatching.Nesting
import TauCeti.Data.Fin.Basic

/-!
# Horizontal Tensor Product and Dagger Functoriality of Temperley–Lieb Diagrams

This module constructs the horizontal monoidal structure on Temperley–Lieb diagrams
`TauCeti.TLDiagram n m` and establishes its interaction with vertical composition, vertical
reflection, boundary transport, and through-strand counts.

For empty boundaries, closed loops form an additive monoid under diagram composition identified
with `ℕ` via `PaperLib.TLDiagram.zeroZeroEquivNat`. Boundary transport `TauCeti.TLDiagram.cast`
relabels diagrams along boundary-size equalities. Placing a diagram `f : TLDiagram n₁ m₁` to the
left of `g : TLDiagram n₂ m₂` yields the horizontal tensor product
`PaperLib.TLDiagram.tensor f g : TLDiagram (n₁ + n₂) (m₁ + m₂)`, constructed directly from cyclic
rotations and planar juxtaposition of `TauCeti.PlanarMatching` so that planarity is inherited
without manual case analysis on crossing chords.

We prove the intertwining formulas along the left and right boundary embeddings
`PaperLib.TLDiagram.tensorLeftIndex` and `PaperLib.TLDiagram.tensorRightIndex`, deduce the monoidal
unit, associativity, vertical-reflection, and through-strand laws, establish the planar snake
identities `PaperLib.TLDiagram.snake_left` and `PaperLib.TLDiagram.snake_right`, and prove
contravariant functoriality of `TauCeti.TLDiagram.verticalReflect` over vertical composition
(`PaperLib.TLDiagram.verticalReflect_comp`) by commuting `TauCeti.PlanarMatching.reflect` past
boundary contractions and middle gluing.

## Main declarations

- `PaperLib.PlanarMatching.reflect_contract`,
  `PaperLib.PlanarMatching.reflect_val_castSucc_eq_succ_iff`: reversing boundary order commutes
  with contracting an adjacent pair and preserves the adjacent-arc indicator.
- `PaperLib.PlanarMatching.reflect_glueMiddle`,
  `PaperLib.PlanarMatching.glueMiddleCircles_reflect`: reversing boundary order commutes with
  middle gluing and preserves closed middle circles.
- `PaperLib.TLDiagram.zeroZeroEquivNat`: equivalence `TLDiagram 0 0 ≃ ℕ` reading off loop counts.
- `PaperLib.TLDiagram.tensor`: horizontal tensor product placing `f : TLDiagram n₁ m₁` to the left
  of `g : TLDiagram n₂ m₂`.
- `PaperLib.TLDiagram.tensorLeftIndex`, `PaperLib.TLDiagram.tensorRightIndex`: boundary embeddings
  of the left and right tensor factors into `Fin ((n₁ + n₂) + (m₁ + m₂))`.
- `PaperLib.TLDiagram.tensor_matching_left`, `PaperLib.TLDiagram.tensor_matching_right`: partner
  intertwining formulas for `tensor`.
- `PaperLib.TLDiagram.tensor_id_zero`, `PaperLib.TLDiagram.id_zero_tensor`,
  `PaperLib.TLDiagram.id_tensor_id`, `PaperLib.TLDiagram.tensor_assoc`: monoidal unit, identity,
  and associativity laws for `tensor`.
- `PaperLib.TLDiagram.verticalReflect_tensor`, `PaperLib.TLDiagram.through_tensor`: compatibility
  of `tensor` with vertical reflection and through-strand counts.
- `PaperLib.TLDiagram.snake_left`, `PaperLib.TLDiagram.snake_right`: planar snake (zigzag) duality
  identities on one strand.
- `PaperLib.TLDiagram.verticalReflect_comp`: contravariant dagger functoriality of vertical
  reflection with respect to diagram composition.
- `PaperLib.TLDiagram.exists_comp_ne_comm`: non-commutativity witness for composition on
  `TLDiagram 3 3`.
-/

public section

namespace PaperLib.PlanarMatching

open Equiv Finset
open TauCeti
open TauCeti.PlanarMatching

section ReflectContract

private theorem rev_succAbove_succAbove {k : ℕ} (a : Fin (k + 1)) (i : Fin k) :
    Fin.rev (a.castSucc.succAbove (a.succAbove i)) =
      (Fin.rev a).castSucc.succAbove ((Fin.rev a).succAbove (Fin.rev i)) := by
  have hi := i.isLt
  have ha := a.isLt
  ext
  simp only [Fin.val_rev, Fin.val_succAbove, Fin.val_castSucc]
  split_ifs <;> omega

/-- Reflecting a planar matching after contracting the adjacent pair `(a, a + 1)` coincides with
contracting the reflected pair `(Fin.rev a, Fin.rev a + 1)` in the reflected matching. -/
theorem reflect_contract {k : ℕ} (x : PlanarMatching (k + 2)) (a : Fin (k + 1)) :
    reflect k (x.contract a) = (reflect (k + 2) x).contract (Fin.rev a) := by
  refine PlanarMatching.ext fun j ↦ ?_
  obtain ⟨i, rfl⟩ : ∃ i : Fin k, Fin.rev i = j := ⟨Fin.rev j, Fin.rev_rev j⟩
  apply Fin.succAbove_right_injective (p := Fin.rev a)
  apply Fin.succAbove_right_injective (p := (Fin.rev a).castSucc)
  rw [reflect_apply_val_apply, ← rev_succAbove_succAbove, succAbove_succAbove_contract_val,
    succAbove_succAbove_contract_val, ← rev_succAbove_succAbove, ← Fin.rev_succ,
    ← Fin.rev_castSucc, reflect_apply_val_apply, reflect_apply_val_apply,
    reflect_apply_val_apply]
  simp only [Fin.rev_injective.eq_iff]
  have hne : a.castSucc ≠ a.succ := Fin.castSucc_lt_succ.ne
  split_ifs with h₁ h₂ h₂
  · exact absurd (h₁.symm.trans h₂) hne
  · rfl
  · rfl
  · rfl

/-- Order-reversing reflection maps the adjacent-pair condition `x a = a + 1` to the reflected
adjacent-pair condition `(reflect (k + 2) x) (k - a) = k - a + 1`. -/
theorem reflect_val_castSucc_eq_succ_iff {k : ℕ} (x : PlanarMatching (k + 2)) (a : Fin (k + 1)) :
    (reflect (k + 2) x).1.val (Fin.rev a).castSucc = (Fin.rev a).succ ↔
      x.1.val a.castSucc = a.succ := by
  rw [← Fin.rev_succ, ← Fin.rev_castSucc, reflect_apply_val_apply,
    Fin.rev_injective.eq_iff, x.1.apply_eq_comm]

private theorem cast_contract {k k' : ℕ} (h : k = k') (x : PlanarMatching (k + 2))
    (a : Fin (k + 1)) :
    PlanarMatching.cast h (x.contract a) =
      (PlanarMatching.cast (congrArg (· + 2) h) x).contract
        (Fin.cast (congrArg (· + 1) h) a) := by
  subst h
  simp

/-- Reflecting the result of gluing `m` middle pairs of a planar matching `x` coincides, after
swapping the outer boundary counts `n` and `p`, with gluing `m` middle pairs of the reflected
matching. -/
theorem reflect_glueMiddle {n p : ℕ} (m : ℕ) (x : PlanarMatching (n + m + (m + p))) :
    PlanarMatching.cast (Nat.add_comm n p) (reflect (n + p) (glueMiddle m x)) =
      glueMiddle m (PlanarMatching.cast (by omega) (reflect (n + m + (m + p)) x)) := by
  induction m with
  | zero =>
    rw [glueMiddle_zero, glueMiddle_zero, ← cast_reflect, PlanarMatching.cast_cast,
      PlanarMatching.cast_cast]
  | succ m ih =>
    have hK : n + m + (m + p) = p + m + (m + n) := by omega
    have _h₁ : n + (m + 1) + (m + 1 + p) = n + m + (m + p) + 2 := by omega
    have _h₂ : p + (m + 1) + (m + 1 + n) = p + m + (m + n) + 2 := by omega
    have ha : Fin.cast (congrArg (· + 1) hK)
        (Fin.rev (⟨n + m, by omega⟩ : Fin (n + m + (m + p) + 1))) =
        (⟨p + m, by omega⟩ : Fin (p + m + (m + n) + 1)) := by
      ext
      simp only [Fin.val_cast, Fin.val_rev]
      omega
    rw [glueMiddle_succ, ih, glueMiddle_succ, reflect_contract, ← cast_reflect, cast_contract,
      PlanarMatching.cast_cast, PlanarMatching.cast_cast, ha]

/-- Gluing `m` middle pairs of the reflected planar matching closes the same number of circles as
gluing `m` middle pairs of the original planar matching. -/
theorem glueMiddleCircles_reflect {n p : ℕ} (m : ℕ) (x : PlanarMatching (n + m + (m + p))) :
    glueMiddleCircles m
      (PlanarMatching.cast (k' := p + m + (m + n)) (by omega)
        (reflect (n + m + (m + p)) x)) =
      glueMiddleCircles m x := by
  induction m with
  | zero =>
    rw [glueMiddleCircles_zero, glueMiddleCircles_zero]
  | succ m ih =>
    have hK : n + m + (m + p) = p + m + (m + n) := by omega
    have h₁ : n + (m + 1) + (m + 1 + p) = n + m + (m + p) + 2 := by omega
    have h₂ : p + (m + 1) + (m + 1 + n) = p + m + (m + n) + 2 := by omega
    have ha : Fin.cast (congrArg (· + 1) hK)
        (Fin.rev (⟨n + m, by omega⟩ : Fin (n + m + (m + p) + 1))) =
        (⟨p + m, by omega⟩ : Fin (p + m + (m + n) + 1)) := by
      ext
      simp only [Fin.val_cast, Fin.val_rev]
      omega
    have hcast :
        PlanarMatching.cast (k' := p + m + (m + n) + 2) h₂
          (PlanarMatching.cast (k' := p + (m + 1) + (m + 1 + n)) (by omega)
            (reflect (n + (m + 1) + (m + 1 + p)) x)) =
          PlanarMatching.cast (congrArg (· + 2) hK)
            (reflect (n + m + (m + p) + 2) (PlanarMatching.cast h₁ x)) := by
      rw [← cast_reflect, PlanarMatching.cast_cast, PlanarMatching.cast_cast]
    have hstep :
        (PlanarMatching.cast (k' := p + m + (m + n) + 2) h₂
          (PlanarMatching.cast (k' := p + (m + 1) + (m + 1 + n)) (by omega)
            (reflect (n + (m + 1) + (m + 1 + p)) x))).contract ⟨p + m, by omega⟩ =
          PlanarMatching.cast hK
            (reflect (n + m + (m + p))
              ((PlanarMatching.cast h₁ x).contract ⟨n + m, by omega⟩)) := by
      rw [reflect_contract, cast_contract, ← ha, hcast]
    have hcond :
        ((PlanarMatching.cast (k' := p + m + (m + n) + 2) h₂
            (PlanarMatching.cast (k' := p + (m + 1) + (m + 1 + n)) (by omega)
              (reflect (n + (m + 1) + (m + 1 + p)) x))).1.val ⟨p + m, by omega⟩ =
            ⟨p + m + 1, by omega⟩) ↔
          ((PlanarMatching.cast h₁ x).1.val ⟨n + m, by omega⟩ = ⟨n + m + 1, by omega⟩) := by
      rw [hcast]
      set y : PlanarMatching (n + m + (m + p) + 2) := PlanarMatching.cast h₁ x
      have hp₀ : (⟨p + m, by omega⟩ : Fin (p + m + (m + n) + 2)) =
          Fin.cast (congrArg (· + 2) hK)
            (Fin.rev (⟨n + m + 1, by omega⟩ : Fin (n + m + (m + p) + 2))) := by
        ext
        simp only [Fin.val_cast, Fin.val_rev]
        omega
      have hp₁ : (⟨p + m + 1, by omega⟩ : Fin (p + m + (m + n) + 2)) =
          Fin.cast (congrArg (· + 2) hK)
            (Fin.rev (⟨n + m, by omega⟩ : Fin (n + m + (m + p) + 2))) := by
        ext
        simp only [Fin.val_cast, Fin.val_rev]
        omega
      rw [hp₀, hp₁, cast_apply_val_apply, reflect_apply_val_apply,
        (Fin.cast_injective _).eq_iff, Fin.rev_injective.eq_iff, y.1.apply_eq_comm]
    rw [glueMiddleCircles_succ, glueMiddleCircles_succ, hstep, ih]
    simp only [hcond]

end ReflectContract

end PaperLib.PlanarMatching

namespace PaperLib.TLDiagram

open Equiv Finset
open TauCeti
open TauCeti.TLDiagram

/-! ### Empty-boundary loop monoid -/

/-- Equivalence identifying Temperley–Lieb diagrams `0 → 0` on the empty boundary with `ℕ` via
their closed-circle count. -/
def zeroZeroEquivNat : TLDiagram 0 0 ≃ ℕ where
  toFun f := f.circles
  invFun c := ⟨(TLDiagram.id 0).matching, c⟩
  left_inv f := TLDiagram.ext (PlanarMatching.ext fun a ↦ a.elim0) (rfl : f.circles = f.circles)
  right_inv _ := rfl

/-- Applying `zeroZeroEquivNat` extracts the number of closed circles. -/
@[simp, grind =]
theorem zeroZeroEquivNat_apply (f : TLDiagram 0 0) : zeroZeroEquivNat f = f.circles :=
  (rfl)

/-- Inverse formula for `zeroZeroEquivNat`, building the empty-boundary diagram with `c` circles. -/
theorem zeroZeroEquivNat_symm_apply (c : ℕ) :
    zeroZeroEquivNat.symm c = ⟨(TLDiagram.id 0).matching, c⟩ :=
  (rfl)

/-- The empty-boundary diagram `zeroZeroEquivNat.symm c` has `c` closed circles. -/
@[simp, grind =]
theorem zeroZeroEquivNat_symm_circles (c : ℕ) : (zeroZeroEquivNat.symm c).circles = c :=
  (rfl)

/-- The matching of `zeroZeroEquivNat.symm c` is the empty nested matching. -/
@[simp, grind =]
theorem zeroZeroEquivNat_symm_matching (c : ℕ) :
    (zeroZeroEquivNat.symm c).matching = PlanarMatching.nested 0 := by
  simp [zeroZeroEquivNat_symm_apply]

/-- Composing two empty-boundary Temperley–Lieb diagrams adds their closed-circle counts. -/
@[scoped grind =]
theorem circles_comp_zero (f g : TLDiagram 0 0) :
    (f.comp g).circles = f.circles + g.circles := by
  rw [circles_comp, PlanarMatching.glueMiddleCircles_zero, add_zero]

/-- Every endomorphism space `TLDiagram n n` is nontrivial, witnessed by `id n` (`0` circles) and
`⟨(id n).matching, 1⟩` (`1` circle). -/
scoped instance instNontrivialDiag (n : ℕ) : Nontrivial (TLDiagram n n) :=
  ⟨⟨TLDiagram.id n, ⟨(TLDiagram.id n).matching, 1⟩,
    fun h ↦ by simpa using congrArg TLDiagram.circles h⟩⟩

/-! ### Boundary transport -/

/-- Boundary transport preserves the number of through strands. -/
@[scoped simp]
theorem through_cast {n m n' m' : ℕ} (hn : n = n') (hm : m = m') (f : TLDiagram n m) :
    (cast hn hm f).through = f.through := by
  subst hn hm
  simp

/-! ### Horizontal tensor product -/

/-- Horizontal tensor product of Temperley–Lieb diagrams, placing `f : TLDiagram n₁ m₁` to the left
of `g : TLDiagram n₂ m₂` to form a diagram `n₁ + n₂ → m₁ + m₂`. Rotating `f` by `m₁` steps brings
its top and bottom arcs adjacent before appending `g`; rotating the combined boundary backwards by
`m₁` steps places `g`'s boundary points between the bottom and top boundaries of `f`. -/
def tensor {n₁ m₁ n₂ m₂ : ℕ} (f : TLDiagram n₁ m₁) (g : TLDiagram n₂ m₂) :
    TLDiagram (n₁ + n₂) (m₁ + m₂) where
  matching := PlanarMatching.cast (by omega)
    (((PlanarMatching.rotate ((n₁ + m₁) + (n₂ + m₂))) ^ m₁).symm
      (((PlanarMatching.rotate (n₁ + m₁) ^ m₁) f.matching).append g.matching))
  circles := f.circles + g.circles

/-- Unfolding formula for `PaperLib.TLDiagram.tensor`. -/
theorem tensor_def {n₁ m₁ n₂ m₂ : ℕ} (f : TLDiagram n₁ m₁) (g : TLDiagram n₂ m₂) :
    tensor f g =
      ⟨PlanarMatching.cast (by omega)
        (((PlanarMatching.rotate ((n₁ + m₁) + (n₂ + m₂))) ^ m₁).symm
          (((PlanarMatching.rotate (n₁ + m₁) ^ m₁) f.matching).append g.matching)),
      f.circles + g.circles⟩ :=
  (rfl)

/-- The underlying planar matching of `tensor f g` in terms of `PlanarMatching.rotate`, `append`,
and `cast`. -/
theorem matching_tensor {n₁ m₁ n₂ m₂ : ℕ} (f : TLDiagram n₁ m₁) (g : TLDiagram n₂ m₂) :
    (tensor f g).matching = PlanarMatching.cast (by omega)
      (((PlanarMatching.rotate ((n₁ + m₁) + (n₂ + m₂))) ^ m₁).symm
        (((PlanarMatching.rotate (n₁ + m₁) ^ m₁) f.matching).append g.matching)) :=
  (rfl)

/-- The horizontal tensor product adds the closed-circle counts of its two factors. -/
@[simp, grind =]
theorem circles_tensor {n₁ m₁ n₂ m₂ : ℕ} (f : TLDiagram n₁ m₁) (g : TLDiagram n₂ m₂) :
    (tensor f g).circles = f.circles + g.circles :=
  (rfl)

/-- Embedding of the `n₁ + m₁` counterclockwise boundary labels of the left factor `f` into the
`(n₁ + n₂) + (m₁ + m₂)` counterclockwise boundary labels of `tensor f g`: bottom labels `< n₁`
stay fixed, while top labels `≥ n₁` shift up by `n₂ + m₂`. -/
def tensorLeftIndex (n₁ m₁ n₂ m₂ : ℕ) (a : Fin (n₁ + m₁)) : Fin ((n₁ + n₂) + (m₁ + m₂)) :=
  ⟨if (a : ℕ) < n₁ then (a : ℕ) else (a : ℕ) + (n₂ + m₂), by
    have := a.isLt
    split_ifs <;> omega⟩

/-- Unfolding formula for `tensorLeftIndex`. -/
theorem tensorLeftIndex_def (n₁ m₁ n₂ m₂ : ℕ) (a : Fin (n₁ + m₁)) :
    tensorLeftIndex n₁ m₁ n₂ m₂ a =
      ⟨if (a : ℕ) < n₁ then (a : ℕ) else (a : ℕ) + (n₂ + m₂), by
        have := a.isLt
        split_ifs <;> omega⟩ :=
  (rfl)

/-- Underlying natural-number value of `tensorLeftIndex`. -/
@[simp, grind =]
theorem val_tensorLeftIndex (n₁ m₁ n₂ m₂ : ℕ) (a : Fin (n₁ + m₁)) :
    (tensorLeftIndex n₁ m₁ n₂ m₂ a : ℕ) =
      if (a : ℕ) < n₁ then (a : ℕ) else (a : ℕ) + (n₂ + m₂) :=
  (rfl)

/-- Embedding of the `n₂ + m₂` counterclockwise boundary labels of the right factor `g` into the
`(n₁ + n₂) + (m₁ + m₂)` counterclockwise boundary labels of `tensor f g`, shifting by `n₁`. -/
def tensorRightIndex (n₁ m₁ n₂ m₂ : ℕ) (b : Fin (n₂ + m₂)) : Fin ((n₁ + n₂) + (m₁ + m₂)) :=
  ⟨n₁ + b, by omega⟩

/-- Unfolding formula for `tensorRightIndex`. -/
theorem tensorRightIndex_def (n₁ m₁ n₂ m₂ : ℕ) (b : Fin (n₂ + m₂)) :
    tensorRightIndex n₁ m₁ n₂ m₂ b = ⟨n₁ + b, by omega⟩ :=
  (rfl)

/-- Underlying natural-number value of `tensorRightIndex`. -/
@[simp, grind =]
theorem val_tensorRightIndex (n₁ m₁ n₂ m₂ : ℕ) (b : Fin (n₂ + m₂)) :
    (tensorRightIndex n₁ m₁ n₂ m₂ b : ℕ) = n₁ + b :=
  (rfl)

private theorem rotate_pow_val_apply {k : ℕ} (j : ℕ) (x : PlanarMatching k) (u : Fin k) :
    ((PlanarMatching.rotate k ^ j) x).1.val ((finRotate k ^ j) u) =
      (finRotate k ^ j) (x.1.val u) := by
  rw [PlanarMatching.coe_rotate_pow_apply, PerfectMatching.congr_val_apply_apply]

private theorem rotate_pow_symm_val_apply {k : ℕ} (j : ℕ) (x : PlanarMatching k) (u : Fin k) :
    (((PlanarMatching.rotate k ^ j).symm x).1.val u) =
      (finRotate k ^ j).symm (x.1.val ((finRotate k ^ j) u)) := by
  apply (finRotate k ^ j).injective
  rw [Equiv.apply_symm_apply, ← rotate_pow_val_apply, Equiv.apply_symm_apply]

private theorem finRotate_pow_cast_tensorLeftIndex (n₁ m₁ n₂ m₂ : ℕ)
    (h : (n₁ + n₂) + (m₁ + m₂) = (n₁ + m₁) + (n₂ + m₂)) (a : Fin (n₁ + m₁)) :
    (finRotate ((n₁ + m₁) + (n₂ + m₂)) ^ m₁) (Fin.cast h (tensorLeftIndex n₁ m₁ n₂ m₂ a)) =
      Fin.castAdd (n₂ + m₂) ((finRotate (n₁ + m₁) ^ m₁) a) := by
  have ha := a.isLt
  ext
  rw [Fin.coe_finRotate_pow, Fin.val_cast, val_tensorLeftIndex, Fin.val_castAdd,
    Fin.coe_finRotate_pow]
  split_ifs with hlt
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [show (a : ℕ) + (n₂ + m₂) + m₁ = (a - n₁) + ((n₁ + m₁) + (n₂ + m₂)) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
      show (a : ℕ) + m₁ = (a - n₁) + (n₁ + m₁) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem finRotate_pow_cast_tensorRightIndex (n₁ m₁ n₂ m₂ : ℕ)
    (h : (n₁ + n₂) + (m₁ + m₂) = (n₁ + m₁) + (n₂ + m₂)) (b : Fin (n₂ + m₂)) :
    (finRotate ((n₁ + m₁) + (n₂ + m₂)) ^ m₁) (Fin.cast h (tensorRightIndex n₁ m₁ n₂ m₂ b)) =
      Fin.natAdd (n₁ + m₁) b := by
  have hb := b.isLt
  ext
  rw [Fin.coe_finRotate_pow, Fin.val_cast, val_tensorRightIndex, Fin.val_natAdd,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- In `tensor f g`, a boundary point coming from the left factor `f` is matched with the image
under `tensorLeftIndex` of its partner in `f`. -/
@[simp, grind =]
theorem tensor_matching_left {n₁ m₁ n₂ m₂ : ℕ} (f : TLDiagram n₁ m₁) (g : TLDiagram n₂ m₂)
    (a : Fin (n₁ + m₁)) :
    (tensor f g).matching.1.val (tensorLeftIndex n₁ m₁ n₂ m₂ a) =
      tensorLeftIndex n₁ m₁ n₂ m₂ (f.matching.1.val a) := by
  have h : (n₁ + m₁) + (n₂ + m₂) = (n₁ + n₂) + (m₁ + m₂) := by omega
  have hu : ∀ c : Fin (n₁ + m₁),
      (finRotate ((n₁ + m₁) + (n₂ + m₂)) ^ m₁).symm
          (Fin.castAdd (n₂ + m₂) ((finRotate (n₁ + m₁) ^ m₁) c)) =
        Fin.cast h.symm (tensorLeftIndex n₁ m₁ n₂ m₂ c) := fun c ↦
    (Equiv.symm_apply_eq _).mpr (finRotate_pow_cast_tensorLeftIndex n₁ m₁ n₂ m₂ h.symm c).symm
  rw [matching_tensor,
    show tensorLeftIndex n₁ m₁ n₂ m₂ a =
        Fin.cast h (Fin.cast h.symm (tensorLeftIndex n₁ m₁ n₂ m₂ a)) by simp,
    PlanarMatching.cast_apply_val_apply, rotate_pow_symm_val_apply,
    finRotate_pow_cast_tensorLeftIndex, PlanarMatching.append_val_castAdd,
    rotate_pow_val_apply, hu, Fin.cast_cast, Fin.cast_refl, id_eq]

/-- In `tensor f g`, a boundary point coming from the right factor `g` is matched with the image
under `tensorRightIndex` of its partner in `g`. -/
@[simp, grind =]
theorem tensor_matching_right {n₁ m₁ n₂ m₂ : ℕ} (f : TLDiagram n₁ m₁) (g : TLDiagram n₂ m₂)
    (b : Fin (n₂ + m₂)) :
    (tensor f g).matching.1.val (tensorRightIndex n₁ m₁ n₂ m₂ b) =
      tensorRightIndex n₁ m₁ n₂ m₂ (g.matching.1.val b) := by
  have h : (n₁ + m₁) + (n₂ + m₂) = (n₁ + n₂) + (m₁ + m₂) := by omega
  have hu : ∀ c : Fin (n₂ + m₂),
      (finRotate ((n₁ + m₁) + (n₂ + m₂)) ^ m₁).symm (Fin.natAdd (n₁ + m₁) c) =
        Fin.cast h.symm (tensorRightIndex n₁ m₁ n₂ m₂ c) := fun c ↦
    (Equiv.symm_apply_eq _).mpr (finRotate_pow_cast_tensorRightIndex n₁ m₁ n₂ m₂ h.symm c).symm
  rw [matching_tensor,
    show tensorRightIndex n₁ m₁ n₂ m₂ b =
        Fin.cast h (Fin.cast h.symm (tensorRightIndex n₁ m₁ n₂ m₂ b)) by simp,
    PlanarMatching.cast_apply_val_apply, rotate_pow_symm_val_apply,
    finRotate_pow_cast_tensorRightIndex, PlanarMatching.append_val_natAdd, hu,
    Fin.cast_cast, Fin.cast_refl, id_eq]

/-! ### Tensor product laws -/

private theorem tensorIndex_cases {n₁ m₁ n₂ m₂ : ℕ} (i : Fin ((n₁ + n₂) + (m₁ + m₂))) :
    (∃ a : Fin (n₁ + m₁), i = tensorLeftIndex n₁ m₁ n₂ m₂ a) ∨
      (∃ b : Fin (n₂ + m₂), i = tensorRightIndex n₁ m₁ n₂ m₂ b) := by
  have hi := i.isLt
  by_cases h₁ : (i : ℕ) < n₁
  · refine .inl ⟨⟨i, by omega⟩, ?_⟩
    ext
    simp [h₁]
  · by_cases h₂ : (i : ℕ) < n₁ + n₂ + m₂
    · refine .inr ⟨⟨i - n₁, by omega⟩, ?_⟩
      ext
      simp only [val_tensorRightIndex]
      omega
    · refine .inl ⟨⟨i - (n₂ + m₂), by omega⟩, ?_⟩
      ext
      simp only [val_tensorLeftIndex]
      split_ifs <;> omega

/-- The empty diagram `id 0` is a strict right unit for `tensor`. -/
@[simp]
theorem tensor_id_zero {n m : ℕ} (f : TLDiagram n m) : tensor f (TLDiagram.id 0) = f := by
  ext : 1
  · refine PlanarMatching.ext fun a ↦ ?_
    have ha : ∀ c : Fin (n + m), tensorLeftIndex n m 0 0 c = c := fun c ↦ by
      ext
      simp
    simpa only [ha] using tensor_matching_left f (TLDiagram.id 0) a
  · simp

/-- The empty diagram `id 0` is a left unit for `tensor` up to `Nat.zero_add` boundary transport. -/
@[simp]
theorem id_zero_tensor {n m : ℕ} (f : TLDiagram n m) :
    cast (Nat.zero_add n) (Nat.zero_add m) (tensor (TLDiagram.id 0) f) = f := by
  ext : 1
  · refine PlanarMatching.ext fun b ↦ ?_
    have hb : ∀ c : Fin (n + m),
        Fin.cast (congrArg₂ (· + ·) (Nat.zero_add n) (Nat.zero_add m))
          (tensorRightIndex 0 0 n m c) = c := fun c ↦ by
      ext
      simp
    have h := PlanarMatching.cast_apply_val_apply
      (congrArg₂ (· + ·) (Nat.zero_add n) (Nat.zero_add m))
      (tensor (TLDiagram.id 0) f).matching (tensorRightIndex 0 0 n m b)
    rw [matching_cast]
    simpa only [hb, tensor_matching_right] using h
  · simp

/-- Tensoring two identity diagrams yields the identity diagram on the sum of strands. -/
@[simp]
theorem id_tensor_id (n m : ℕ) :
    tensor (TLDiagram.id n) (TLDiagram.id m) = TLDiagram.id (n + m) := by
  ext : 1
  · refine PlanarMatching.ext fun i ↦ ?_
    rcases tensorIndex_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [tensor_matching_left]
      have ha := a.isLt
      ext
      simp only [val_tensorLeftIndex, matching_id, PlanarMatching.nested_val, Fin.revPerm_apply,
        Fin.val_rev]
      split_ifs <;> omega
    · rw [tensor_matching_right]
      have hb := b.isLt
      ext
      simp only [val_tensorRightIndex, matching_id, PlanarMatching.nested_val, Fin.revPerm_apply,
        Fin.val_rev]
      omega
  · simp

/-- Horizontal tensor product of Temperley–Lieb diagrams is associative up to `Nat.add_assoc`
boundary transport. -/
theorem tensor_assoc {n₁ m₁ n₂ m₂ n₃ m₃ : ℕ} (f : TLDiagram n₁ m₁) (g : TLDiagram n₂ m₂)
    (h : TLDiagram n₃ m₃) :
    cast (Nat.add_assoc n₁ n₂ n₃) (Nat.add_assoc m₁ m₂ m₃) (tensor (tensor f g) h) =
      tensor f (tensor g h) := by
  have hc : ((n₁ + n₂) + n₃) + ((m₁ + m₂) + m₃) =
      (n₁ + (n₂ + n₃)) + (m₁ + (m₂ + m₃)) :=
    congrArg₂ (· + ·) (Nat.add_assoc n₁ n₂ n₃) (Nat.add_assoc m₁ m₂ m₃)
  have hL₁ : ∀ a : Fin (n₁ + m₁),
      Fin.cast hc (tensorLeftIndex (n₁ + n₂) (m₁ + m₂) n₃ m₃ (tensorLeftIndex n₁ m₁ n₂ m₂ a)) =
        tensorLeftIndex n₁ m₁ (n₂ + n₃) (m₂ + m₃) a := fun a ↦ by
    have := a.isLt
    ext
    simp only [Fin.val_cast, val_tensorLeftIndex]
    split_ifs <;> omega
  have hL₂ : ∀ b : Fin (n₂ + m₂),
      Fin.cast hc (tensorLeftIndex (n₁ + n₂) (m₁ + m₂) n₃ m₃ (tensorRightIndex n₁ m₁ n₂ m₂ b)) =
        tensorRightIndex n₁ m₁ (n₂ + n₃) (m₂ + m₃) (tensorLeftIndex n₂ m₂ n₃ m₃ b) := fun b ↦ by
    have := b.isLt
    ext
    simp only [Fin.val_cast, val_tensorLeftIndex, val_tensorRightIndex, Nat.add_lt_add_iff_left]
    split_ifs <;> omega
  have hR : ∀ c : Fin (n₃ + m₃),
      Fin.cast hc (tensorRightIndex (n₁ + n₂) (m₁ + m₂) n₃ m₃ c) =
        tensorRightIndex n₁ m₁ (n₂ + n₃) (m₂ + m₃) (tensorRightIndex n₂ m₂ n₃ m₃ c) := fun c ↦ by
    ext
    simp only [Fin.val_cast, val_tensorRightIndex]
    omega
  ext : 1
  · rw [matching_cast]
    refine PlanarMatching.ext fun i ↦ ?_
    obtain ⟨j, rfl⟩ : ∃ j, Fin.cast hc j = i := ⟨Fin.cast hc.symm i, by simp⟩
    rw [PlanarMatching.cast_apply_val_apply]
    rcases tensorIndex_cases j with ⟨u, rfl⟩ | ⟨c, rfl⟩
    · rcases tensorIndex_cases u with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [tensor_matching_left, tensor_matching_left, hL₁, hL₁, tensor_matching_left]
      · rw [tensor_matching_left, tensor_matching_right, hL₂, hL₂, tensor_matching_right,
          tensor_matching_left]
    · rw [tensor_matching_right, hR, hR, tensor_matching_right, tensor_matching_right]
  · simp [Nat.add_assoc]

/-- Vertical reflection distributes strictly over the horizontal tensor product. -/
@[simp]
theorem verticalReflect_tensor {n₁ m₁ n₂ m₂ : ℕ} (f : TLDiagram n₁ m₁) (g : TLDiagram n₂ m₂) :
    verticalReflect (n₁ + n₂) (m₁ + m₂) (tensor f g) =
      tensor (verticalReflect n₁ m₁ f) (verticalReflect n₂ m₂ g) := by
  have hc : (n₁ + n₂) + (m₁ + m₂) = (m₁ + m₂) + (n₁ + n₂) := Nat.add_comm _ _
  have hL : ∀ a : Fin (m₁ + n₁),
      Fin.rev (Fin.cast hc.symm (tensorLeftIndex m₁ n₁ m₂ n₂ a)) =
        tensorLeftIndex n₁ m₁ n₂ m₂
          (Fin.rev (Fin.cast (Nat.add_comm n₁ m₁).symm a)) := fun a ↦ by
    have := a.isLt
    ext
    simp only [Fin.val_rev, Fin.val_cast, val_tensorLeftIndex]
    split_ifs <;> omega
  have hR : ∀ b : Fin (m₂ + n₂),
      Fin.rev (Fin.cast hc.symm (tensorRightIndex m₁ n₁ m₂ n₂ b)) =
        tensorRightIndex n₁ m₁ n₂ m₂
          (Fin.rev (Fin.cast (Nat.add_comm n₂ m₂).symm b)) := fun b ↦ by
    have := b.isLt
    ext
    simp only [Fin.val_rev, Fin.val_cast, val_tensorRightIndex]
    omega
  ext : 1
  · rw [matching_verticalReflect]
    refine PlanarMatching.ext fun i ↦ ?_
    rcases tensorIndex_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · set a' : Fin (n₁ + m₁) := Fin.rev (Fin.cast (Nat.add_comm n₁ m₁).symm a)
      have ha_eq : a = Fin.cast (Nat.add_comm n₁ m₁) (Fin.rev a') := by
        simp [a']
      rw [tensor_matching_left,
        show tensorLeftIndex m₁ n₁ m₂ n₂ a =
            Fin.cast hc (Fin.cast hc.symm (tensorLeftIndex m₁ n₁ m₂ n₂ a)) by simp,
        PlanarMatching.cast_apply_val_apply,
        show Fin.cast hc.symm (tensorLeftIndex m₁ n₁ m₂ n₂ a) =
            Fin.rev (Fin.rev (Fin.cast hc.symm (tensorLeftIndex m₁ n₁ m₂ n₂ a))) by simp,
        PlanarMatching.reflect_apply_val_apply, hL, tensor_matching_left,
        matching_verticalReflect]
      conv_rhs => rw [ha_eq, PlanarMatching.cast_apply_val_apply,
        PlanarMatching.reflect_apply_val_apply]
      have _hfa := (f.matching.1.val a').isLt
      ext
      simp only [Fin.val_cast, Fin.val_rev, val_tensorLeftIndex, a']
      split_ifs <;> omega
    · set b' : Fin (n₂ + m₂) := Fin.rev (Fin.cast (Nat.add_comm n₂ m₂).symm b)
      have hb_eq : b = Fin.cast (Nat.add_comm n₂ m₂) (Fin.rev b') := by
        simp [b']
      rw [tensor_matching_right,
        show tensorRightIndex m₁ n₁ m₂ n₂ b =
            Fin.cast hc (Fin.cast hc.symm (tensorRightIndex m₁ n₁ m₂ n₂ b)) by simp,
        PlanarMatching.cast_apply_val_apply,
        show Fin.cast hc.symm (tensorRightIndex m₁ n₁ m₂ n₂ b) =
            Fin.rev (Fin.rev (Fin.cast hc.symm (tensorRightIndex m₁ n₁ m₂ n₂ b))) by simp,
        PlanarMatching.reflect_apply_val_apply, hR, tensor_matching_right,
        matching_verticalReflect]
      conv_rhs => rw [hb_eq, PlanarMatching.cast_apply_val_apply,
        PlanarMatching.reflect_apply_val_apply]
      have _hgb := (g.matching.1.val b').isLt
      ext
      simp only [Fin.val_cast, Fin.val_rev, val_tensorRightIndex, b']
      omega
  · simp

/-- Through-strand count is additive under the horizontal tensor product. -/
@[simp, grind =]
theorem through_tensor {n₁ m₁ n₂ m₂ : ℕ} (f : TLDiagram n₁ m₁) (g : TLDiagram n₂ m₂) :
    (tensor f g).through = f.through + g.through := by
  rw [through_def, through_def, through_def, card_filter, card_filter, card_filter,
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (Fin.castAdd n₂ i).castAdd (m₁ + m₂) =
        tensorLeftIndex n₁ m₁ n₂ m₂ (i.castAdd m₁) := by
      ext
      simp [i.isLt]
    rw [hi, tensor_matching_left, val_tensorLeftIndex]
    split_ifs <;> omega
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (Fin.natAdd n₁ j).castAdd (m₁ + m₂) =
        tensorRightIndex n₁ m₁ n₂ m₂ (j.castAdd m₂) := by
      ext
      simp
    rw [hj, tensor_matching_right, val_tensorRightIndex]
    split_ifs <;> omega

/-! ### Dagger functoriality and non-commutativity of composition -/

private theorem cast_append_aux {k k' l l' : ℕ} (hk : k = k') (hl : l = l')
    (x : PlanarMatching k) (y : PlanarMatching l) :
    (PlanarMatching.cast hk x).append (PlanarMatching.cast hl y) =
      PlanarMatching.cast (congrArg₂ (· + ·) hk hl) (x.append y) := by
  subst hk hl
  simp

/-- Vertical reflection is contravariantly functorial with respect to diagram composition:
turning `f.comp g` upside down yields `(verticalReflect m p g).comp (verticalReflect n m f)`. -/
@[scoped simp]
theorem verticalReflect_comp {n m p : ℕ} (f : TLDiagram n m) (g : TLDiagram m p) :
    verticalReflect n p (f.comp g) = (verticalReflect m p g).comp (verticalReflect n m f) := by
  have happ :
      (verticalReflect m p g).matching.append (verticalReflect n m f).matching =
        PlanarMatching.cast (k' := p + m + (m + n)) (by omega)
          (PlanarMatching.reflect (n + m + (m + p)) (f.matching.append g.matching)) := by
    rw [matching_verticalReflect, matching_verticalReflect, cast_append_aux,
      PaperLib.PlanarMatching.reflect_append, PlanarMatching.cast_cast]
  ext : 1
  · rw [matching_verticalReflect, matching_comp, matching_comp, happ,
      PaperLib.PlanarMatching.reflect_glueMiddle]
  · rw [circles_verticalReflect, circles_comp, circles_comp, circles_verticalReflect,
      circles_verticalReflect, happ, PaperLib.PlanarMatching.glueMiddleCircles_reflect]
    omega

private theorem glueMiddle_val_bottom {n p : ℕ} (m : ℕ) (x : PlanarMatching (n + m + (m + p)))
    {u v : ℕ} (hu : u < n) (hv : v < n)
    (huv : x.1.val ⟨u, by omega⟩ = ⟨v, by omega⟩) :
    (PlanarMatching.glueMiddle m x).1.val ⟨u, by omega⟩ = ⟨v, by omega⟩ := by
  induction m with
  | zero =>
    rw [PlanarMatching.glueMiddle_zero]
    have hc : n + 0 + (0 + p) = n + p := by omega
    have hu_cast : (⟨u, by omega⟩ : Fin (n + p)) = Fin.cast hc ⟨u, by omega⟩ := rfl
    rw [hu_cast, PlanarMatching.cast_apply_val_apply, huv]
    rfl
  | succ m ih =>
    rw [PlanarMatching.glueMiddle_succ]
    refine ih _ ?_
    have hc : n + (m + 1) + (m + 1 + p) = n + m + (m + p) + 2 := by omega
    set y : PlanarMatching (n + m + (m + p) + 2) := PlanarMatching.cast hc x
    set a : Fin (n + m + (m + p) + 1) := ⟨n + m, by omega⟩
    have hy : y.1.val ⟨u, by omega⟩ = ⟨v, by omega⟩ := by
      have hu_cast : (⟨u, by omega⟩ : Fin (n + m + (m + p) + 2)) =
          Fin.cast hc ⟨u, by omega⟩ := rfl
      rw [hu_cast, PlanarMatching.cast_apply_val_apply, huv]
      rfl
    have hsu : a.castSucc.succAbove (a.succAbove ⟨u, by omega⟩) = ⟨u, by omega⟩ := by
      ext
      simp only [Fin.val_succAbove, Fin.val_castSucc, a]
      split_ifs <;> omega
    have hsv : a.castSucc.succAbove (a.succAbove ⟨v, by omega⟩) = ⟨v, by omega⟩ := by
      ext
      simp only [Fin.val_succAbove, Fin.val_castSucc, a]
      split_ifs <;> omega
    have hne₁ : (⟨v, by omega⟩ : Fin (n + m + (m + p) + 2)) ≠ a.castSucc := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, a] at this
      omega
    have hne₂ : (⟨v, by omega⟩ : Fin (n + m + (m + p) + 2)) ≠ a.succ := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_succ, a] at this
      omega
    apply Fin.succAbove_right_injective (p := a)
    apply Fin.succAbove_right_injective (p := a.castSucc)
    rw [PlanarMatching.succAbove_succAbove_contract_val, hsu, hsv, hy,
      ite_eq_right hne₁, ite_eq_right hne₂]

/-- Diagram composition on three strands is non-commutative: the Temperley–Lieb generators
`e₁ = tensor (cap.comp cup) (id 1)` and `e₂ = tensor (id 1) (cap.comp cup)` satisfy
`e₁.comp e₂ ≠ e₂.comp e₁`. -/
theorem exists_comp_ne_comm : ∃ f g : TLDiagram 3 3, f.comp g ≠ g.comp f := by
  let f : TLDiagram 3 3 := tensor (cap.comp cup) (TLDiagram.id 1)
  let g : TLDiagram 3 3 := tensor (TLDiagram.id 1) (cap.comp cup)
  refine ⟨f, g, fun h ↦ ?_⟩
  have hf₁ : f.matching.1.val ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    have h₁ : (⟨1, by omega⟩ : Fin 6) = tensorLeftIndex 2 2 1 1 1 := rfl
    rw [h₁, tensor_matching_left, cap_comp_cup_matching_val]
    decide
  have hg₁ : g.matching.1.val ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
    have h₁ : (⟨1, by omega⟩ : Fin 6) = tensorRightIndex 1 1 2 2 0 := rfl
    rw [h₁, tensor_matching_right, cap_comp_cup_matching_val]
    decide
  have hfg : (f.comp g).matching.1.val ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    rw [matching_comp]
    refine glueMiddle_val_bottom 3 (f.matching.append g.matching) (by omega) (by omega) ?_
    have hcast : (⟨1, by omega⟩ : Fin (3 + 3 + (3 + 3))) = Fin.castAdd (3 + 3) ⟨1, by omega⟩ := rfl
    rw [hcast, PlanarMatching.append_val_castAdd, hf₁]
    rfl
  have hgf : (g.comp f).matching.1.val ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
    rw [matching_comp]
    refine glueMiddle_val_bottom 3 (g.matching.append f.matching) (by omega) (by omega) ?_
    have hcast : (⟨1, by omega⟩ : Fin (3 + 3 + (3 + 3))) = Fin.castAdd (3 + 3) ⟨1, by omega⟩ := rfl
    rw [hcast, PlanarMatching.append_val_castAdd, hg₁]
    rfl
  have heq := congrArg (fun D : TLDiagram 3 3 ↦ D.matching.1.val ⟨1, by omega⟩) h
  rw [hfg, hgf] at heq
  exact absurd (congrArg Fin.val heq) (by decide)

/-! ### Planar snake identities -/

private theorem planarMatching_two_eq (x y : PlanarMatching 2) : x = y :=
  PlanarMatching.ext fun i ↦ by
    have hx := Fin.val_ne_iff.mpr (x.1.apply_ne i)
    have hy := Fin.val_ne_iff.mpr (y.1.apply_ne i)
    have := i.isLt
    have := (x.1.val i).isLt
    have := (y.1.val i).isLt
    ext
    omega

/-- Left planar snake (zigzag) identity: `((id 1) ⊗ cup) ≫ (cap ⊗ (id 1)) = id 1`. -/
@[simp]
theorem snake_left :
    (tensor (TLDiagram.id 1) cup).comp (tensor (n₁ := 2) cap (TLDiagram.id 1)) =
      TLDiagram.id 1 := by
  let F : TLDiagram 1 3 := tensor (TLDiagram.id 1) cup
  let G : TLDiagram 3 1 := tensor cap (TLDiagram.id 1)
  ext : 1
  · exact planarMatching_two_eq _ _
  · rw [circles_id]
    change (F.comp G).circles = 0
    have hF1 : F.matching.1.val 1 = 2 := by
      change F.matching.1.val (tensorRightIndex 1 1 0 2 0) = _
      rw [tensor_matching_right, cup_matching_val]
      decide
    have hF2 : F.matching.1.val 2 = 1 := by
      change F.matching.1.val (tensorRightIndex 1 1 0 2 1) = _
      rw [tensor_matching_right, cup_matching_val]
      decide
    have hF3 : F.matching.1.val 3 = 0 := by
      change F.matching.1.val (tensorLeftIndex 1 1 0 2 1) = _
      rw [tensor_matching_left, matching_id, PlanarMatching.nested_val]
      decide
    have hG1 : G.matching.1.val 1 = 0 := by
      change G.matching.1.val (tensorLeftIndex 2 0 1 1 1) = _
      rw [tensor_matching_left, cap_matching_val]
      decide
    let X₈ : PlanarMatching 8 := F.matching.append G.matching
    have hX1 : X₈.1.val 1 = 2 := by
      have hc : (1 : Fin 8) = Fin.castAdd 4 1 := rfl
      rw [hc, PlanarMatching.append_val_castAdd, hF1]
      rfl
    have hX2 : X₈.1.val 2 = 1 := by
      have hc : (2 : Fin 8) = Fin.castAdd 4 2 := rfl
      rw [hc, PlanarMatching.append_val_castAdd, hF2]
      rfl
    have hX3 : X₈.1.val 3 = 0 := by
      have hc : (3 : Fin 8) = Fin.castAdd 4 3 := rfl
      rw [hc, PlanarMatching.append_val_castAdd, hF3]
      rfl
    have hX5 : X₈.1.val 5 = 4 := by
      have hc : (5 : Fin 8) = Fin.natAdd 4 (1 : Fin 4) := by decide
      rw [hc, PlanarMatching.append_val_natAdd, hG1]
      rfl
    let X₆ : PlanarMatching 6 := X₈.contract 3
    have hX₆1 : X₆.1.val 1 = 2 := by
      apply Fin.succAbove_right_injective (p := (3 : Fin 7))
      apply Fin.succAbove_right_injective (p := (3 : Fin 7).castSucc)
      have h := PlanarMatching.succAbove_succAbove_contract_val X₈ 3 1
      have hs1 : (3 : Fin 7).castSucc.succAbove ((3 : Fin 7).succAbove 1) = 1 := by decide
      have hs2 : (3 : Fin 7).castSucc.succAbove ((3 : Fin 7).succAbove 2) = 2 := by decide
      dsimp only [X₆]
      rw [h, hs1, hs2, hX1]
      decide
    have hX₆2 : X₆.1.val 2 = 1 := by
      apply Fin.succAbove_right_injective (p := (3 : Fin 7))
      apply Fin.succAbove_right_injective (p := (3 : Fin 7).castSucc)
      have h := PlanarMatching.succAbove_succAbove_contract_val X₈ 3 2
      have hs1 : (3 : Fin 7).castSucc.succAbove ((3 : Fin 7).succAbove 1) = 1 := by decide
      have hs2 : (3 : Fin 7).castSucc.succAbove ((3 : Fin 7).succAbove 2) = 2 := by decide
      dsimp only [X₆]
      rw [h, hs1, hs2, hX2]
      decide
    have hX₆3 : X₆.1.val 3 = 0 := by
      apply Fin.succAbove_right_injective (p := (3 : Fin 7))
      apply Fin.succAbove_right_injective (p := (3 : Fin 7).castSucc)
      have h := PlanarMatching.succAbove_succAbove_contract_val X₈ 3 3
      have hs3 : (3 : Fin 7).castSucc.succAbove ((3 : Fin 7).succAbove 3) = 5 := by decide
      have hs0 : (3 : Fin 7).castSucc.succAbove ((3 : Fin 7).succAbove 0) = 0 := by decide
      have hc3 : (3 : Fin 7).castSucc = 3 := rfl
      have hs4 : (3 : Fin 7).succ = 4 := rfl
      dsimp only [X₆]
      rw [h, hs3, hs0, hc3, hs4, hX5, hX3]
      decide
    let X₄ : PlanarMatching 4 := X₆.contract 2
    have hX₄1 : X₄.1.val 1 = 0 := by
      apply Fin.succAbove_right_injective (p := (2 : Fin 5))
      apply Fin.succAbove_right_injective (p := (2 : Fin 5).castSucc)
      have h := PlanarMatching.succAbove_succAbove_contract_val X₆ 2 1
      have hs1 : (2 : Fin 5).castSucc.succAbove ((2 : Fin 5).succAbove 1) = 1 := by decide
      have hs0 : (2 : Fin 5).castSucc.succAbove ((2 : Fin 5).succAbove 0) = 0 := by decide
      have hc2 : (2 : Fin 5).castSucc = 2 := rfl
      have hs3 : (2 : Fin 5).succ = 3 := rfl
      dsimp only [X₄]
      rw [h, hs1, hs0, hc2, hs3, hX₆1, hX₆3]
      decide
    rw [circles_comp, show F.circles = 0 by simp [F], show G.circles = 0 by simp [G],
      PlanarMatching.glueMiddleCircles_succ, PlanarMatching.glueMiddleCircles_succ,
      PlanarMatching.glueMiddleCircles_succ, PlanarMatching.glueMiddleCircles_zero]
    simp only [PlanarMatching.cast_refl, Equiv.refl_apply, zero_add]
    change (if X₄.1.val 1 = 2 then 1 else 0) +
        (if X₆.1.val 2 = 3 then 1 else 0) +
        (if X₈.1.val 3 = 4 then 1 else 0) = 0
    simp [hX₄1, hX₆2, hX3]

/-- Right planar snake (zigzag) identity: `(cup ⊗ (id 1)) ≫ ((id 1) ⊗ cap) = id 1`. -/
@[simp]
theorem snake_right :
    (tensor cup (TLDiagram.id 1)).comp (tensor (n₁ := 1) (TLDiagram.id 1) cap) =
      TLDiagram.id 1 := by
  have h := congrArg (verticalReflect 1 1) snake_left
  rw [verticalReflect_comp, verticalReflect_tensor cap (TLDiagram.id 1),
    verticalReflect_tensor (TLDiagram.id 1) cup, verticalReflect_cap, verticalReflect_cup,
    verticalReflect_id] at h
  exact h

end PaperLib.TLDiagram
