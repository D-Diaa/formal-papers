module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import Mathlib.Algebra.Group.Action.TypeTags
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Spatial Geometry and Wreath-Product Representation of the Rubik's Cube

This module develops the 3-dimensional spatial geometry of the $3 \times 3 \times 3$ Rubik's cube
and $2 \times 2 \times 2$ Pocket cube together with their faithful wreath-product representations.
The 6 cube faces (`CubeFace`) correspond to signed unit normal vectors along the 3 coordinate axes
(`CubeAxis`), the 8 corners (`Corner := Fin 8`) and 12 edges (`Edge := Fin 12`) correspond to the
integer lattice points in $\{-1, 0, 1\}^3$ of $\ell^1$-norm $3$ and $2$ respectively, and face
quarter turns are derived directly from 3D spatial rotations around face normals.

Equipping each corner and edge with a canonical local sticker reference frame yields the
imprimitive wreath-product representations inside `CornerWreath := TauCeti.WreathProduct
(Multiplicative (ZMod 3)) (Fin 8)`, `EdgeWreath := TauCeti.WreathProduct (Multiplicative
(ZMod 2)) (Fin 12)`, and `AmbientCube := CornerWreath × EdgeWreath`, generating `rubikCubeGroup`
and `pocketCubeGroup`.

## Main definitions

- `PaperLib.RubikCube.CubeAxis`, `PaperLib.RubikCube.CubeFace`,
  `PaperLib.RubikCube.faceEquivFin6`, `PaperLib.RubikCube.CubeFace.axis`,
  `PaperLib.RubikCube.CubeFace.sign`, `PaperLib.RubikCube.CubeFace.opposite`,
  `PaperLib.RubikCube.CubeFace.normal`: 3D coordinate axes, the 6 cube faces ordered
  `(B, D, F, L, R, U)`, opposite involution, and outward unit normal vectors.
- `PaperLib.RubikCube.intDot`, `PaperLib.RubikCube.intCross`, `PaperLib.RubikCube.l1Norm`,
  `PaperLib.RubikCube.spatialQuarterTurn`, `PaperLib.RubikCube.spatialQuarterTurnEquiv`: integer
  3D vector operations and clockwise $90^\circ$ spatial rotations around face normals.
- `PaperLib.RubikCube.Corner`, `PaperLib.RubikCube.Edge`, `PaperLib.RubikCube.Cubie`,
  `PaperLib.RubikCube.cornerCoord`, `PaperLib.RubikCube.cornerCoordEquiv`,
  `PaperLib.RubikCube.edgeCoord`, `PaperLib.RubikCube.edgeCoordEquiv`,
  `PaperLib.RubikCube.cubieCoord`, `PaperLib.RubikCube.cubieOnFace`,
  `PaperLib.RubikCube.cornerOnFace`, `PaperLib.RubikCube.edgeOnFace`: spatial coordinates of the
  8 corners and 12 edges and face-membership predicates.
- `PaperLib.RubikCube.sliceSpatialPerm`, `PaperLib.RubikCube.faceCornerPerm`,
  `PaperLib.RubikCube.faceEdgePerm`, `PaperLib.RubikCube.cornerFrame`,
  `PaperLib.RubikCube.edgeFrame`, `PaperLib.RubikCube.faceCornerTwist`,
  `PaperLib.RubikCube.faceEdgeFlip`: spatial derivation of the 6 face permutations, sticker
  reference frames, and orientation twists/flips.
- `PaperLib.RubikCube.CornerWreath`, `PaperLib.RubikCube.EdgeWreath`,
  `PaperLib.RubikCube.AmbientCube`, `PaperLib.RubikCube.faceCornerGen`,
  `PaperLib.RubikCube.faceEdgeGen`, `PaperLib.RubikCube.faceGen`, `PaperLib.RubikCube.faceMove`,
  `PaperLib.RubikCube.pocketFaceMove`, `PaperLib.RubikCube.rubikCubeGroup`,
  `PaperLib.RubikCube.pocketCubeGroup`, `PaperLib.RubikCube.rubikToPocketHom`,
  `PaperLib.RubikCube.ambientCubiePermHom`, `PaperLib.RubikCube.rubikCubiePermHom`,
  `PaperLib.RubikCube.rubikCornerPermHom`, `PaperLib.RubikCube.pocketCornerPermHom`: ambient
  wreath carriers, face generators, quarter-turn moves, subgroups, and projections.

## Main results

- `PaperLib.RubikCube.spatialQuarterTurn_iterate_four`,
  `PaperLib.RubikCube.sliceSpatialPerm_pow_four`: spatial quarter turns have order dividing 4.
- `PaperLib.RubikCube.sign_faceCornerPerm`, `PaperLib.RubikCube.sign_faceEdgePerm`: every face
  quarter turn acts as an odd 4-cycle on corners and on edges.
- `PaperLib.RubikCube.cornerFrame_sliceSpatialPerm`,
  `PaperLib.RubikCube.edgeFrame_sliceSpatialPerm`: spatial sticker-frame transport laws.
- `PaperLib.RubikCube.orderOf_faceGen`, `PaperLib.RubikCube.commute_faceGen_opposite`,
  `PaperLib.RubikCube.rubikToPocketHom_surjective`, `PaperLib.RubikCube.cubieOnFace_faceMove`:
  exact order 4, opposite-face commutation, surjectivity onto the Pocket cube group, and
  face-slice invariance.

## References

- D. Joyner, *Adventures in Group Theory: Rubik's Cube, Merlin's Machine, and Other Mathematical
  Toys*, Johns Hopkins University Press, 2008, `doi:10.56021/9780801890123`.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, `doi:10.1007/978-1-4612-0731-3`.
- T. Rokicki, H. Kociemba, M. Davidson, and J. Dethridge, "The Diameter of the Rubik's Cube Group
  Is Twenty", *SIAM Review* 56 (2014), no. 4, 645–670, `doi:10.1137/140973499`.
- D. Kunkle and G. Cooperman, "Twenty-six moves suffice for Rubik's cube", *Proc. ISSAC 2007*,
  ACM, 2007, `doi:10.1145/1277548.1277581`.
-/

public section

namespace PaperLib.RubikCube

section AxesAndFaces

/-- The three spatial coordinate axes of $\mathbb{Z}^3$. -/
inductive CubeAxis : Type
  | x | y | z
  deriving DecidableEq, Repr

/-- Bijection between `CubeAxis` and `Fin 3` (`x ↦ 0`, `y ↦ 1`, `z ↦ 2`). -/
@[expose] def axisEquivFin3 : CubeAxis ≃ Fin 3 where
  toFun | .x => 0 | .y => 1 | .z => 2
  invFun | 0 => .x | 1 => .y | 2 => .z
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite enumeration of `CubeAxis`. -/
instance instFintypeCubeAxis : Fintype CubeAxis :=
  Fintype.ofEquiv (Fin 3) axisEquivFin3.symm

/-- There are three spatial coordinate axes. -/
@[simp] theorem card_cubeAxis : Fintype.card CubeAxis = 3 := rfl
@[simp, grind =] lemma axisEquivFin3_x : axisEquivFin3 .x = 0 := rfl
@[simp, grind =] lemma axisEquivFin3_y : axisEquivFin3 .y = 1 := rfl
@[simp, grind =] lemma axisEquivFin3_z : axisEquivFin3 .z = 2 := rfl
@[simp, grind =] lemma axisEquivFin3_symm_zero : axisEquivFin3.symm 0 = .x := rfl
@[simp, grind =] lemma axisEquivFin3_symm_one : axisEquivFin3.symm 1 = .y := rfl
@[simp, grind =] lemma axisEquivFin3_symm_two : axisEquivFin3.symm 2 = .z := rfl

/-- The six faces of the cube, ordered `(B, D, F, L, R, U)` for Back, Down, Front, Left, Right,
and Up. -/
inductive CubeFace : Type
  | B | D | F | L | R | U
  deriving DecidableEq, Repr

/-- Equivalence sending `(B, D, F, L, R, U)` to `(0, 1, 2, 3, 4, 5) : Fin 6`. -/
@[expose] def faceEquivFin6 : CubeFace ≃ Fin 6 where
  toFun | .B => 0 | .D => 1 | .F => 2 | .L => 3 | .R => 4 | .U => 5
  invFun | 0 => .B | 1 => .D | 2 => .F | 3 => .L | 4 => .R | 5 => .U
  left_inv f := by cases f <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite enumeration of `CubeFace`. -/
instance instFintypeCubeFace : Fintype CubeFace :=
  Fintype.ofEquiv (Fin 6) faceEquivFin6.symm

/-- There are six cube faces. -/
@[simp] theorem card_cubeFace : Fintype.card CubeFace = 6 := rfl
@[simp, grind =] lemma faceEquivFin6_B : faceEquivFin6 .B = 0 := rfl
@[simp, grind =] lemma faceEquivFin6_D : faceEquivFin6 .D = 1 := rfl
@[simp, grind =] lemma faceEquivFin6_F : faceEquivFin6 .F = 2 := rfl
@[simp, grind =] lemma faceEquivFin6_L : faceEquivFin6 .L = 3 := rfl
@[simp, grind =] lemma faceEquivFin6_R : faceEquivFin6 .R = 4 := rfl
@[simp, grind =] lemma faceEquivFin6_U : faceEquivFin6 .U = 5 := rfl

/-- The coordinate axis perpendicular to a cube face (`B, F ↦ x`, `L, R ↦ y`, `D, U ↦ z`). -/
@[expose] def CubeFace.axis : CubeFace → CubeAxis
  | .B | .F => .x
  | .L | .R => .y
  | .D | .U => .z

/-- The signed coordinate (`-1` or `1`) of a cube face along its perpendicular axis
(`B, D, L ↦ -1` and `F, R, U ↦ 1`). -/
@[expose] def CubeFace.sign : CubeFace → ℤ
  | .B | .D | .L => -1
  | .F | .R | .U => 1

/-- The opposite cube face (`B ↔ F`, `D ↔ U`, `L ↔ R`). -/
@[expose] def CubeFace.opposite : CubeFace → CubeFace
  | .B => .F | .F => .B | .D => .U | .U => .D | .L => .R | .R => .L

/-- Taking the opposite face is an involution. -/
@[simp, grind =]
theorem CubeFace.opposite_opposite (f : CubeFace) : f.opposite.opposite = f := by cases f <;> rfl
/-- `CubeFace.opposite` is involutive. -/
theorem CubeFace.opposite_involutive : Function.Involutive CubeFace.opposite :=
  CubeFace.opposite_opposite
/-- `CubeFace.opposite` is injective. -/
theorem CubeFace.opposite_injective : Function.Injective CubeFace.opposite :=
  CubeFace.opposite_involutive.injective
/-- No face is equal to its own opposite face. -/
@[simp] theorem CubeFace.opposite_ne (f : CubeFace) : f.opposite ≠ f := by cases f <;> decide
/-- Opposite faces lie on the same coordinate axis. -/
@[simp, grind =]
theorem CubeFace.axis_opposite (f : CubeFace) : f.opposite.axis = f.axis := by cases f <;> rfl
/-- Opposite faces have negated signs along their common axis. -/
@[simp, grind =]
theorem CubeFace.sign_opposite (f : CubeFace) : f.opposite.sign = -f.sign := by cases f <;> rfl
/-- The sign of any face squares to `1`. -/
@[simp] theorem CubeFace.sign_sq (f : CubeFace) : f.sign * f.sign = 1 := by cases f <;> rfl
/-- The sign of any face is nonzero. -/
@[simp] theorem CubeFace.sign_ne_zero (f : CubeFace) : f.sign ≠ 0 := by cases f <;> decide
/-- The absolute value of `CubeFace.sign` is `1`. -/
@[simp] theorem CubeFace.natAbs_sign (f : CubeFace) : f.sign.natAbs = 1 := by cases f <;> rfl

/-- Two faces sharing the same axis are either equal or opposite. -/
theorem CubeFace.eq_or_opposite_of_axis_eq {f₁ f₂ : CubeFace} (h : f₁.axis = f₂.axis) :
    f₁ = f₂ ∨ f₁ = f₂.opposite := by
  cases f₁ <;> cases f₂ <;> simp_all [CubeFace.axis, CubeFace.opposite]

/-- The outward unit normal vector in $\mathbb{Z}^3$ associated with a cube face. -/
@[expose] def CubeFace.normal (f : CubeFace) : CubeAxis → ℤ :=
  fun a ↦ if a = f.axis then f.sign else 0

lemma CubeFace.normal_def (f : CubeFace) :
    f.normal = fun a ↦ if a = f.axis then f.sign else 0 := rfl
@[simp, grind =] lemma CubeFace.normal_apply (f : CubeFace) (a : CubeAxis) :
    f.normal a = if a = f.axis then f.sign else 0 := rfl

/-- Evaluating a face normal at its opposite face negates it. -/
theorem CubeFace.normal_opposite (f : CubeFace) (a : CubeAxis) :
    f.opposite.normal a = -f.normal a := by
  cases f <;> cases a <;> rfl

end AxesAndFaces

section SpatialVectors

/-- Standard dot product of two integer vectors in $\mathbb{Z}^3$. -/
@[expose] def intDot (u v : CubeAxis → ℤ) : ℤ := u .x * v .x + u .y * v .y + u .z * v .z
lemma intDot_def (u v : CubeAxis → ℤ) :
    intDot u v = u .x * v .x + u .y * v .y + u .z * v .z := rfl
/-- Commutativity of the integer dot product. -/
theorem intDot_comm (u v : CubeAxis → ℤ) : intDot u v = intDot v u := by
  rw [intDot_def, intDot_def]; ring
/-- Negating the right argument negates `intDot`. -/
@[simp] theorem intDot_neg_right (u v : CubeAxis → ℤ) : intDot u (-v) = -intDot u v := by
  rw [intDot_def, intDot_def]; simp only [Pi.neg_apply]; ring
/-- Dot product against a cube-face normal vector equals the signed axis coordinate. -/
theorem intDot_normal (v : CubeAxis → ℤ) (f : CubeFace) :
    intDot v f.normal = v f.axis * f.sign := by
  cases f <;> simp [intDot_def, CubeFace.axis, CubeFace.sign]
/-- Every face normal vector has unit Euclidean squared norm. -/
@[simp] theorem intDot_normal_self (f : CubeFace) : intDot f.normal f.normal = 1 := by
  cases f <;> rfl
/-- Dot product against the normal of an opposite face negates the dot product. -/
@[simp] theorem intDot_normal_opposite (v : CubeAxis → ℤ) (f : CubeFace) :
    intDot v f.opposite.normal = -intDot v f.normal := by
  rw [intDot_normal, intDot_normal, CubeFace.axis_opposite, CubeFace.sign_opposite]; ring

/-- Standard right-handed cross product of two integer vectors in $\mathbb{Z}^3$. -/
@[expose] def intCross (u v : CubeAxis → ℤ) : CubeAxis → ℤ
  | .x => u .y * v .z - u .z * v .y
  | .y => u .z * v .x - u .x * v .z
  | .z => u .x * v .y - u .y * v .x
lemma intCross_def (u v : CubeAxis → ℤ) (a : CubeAxis) :
    intCross u v a = match a with
      | .x => u .y * v .z - u .z * v .y | .y => u .z * v .x - u .x * v .z
      | .z => u .x * v .y - u .y * v .x := by cases a <;> rfl
@[simp, grind =] lemma intCross_x (u v : CubeAxis → ℤ) :
    intCross u v .x = u .y * v .z - u .z * v .y := rfl
@[simp, grind =] lemma intCross_y (u v : CubeAxis → ℤ) :
    intCross u v .y = u .z * v .x - u .x * v .z := rfl
@[simp, grind =] lemma intCross_z (u v : CubeAxis → ℤ) :
    intCross u v .z = u .x * v .y - u .y * v .x := rfl

/-- The $\ell^1$-norm of a vector in $\mathbb{Z}^3$. -/
@[expose] def l1Norm (u : CubeAxis → ℤ) : ℕ :=
  (u .x).natAbs + (u .y).natAbs + (u .z).natAbs

lemma l1Norm_def (u : CubeAxis → ℤ) :
    l1Norm u = (u .x).natAbs + (u .y).natAbs + (u .z).natAbs := rfl

/-- Clockwise $90^\circ$ spatial rotation around an axis unit normal `n` (viewed from outside the
face in the direction `n`, i.e., Rodrigues' formula at angle $-\pi/2$). -/
@[expose] def spatialQuarterTurn (n v : CubeAxis → ℤ) : CubeAxis → ℤ :=
  fun a ↦ intDot v n * n a + intCross v n a

lemma spatialQuarterTurn_def (n v : CubeAxis → ℤ) :
    spatialQuarterTurn n v = fun a ↦ intDot v n * n a + intCross v n a := rfl
@[simp, grind =] lemma spatialQuarterTurn_apply (n v : CubeAxis → ℤ) (a : CubeAxis) :
    spatialQuarterTurn n v a = intDot v n * n a + intCross v n a := rfl

/-- Applying `spatialQuarterTurn f.normal` four times is the identity on $\mathbb{Z}^3$. -/
theorem spatialQuarterTurn_iterate_four (f : CubeFace) (v : CubeAxis → ℤ) :
    (spatialQuarterTurn f.normal)^[4] v = v := by
  cases f <;> funext a <;> cases a <;>
    simp [Function.iterate_succ_apply', spatialQuarterTurn_def, intDot_def,
      CubeFace.axis, CubeFace.sign]

/-- The bundled permutation of $\mathbb{Z}^3$ induced by clockwise $90^\circ$ rotation around
face `f`'s normal. -/
@[expose] def spatialQuarterTurnEquiv (f : CubeFace) : Equiv.Perm (CubeAxis → ℤ) where
  toFun := spatialQuarterTurn f.normal
  invFun := (spatialQuarterTurn f.normal)^[3]
  left_inv v := by
    rw [← Function.iterate_succ_apply (spatialQuarterTurn f.normal) 3 v]
    exact spatialQuarterTurn_iterate_four f v
  right_inv v := by
    rw [← Function.iterate_succ_apply' (spatialQuarterTurn f.normal) 3 v]
    exact spatialQuarterTurn_iterate_four f v

lemma spatialQuarterTurnEquiv_def (f : CubeFace) :
    (spatialQuarterTurnEquiv f : (CubeAxis → ℤ) → (CubeAxis → ℤ)) =
      spatialQuarterTurn f.normal := rfl
@[simp, grind =] lemma spatialQuarterTurnEquiv_apply (f : CubeFace) (v : CubeAxis → ℤ) :
    spatialQuarterTurnEquiv f v = spatialQuarterTurn f.normal v := rfl

/-- The spatial quarter-turn permutation has order dividing `4`. -/
theorem spatialQuarterTurnEquiv_pow_four (f : CubeFace) :
    spatialQuarterTurnEquiv f ^ 4 = 1 := by
  ext v a
  rw [Equiv.Perm.coe_pow, Equiv.Perm.one_apply]
  exact congrFun (spatialQuarterTurn_iterate_four f v) a

/-- Spatial quarter turns preserve the $\ell^1$-norm on $\mathbb{Z}^3$. -/
theorem l1Norm_spatialQuarterTurn (f : CubeFace) (v : CubeAxis → ℤ) :
    l1Norm (spatialQuarterTurn f.normal v) = l1Norm v := by
  cases f <;>
    simp [l1Norm_def, spatialQuarterTurn_def, intDot_def, CubeFace.axis, CubeFace.sign,
      Int.natAbs_neg] <;>
    omega

/-- Spatial quarter turns preserve coordinate-wise bound `|(v a)| ≤ 1`. -/
theorem natAbs_spatialQuarterTurn_le_one (f : CubeFace) {v : CubeAxis → ℤ}
    (hv : ∀ a, (v a).natAbs ≤ 1) (a : CubeAxis) :
    (spatialQuarterTurn f.normal v a).natAbs ≤ 1 := by
  cases f <;> cases a <;>
    (first
      | simpa [intDot_def, CubeFace.axis, CubeFace.sign, Int.natAbs_neg] using hv .x
      | simpa [intDot_def, CubeFace.axis, CubeFace.sign, Int.natAbs_neg] using hv .y
      | simpa [intDot_def, CubeFace.axis, CubeFace.sign, Int.natAbs_neg] using hv .z)

/-- Spatial quarter turns preserve the signed coordinate along the rotation axis. -/
theorem intDot_spatialQuarterTurn_normal (f : CubeFace) (v : CubeAxis → ℤ) :
    intDot (spatialQuarterTurn f.normal v) f.normal = intDot v f.normal := by
  cases f <;> simp [intDot_def, spatialQuarterTurn_def, CubeFace.axis, CubeFace.sign]

end SpatialVectors

section Cubies

/-- The eight corner positions of the cube, indexed by `Fin 8`. -/
abbrev Corner : Type := Fin 8
/-- The twelve edge positions of the cube, indexed by `Fin 12`. -/
abbrev Edge : Type := Fin 12
/-- The twenty movable cubie positions (8 corners and 12 edges). -/
abbrev Cubie : Type := Corner ⊕ Edge

/-- Corner `0` (`DFR`), at spatial lattice coordinates `(1, 1, -1)`. -/
abbrev cornerDFR : Fin 8 := 0
/-- Corner `1` (`FRU`), at spatial lattice coordinates `(1, 1, 1)`. -/
abbrev cornerFRU : Fin 8 := 1
/-- Corner `2` (`BRU`), at spatial lattice coordinates `(-1, 1, 1)`. -/
abbrev cornerBRU : Fin 8 := 2
/-- Corner `3` (`BDR`), at spatial lattice coordinates `(-1, 1, -1)`. -/
abbrev cornerBDR : Fin 8 := 3
/-- Corner `4` (`FLU`), at spatial lattice coordinates `(1, -1, 1)`. -/
abbrev cornerFLU : Fin 8 := 4
/-- Corner `5` (`DFL`), at spatial lattice coordinates `(1, -1, -1)`. -/
abbrev cornerDFL : Fin 8 := 5
/-- Corner `6` (`BLU`), at spatial lattice coordinates `(-1, -1, 1)`. -/
abbrev cornerBLU : Fin 8 := 6
/-- Corner `7` (`BDL`), at spatial lattice coordinates `(-1, -1, -1)`. -/
abbrev cornerBDL : Fin 8 := 7

/-- Spatial lattice coordinates in $\{-1, 1\}^3$ of the 8 corner positions. -/
@[expose] def cornerCoord : Fin 8 → (CubeAxis → ℤ)
  | 0 => fun | .x => 1  | .y => 1  | .z => -1
  | 1 => fun | .x => 1  | .y => 1  | .z => 1
  | 2 => fun | .x => -1 | .y => 1  | .z => 1
  | 3 => fun | .x => -1 | .y => 1  | .z => -1
  | 4 => fun | .x => 1  | .y => -1 | .z => 1
  | 5 => fun | .x => 1  | .y => -1 | .z => -1
  | 6 => fun | .x => -1 | .y => -1 | .z => 1
  | 7 => fun | .x => -1 | .y => -1 | .z => -1

lemma cornerCoord_def (c : Fin 8) :
    cornerCoord c = match c with
      | 0 => (fun | .x => 1  | .y => 1  | .z => -1) | 1 => (fun | .x => 1  | .y => 1  | .z => 1)
      | 2 => (fun | .x => -1 | .y => 1  | .z => 1)  | 3 => (fun | .x => -1 | .y => 1  | .z => -1)
      | 4 => (fun | .x => 1  | .y => -1 | .z => 1)  | 5 => (fun | .x => 1  | .y => -1 | .z => -1)
      | 6 => (fun | .x => -1 | .y => -1 | .z => 1)  | 7 => (fun | .x => -1 | .y => -1 | .z => -1)
  := by fin_cases c <;> rfl

/-- Every corner coordinate has absolute value `1` on every axis. -/
@[simp] theorem natAbs_cornerCoord (c : Fin 8) (a : CubeAxis) : (cornerCoord c a).natAbs = 1 := by
  fin_cases c <;> cases a <;> rfl

/-- Every corner coordinate has $\ell^1$-norm `3`. -/
@[simp] theorem l1Norm_cornerCoord (c : Fin 8) : l1Norm (cornerCoord c) = 3 := by
  fin_cases c <;> rfl

/-- Explicit bijection between `Fin 8` and the lattice points of `{-1, 0, 1}^3` with
$\ell^1$-norm `3`. -/
@[expose] def cornerCoordEquiv :
    Fin 8 ≃ {v : CubeAxis → ℤ // (∀ a, (v a).natAbs ≤ 1) ∧ l1Norm v = 3} where
  toFun c := ⟨cornerCoord c, fun a ↦ by simp, l1Norm_cornerCoord c⟩
  invFun v :=
    if v.1 .x = 1 then
      if v.1 .y = 1 then (if v.1 .z = 1 then 1 else 0) else (if v.1 .z = 1 then 4 else 5)
    else
      if v.1 .y = 1 then (if v.1 .z = 1 then 2 else 3) else (if v.1 .z = 1 then 6 else 7)
  left_inv c := by fin_cases c <;> rfl
  right_inv v := by
    rcases v with ⟨v, hbd, hnorm⟩
    have hx := hbd .x; have hy := hbd .y; have hz := hbd .z
    rw [l1Norm_def] at hnorm
    have hx_cases : v .x = 1 ∨ v .x = -1 := by omega
    have hy_cases : v .y = 1 ∨ v .y = -1 := by omega
    have hz_cases : v .z = 1 ∨ v .z = -1 := by omega
    ext a
    rcases hx_cases with hx1 | hx1 <;> rcases hy_cases with hy1 | hy1 <;>
      rcases hz_cases with hz1 | hz1 <;> cases a <;> simp [cornerCoord, hx1, hy1, hz1]

lemma cornerCoordEquiv_def (c : Fin 8) :
    cornerCoordEquiv c = ⟨cornerCoord c, fun a ↦ by simp, l1Norm_cornerCoord c⟩ := rfl
@[simp, grind =]
lemma cornerCoordEquiv_apply (c : Fin 8) : (cornerCoordEquiv c).1 = cornerCoord c := rfl

/-- `cornerCoord` is injective on `Fin 8`. -/
theorem cornerCoord_injective : Function.Injective cornerCoord :=
  fun _ _ h ↦ cornerCoordEquiv.injective (Subtype.ext h)

/-- Spatial lattice coordinates in $\{-1, 0, 1\}^3$ of the 12 edge positions, ordered
lexicographically. -/
@[expose] def edgeCoord : Fin 12 → (CubeAxis → ℤ)
  | 0  => fun | .x => -1 | .y => -1 | .z => 0
  | 1  => fun | .x => -1 | .y => 0  | .z => -1
  | 2  => fun | .x => -1 | .y => 0  | .z => 1
  | 3  => fun | .x => -1 | .y => 1  | .z => 0
  | 4  => fun | .x => 0  | .y => -1 | .z => -1
  | 5  => fun | .x => 0  | .y => -1 | .z => 1
  | 6  => fun | .x => 0  | .y => 1  | .z => -1
  | 7  => fun | .x => 0  | .y => 1  | .z => 1
  | 8  => fun | .x => 1  | .y => -1 | .z => 0
  | 9  => fun | .x => 1  | .y => 0  | .z => -1
  | 10 => fun | .x => 1  | .y => 0  | .z => 1
  | 11 => fun | .x => 1  | .y => 1  | .z => 0

lemma edgeCoord_def (e : Fin 12) :
    edgeCoord e = match e with
      | 0 => (fun | .x => -1 | .y => -1 | .z => 0)  | 1 => (fun | .x => -1 | .y => 0 | .z => -1)
      | 2 => (fun | .x => -1 | .y => 0  | .z => 1)  | 3 => (fun | .x => -1 | .y => 1 | .z => 0)
      | 4 => (fun | .x => 0  | .y => -1 | .z => -1) | 5 => (fun | .x => 0  | .y => -1 | .z => 1)
      | 6 => (fun | .x => 0  | .y => 1  | .z => -1) | 7 => (fun | .x => 0  | .y => 1 | .z => 1)
      | 8 => (fun | .x => 1  | .y => -1 | .z => 0)  | 9 => (fun | .x => 1  | .y => 0 | .z => -1)
      | 10 => (fun | .x => 1 | .y => 0  | .z => 1)  | 11 => (fun | .x => 1 | .y => 1 | .z => 0)
  := by fin_cases e <;> rfl

/-- Every edge coordinate lies in `{-1, 0, 1}`. -/
theorem natAbs_edgeCoord_le_one (e : Fin 12) (a : CubeAxis) : (edgeCoord e a).natAbs ≤ 1 := by
  fin_cases e <;> cases a <;> decide

/-- Every edge coordinate has $\ell^1$-norm `2`. -/
@[simp] theorem l1Norm_edgeCoord (e : Fin 12) : l1Norm (edgeCoord e) = 2 := by
  fin_cases e <;> rfl

/-- Explicit bijection between `Fin 12` and the lattice points of `{-1, 0, 1}^3` with
$\ell^1$-norm `2`. -/
@[expose] def edgeCoordEquiv :
    Fin 12 ≃ {v : CubeAxis → ℤ // (∀ a, (v a).natAbs ≤ 1) ∧ l1Norm v = 2} where
  toFun e := ⟨edgeCoord e, natAbs_edgeCoord_le_one e, l1Norm_edgeCoord e⟩
  invFun v :=
    if v.1 .x = -1 then
      if v.1 .y = -1 then 0 else if v.1 .y = 0 then (if v.1 .z = -1 then 1 else 2) else 3
    else if v.1 .x = 0 then
      if v.1 .y = -1 then (if v.1 .z = -1 then 4 else 5) else (if v.1 .z = -1 then 6 else 7)
    else
      if v.1 .y = -1 then 8 else if v.1 .y = 0 then (if v.1 .z = -1 then 9 else 10) else 11
  left_inv e := by fin_cases e <;> rfl
  right_inv v := by
    rcases v with ⟨v, hbd, hnorm⟩
    have hx := hbd .x; have hy := hbd .y; have hz := hbd .z
    rw [l1Norm_def] at hnorm
    have hx_cases : v .x = -1 ∨ v .x = 0 ∨ v .x = 1 := by omega
    have hy_cases : v .y = -1 ∨ v .y = 0 ∨ v .y = 1 := by omega
    have hz_cases : v .z = -1 ∨ v .z = 0 ∨ v .z = 1 := by omega
    ext a
    rcases hx_cases with hx1 | hx1 | hx1 <;> rcases hy_cases with hy1 | hy1 | hy1 <;>
      rcases hz_cases with hz1 | hz1 | hz1 <;> (try (exfalso; omega)) <;>
      cases a <;> simp [edgeCoord, hx1, hy1, hz1]

lemma edgeCoordEquiv_def (e : Fin 12) :
    edgeCoordEquiv e = ⟨edgeCoord e, natAbs_edgeCoord_le_one e, l1Norm_edgeCoord e⟩ := rfl
@[simp, grind =] lemma edgeCoordEquiv_apply (e : Fin 12) : (edgeCoordEquiv e).1 = edgeCoord e := rfl

/-- `edgeCoord` is injective on `Fin 12`. -/
theorem edgeCoord_injective : Function.Injective edgeCoord :=
  fun _ _ h ↦ edgeCoordEquiv.injective (Subtype.ext h)

/-- Spatial lattice coordinates of all 20 movable cubies. -/
@[expose] def cubieCoord : Cubie → (CubeAxis → ℤ) := Sum.elim cornerCoord edgeCoord

lemma cubieCoord_def : cubieCoord = Sum.elim cornerCoord edgeCoord := rfl
@[simp, grind =] lemma cubieCoord_inl (c : Fin 8) : cubieCoord (Sum.inl c) = cornerCoord c := rfl
@[simp, grind =] lemma cubieCoord_inr (e : Fin 12) : cubieCoord (Sum.inr e) = edgeCoord e := rfl

/-- `cubieCoord` is injective on `Cubie`: corners and edges occupy disjoint $\ell^1$-spheres. -/
theorem cubieCoord_injective : Function.Injective cubieCoord := by
  rintro (c₁ | e₁) (c₂ | e₂) h
  · exact congrArg Sum.inl (cornerCoord_injective h)
  · exfalso; have hnorm := congrArg l1Norm h; simp at hnorm
  · exfalso; have hnorm := congrArg l1Norm h; simp at hnorm
  · exact congrArg Sum.inr (edgeCoord_injective h)

/-- Boolean predicate indicating whether cubie `c` lies on face `f`. -/
@[expose] def cubieOnFace (f : CubeFace) (c : Cubie) : Bool :=
  decide (intDot (cubieCoord c) f.normal = 1)

lemma cubieOnFace_def (f : CubeFace) (c : Cubie) :
    cubieOnFace f c = decide (intDot (cubieCoord c) f.normal = 1) := rfl

/-- Boolean predicate indicating whether corner `c` lies on face `f`. -/
@[expose] def cornerOnFace (f : CubeFace) (c : Fin 8) : Bool := cubieOnFace f (Sum.inl c)
lemma cornerOnFace_def (f : CubeFace) (c : Fin 8) :
    cornerOnFace f c = cubieOnFace f (Sum.inl c) := rfl

/-- Boolean predicate indicating whether edge `e` lies on face `f`. -/
@[expose] def edgeOnFace (f : CubeFace) (e : Fin 12) : Bool := cubieOnFace f (Sum.inr e)
lemma edgeOnFace_def (f : CubeFace) (e : Fin 12) :
    edgeOnFace f e = cubieOnFace f (Sum.inr e) := rfl

@[simp, grind =]
lemma cubieOnFace_inl (f : CubeFace) (c : Fin 8) :
    cubieOnFace f (Sum.inl c) = cornerOnFace f c := rfl
@[simp, grind =]
lemma cubieOnFace_inr (f : CubeFace) (e : Fin 12) :
    cubieOnFace f (Sum.inr e) = edgeOnFace f e := rfl

/-- Face membership of a cubie reduces to checking whether its coordinate along `f.axis` equals
`f.sign`. -/
theorem cubieOnFace_eq_decide_axis (f : CubeFace) (c : Cubie) :
    cubieOnFace f c = decide (cubieCoord c f.axis = f.sign) := by
  rw [cubieOnFace_def, intDot_normal, decide_eq_decide]
  cases f <;> simp [CubeFace.sign] <;> omega

/-- Equivalence characterizing corner membership on face `f`. -/
@[simp, grind =]
theorem cornerOnFace_iff (f : CubeFace) (c : Fin 8) :
    cornerOnFace f c = true ↔ cornerCoord c f.axis = f.sign := by
  rw [cornerOnFace_def, cubieOnFace_eq_decide_axis, cubieCoord_inl, decide_eq_true_eq]

/-- Equivalence characterizing edge membership on face `f`. -/
@[simp, grind =]
theorem edgeOnFace_iff (f : CubeFace) (e : Fin 12) :
    edgeOnFace f e = true ↔ edgeCoord e f.axis = f.sign := by
  rw [edgeOnFace_def, cubieOnFace_eq_decide_axis, cubieCoord_inr, decide_eq_true_eq]

/-- Every corner lies on exactly one of any pair of opposite faces. -/
theorem cornerOnFace_opposite (f : CubeFace) (c : Fin 8) :
    cornerOnFace f.opposite c = !cornerOnFace f c := by
  rw [cornerOnFace_def, cornerOnFace_def, cubieOnFace_def, cubieOnFace_def,
    intDot_normal_opposite, intDot_normal, cubieCoord_inl]
  have habs : (cornerCoord c f.axis).natAbs = 1 := natAbs_cornerCoord c f.axis
  have hsign : f.sign = 1 ∨ f.sign = -1 := by cases f <;> simp [CubeFace.sign]
  by_cases h : cornerCoord c f.axis * f.sign = 1
  · simp [h]
  · have hneg : -(cornerCoord c f.axis * f.sign) = 1 := by
      rcases hsign with hs | hs <;> simp only [hs, mul_one, mul_neg] at h ⊢ <;> omega
    simp [h, hneg]

end Cubies

section SpatialPermutationsAndFrames

/-- Spatial slice permutation of $\mathbb{Z}^3$: rotates vectors on the face slice
`intDot v f.normal = 1` clockwise by $90^\circ$ around `f.normal` and fixes all other vectors. -/
@[expose] def sliceSpatialPerm (f : CubeFace) : Equiv.Perm (CubeAxis → ℤ) where
  toFun v := if intDot v f.normal = 1 then spatialQuarterTurn f.normal v else v
  invFun v := if intDot v f.normal = 1 then (spatialQuarterTurnEquiv f)⁻¹ v else v
  left_inv v := by
    by_cases hv : intDot v f.normal = 1
    · have hdot : intDot (spatialQuarterTurn f.normal v) f.normal = 1 := by
        rw [intDot_spatialQuarterTurn_normal, hv]
      simp only [hv, ↓reduceIte, hdot]
      exact (spatialQuarterTurnEquiv f).left_inv v
    · simp only [hv, ↓reduceIte]
  right_inv v := by
    by_cases hv : intDot v f.normal = 1
    · have hinv : spatialQuarterTurn f.normal ((spatialQuarterTurnEquiv f)⁻¹ v) = v :=
        (spatialQuarterTurnEquiv f).right_inv v
      have hdot : intDot ((spatialQuarterTurnEquiv f)⁻¹ v) f.normal = 1 := by
        have hstep := intDot_spatialQuarterTurn_normal f ((spatialQuarterTurnEquiv f)⁻¹ v)
        rw [hinv] at hstep
        exact hstep.symm.trans hv
      simp only [hv, ↓reduceIte, hdot]
      exact hinv
    · simp only [hv, ↓reduceIte]

lemma sliceSpatialPerm_def (f : CubeFace) (v : CubeAxis → ℤ) :
    sliceSpatialPerm f v =
      if intDot v f.normal = 1 then spatialQuarterTurn f.normal v else v := rfl

/-- Evaluation of `sliceSpatialPerm` on vectors lying in the face slice. -/
theorem sliceSpatialPerm_apply_of_mem {f : CubeFace} {v : CubeAxis → ℤ}
    (hv : intDot v f.normal = 1) :
    sliceSpatialPerm f v = spatialQuarterTurn f.normal v := by
  simp [sliceSpatialPerm_def, hv]

/-- Evaluation of `sliceSpatialPerm` off the face slice. -/
theorem sliceSpatialPerm_apply_of_not_mem {f : CubeFace} {v : CubeAxis → ℤ}
    (hv : intDot v f.normal ≠ 1) : sliceSpatialPerm f v = v := by
  simp [sliceSpatialPerm_def, hv]

/-- The spatial slice permutation preserves the $\ell^1$-norm. -/
theorem l1Norm_sliceSpatialPerm (f : CubeFace) (v : CubeAxis → ℤ) :
    l1Norm (sliceSpatialPerm f v) = l1Norm v := by
  by_cases hv : intDot v f.normal = 1
  · rw [sliceSpatialPerm_apply_of_mem hv, l1Norm_spatialQuarterTurn]
  · rw [sliceSpatialPerm_apply_of_not_mem hv]

/-- The spatial slice permutation preserves the coordinate bound `|(v a)| ≤ 1`. -/
theorem natAbs_sliceSpatialPerm_le_one (f : CubeFace) {v : CubeAxis → ℤ}
    (hv : ∀ a, (v a).natAbs ≤ 1) (a : CubeAxis) :
    (sliceSpatialPerm f v a).natAbs ≤ 1 := by
  by_cases hmem : intDot v f.normal = 1
  · rw [sliceSpatialPerm_apply_of_mem hmem]; exact natAbs_spatialQuarterTurn_le_one f hv a
  · rw [sliceSpatialPerm_apply_of_not_mem hmem]; exact hv a

/-- The spatial slice permutation of face `f₂` preserves dot products with the normal of any face
`f₁` parallel to `f₂` (`f₁.axis = f₂.axis`). -/
theorem intDot_sliceSpatialPerm_of_axis_eq {f₁ f₂ : CubeFace} (hax : f₁.axis = f₂.axis)
    (v : CubeAxis → ℤ) :
    intDot (sliceSpatialPerm f₂ v) f₁.normal = intDot v f₁.normal := by
  rcases CubeFace.eq_or_opposite_of_axis_eq hax with rfl | rfl
  · by_cases hv : intDot v f₁.normal = 1
    · rw [sliceSpatialPerm_apply_of_mem hv, intDot_spatialQuarterTurn_normal]
    · rw [sliceSpatialPerm_apply_of_not_mem hv]
  · by_cases hv : intDot v f₂.normal = 1
    · rw [sliceSpatialPerm_apply_of_mem hv, intDot_normal_opposite, intDot_normal_opposite,
        intDot_spatialQuarterTurn_normal]
    · rw [sliceSpatialPerm_apply_of_not_mem hv]

private theorem sliceSpatialPerm_iterate (f : CubeFace) (n : ℕ) (v : CubeAxis → ℤ) :
    (sliceSpatialPerm f)^[n] v =
      if intDot v f.normal = 1 then (spatialQuarterTurn f.normal)^[n] v else v := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    by_cases hv : intDot v f.normal = 1
    · have hdot : intDot (sliceSpatialPerm f v) f.normal = 1 := by
        rw [intDot_sliceSpatialPerm_of_axis_eq rfl, hv]
      simp only [hdot, hv, ↓reduceIte]
      rw [sliceSpatialPerm_apply_of_mem hv,
        ← Function.iterate_succ_apply (spatialQuarterTurn f.normal) n v]
    · simp only [sliceSpatialPerm_apply_of_not_mem hv, hv, ↓reduceIte]

/-- Every face spatial slice permutation has order dividing `4`. -/
theorem sliceSpatialPerm_pow_four (f : CubeFace) : sliceSpatialPerm f ^ 4 = 1 := by
  ext v a
  rw [Equiv.Perm.coe_pow, Equiv.Perm.one_apply, sliceSpatialPerm_iterate]
  split_ifs
  · exact congrFun (spatialQuarterTurn_iterate_four f v) a
  · rfl

/-- Restriction of `sliceSpatialPerm f` to the $\ell^1$-sphere of radius `k` in `{-1, 0, 1}³`. -/
@[expose] def sliceSpherePerm (f : CubeFace) (k : ℕ) :
    Equiv.Perm {v : CubeAxis → ℤ // (∀ a, (v a).natAbs ≤ 1) ∧ l1Norm v = k} where
  toFun v := ⟨sliceSpatialPerm f v.1, natAbs_sliceSpatialPerm_le_one f v.2.1,
    (l1Norm_sliceSpatialPerm f v.1).trans v.2.2⟩
  invFun v :=
    ⟨sliceSpatialPerm f (sliceSpatialPerm f (sliceSpatialPerm f v.1)),
      natAbs_sliceSpatialPerm_le_one f
        (natAbs_sliceSpatialPerm_le_one f (natAbs_sliceSpatialPerm_le_one f v.2.1)),
      by simp only [l1Norm_sliceSpatialPerm, v.2.2]⟩
  left_inv v := by
    ext a
    have h4 := congrArg (fun (σ : Equiv.Perm (CubeAxis → ℤ)) ↦ σ v.1 a)
      (sliceSpatialPerm_pow_four f)
    simpa [pow_succ, Equiv.Perm.coe_mul, Function.comp_apply] using h4
  right_inv v := by
    ext a
    have h4 := congrArg (fun (σ : Equiv.Perm (CubeAxis → ℤ)) ↦ σ v.1 a)
      (sliceSpatialPerm_pow_four f)
    simpa [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply] using h4

lemma sliceSpherePerm_def (f : CubeFace) (k : ℕ)
    (v : {v : CubeAxis → ℤ // (∀ a, (v a).natAbs ≤ 1) ∧ l1Norm v = k}) :
    (sliceSpherePerm f k v).1 = sliceSpatialPerm f v.1 := rfl

private theorem sliceSpherePerm_pow_four (f : CubeFace) (k : ℕ) :
    sliceSpherePerm f k ^ 4 = 1 := by
  ext w a
  have h4 := congrArg (fun (σ : Equiv.Perm (CubeAxis → ℤ)) ↦ σ w.1 a)
    (sliceSpatialPerm_pow_four f)
  simpa [Equiv.Perm.coe_pow, sliceSpherePerm] using h4

private theorem sign_fourCycle {α : Type*} [DecidableEq α] [Fintype α] {a b c d : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) :
    Equiv.Perm.sign (Equiv.swap a b * Equiv.swap b c * Equiv.swap c d) = -1 := by
  rw [map_mul, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc,
    Equiv.Perm.sign_swap hcd]
  decide

private theorem permCongr_pow {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (n : ℕ) :
    e.permCongr σ ^ n = e.permCongr (σ ^ n) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    ext x
    simp [Equiv.permCongr_apply]

/-- The permutation of the 8 corners induced by a clockwise $90^\circ$ rotation of face `f`,
obtained by restricting `sliceSpatialPerm f` along `cornerCoordEquiv`. -/
@[expose] def faceCornerPerm (f : CubeFace) : Equiv.Perm (Fin 8) :=
  cornerCoordEquiv.symm.permCongr (sliceSpherePerm f 3)

lemma faceCornerPerm_def (f : CubeFace) :
    faceCornerPerm f = cornerCoordEquiv.symm.permCongr (sliceSpherePerm f 3) := rfl

/-- Applying `faceCornerPerm f` transports `cornerCoord` via `sliceSpatialPerm f`. -/
@[simp, grind =]
theorem cornerCoord_faceCornerPerm (f : CubeFace) (c : Fin 8) :
    cornerCoord (faceCornerPerm f c) = sliceSpatialPerm f (cornerCoord c) := by
  change (cornerCoordEquiv (cornerCoordEquiv.symm (sliceSpherePerm f 3 (cornerCoordEquiv c)))).1
    = sliceSpatialPerm f (cornerCoord c)
  rw [cornerCoordEquiv.apply_symm_apply]
  rfl

/-- `faceCornerPerm f` has order dividing `4`. -/
theorem faceCornerPerm_pow_four (f : CubeFace) : faceCornerPerm f ^ 4 = 1 := by
  rw [faceCornerPerm_def, permCongr_pow, sliceSpherePerm_pow_four]
  ext c; simp

/-- Explicit 4-cycle evaluation for `faceCornerPerm .B` (`2 ↦ 6 ↦ 7 ↦ 3 ↦ 2`). -/
theorem faceCornerPerm_B :
    faceCornerPerm .B = Equiv.swap 2 6 * Equiv.swap 6 7 * Equiv.swap 7 3 := by
  ext c; fin_cases c <;> decide
/-- Explicit 4-cycle evaluation for `faceCornerPerm .D` (`0 ↦ 3 ↦ 7 ↦ 5 ↦ 0`). -/
theorem faceCornerPerm_D :
    faceCornerPerm .D = Equiv.swap 0 3 * Equiv.swap 3 7 * Equiv.swap 7 5 := by
  ext c; fin_cases c <;> decide
/-- Explicit 4-cycle evaluation for `faceCornerPerm .F` (`0 ↦ 5 ↦ 4 ↦ 1 ↦ 0`). -/
theorem faceCornerPerm_F :
    faceCornerPerm .F = Equiv.swap 0 5 * Equiv.swap 5 4 * Equiv.swap 4 1 := by
  ext c; fin_cases c <;> decide
/-- Explicit 4-cycle evaluation for `faceCornerPerm .L` (`4 ↦ 5 ↦ 7 ↦ 6 ↦ 4`). -/
theorem faceCornerPerm_L :
    faceCornerPerm .L = Equiv.swap 4 5 * Equiv.swap 5 7 * Equiv.swap 7 6 := by
  ext c; fin_cases c <;> decide
/-- Explicit 4-cycle evaluation for `faceCornerPerm .R` (`0 ↦ 1 ↦ 2 ↦ 3 ↦ 0`). -/
theorem faceCornerPerm_R :
    faceCornerPerm .R = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 := by
  ext c; fin_cases c <;> decide
/-- Explicit 4-cycle evaluation for `faceCornerPerm .U` (`1 ↦ 4 ↦ 6 ↦ 2 ↦ 1`). -/
theorem faceCornerPerm_U :
    faceCornerPerm .U = Equiv.swap 1 4 * Equiv.swap 4 6 * Equiv.swap 6 2 := by
  ext c; fin_cases c <;> decide

/-- Every face quarter turn acts as an odd 4-cycle on corners (`sign = -1`). -/
theorem sign_faceCornerPerm (f : CubeFace) : Equiv.Perm.sign (faceCornerPerm f) = -1 := by
  cases f
  · rw [faceCornerPerm_B]; exact sign_fourCycle (by decide) (by decide) (by decide)
  · rw [faceCornerPerm_D]; exact sign_fourCycle (by decide) (by decide) (by decide)
  · rw [faceCornerPerm_F]; exact sign_fourCycle (by decide) (by decide) (by decide)
  · rw [faceCornerPerm_L]; exact sign_fourCycle (by decide) (by decide) (by decide)
  · rw [faceCornerPerm_R]; exact sign_fourCycle (by decide) (by decide) (by decide)
  · rw [faceCornerPerm_U]; exact sign_fourCycle (by decide) (by decide) (by decide)

/-- The permutation of the 12 edges induced by a clockwise $90^\circ$ rotation of face `f`,
obtained by restricting `sliceSpatialPerm f` along `edgeCoordEquiv`. -/
@[expose] def faceEdgePerm (f : CubeFace) : Equiv.Perm (Fin 12) :=
  edgeCoordEquiv.symm.permCongr (sliceSpherePerm f 2)

lemma faceEdgePerm_def (f : CubeFace) :
    faceEdgePerm f = edgeCoordEquiv.symm.permCongr (sliceSpherePerm f 2) := rfl

/-- Applying `faceEdgePerm f` transports `edgeCoord` via `sliceSpatialPerm f`. -/
@[simp, grind =]
theorem edgeCoord_faceEdgePerm (f : CubeFace) (e : Fin 12) :
    edgeCoord (faceEdgePerm f e) = sliceSpatialPerm f (edgeCoord e) := by
  change (edgeCoordEquiv (edgeCoordEquiv.symm (sliceSpherePerm f 2 (edgeCoordEquiv e)))).1
    = sliceSpatialPerm f (edgeCoord e)
  rw [edgeCoordEquiv.apply_symm_apply]
  rfl

/-- `faceEdgePerm f` has order dividing `4`. -/
theorem faceEdgePerm_pow_four (f : CubeFace) : faceEdgePerm f ^ 4 = 1 := by
  rw [faceEdgePerm_def, permCongr_pow, sliceSpherePerm_pow_four]
  ext e; simp

/-- Explicit 4-cycle evaluation for `faceEdgePerm .B` (`0 ↦ 1 ↦ 3 ↦ 2 ↦ 0`). -/
theorem faceEdgePerm_B :
    faceEdgePerm .B = Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2 := by
  ext e; fin_cases e <;> decide
/-- Explicit 4-cycle evaluation for `faceEdgePerm .D` (`1 ↦ 4 ↦ 9 ↦ 6 ↦ 1`). -/
theorem faceEdgePerm_D :
    faceEdgePerm .D = Equiv.swap 1 4 * Equiv.swap 4 9 * Equiv.swap 9 6 := by
  ext e; fin_cases e <;> decide
/-- Explicit 4-cycle evaluation for `faceEdgePerm .F` (`8 ↦ 10 ↦ 11 ↦ 9 ↦ 8`). -/
theorem faceEdgePerm_F :
    faceEdgePerm .F = Equiv.swap 8 10 * Equiv.swap 10 11 * Equiv.swap 11 9 := by
  ext e; fin_cases e <;> decide
/-- Explicit 4-cycle evaluation for `faceEdgePerm .L` (`0 ↦ 5 ↦ 8 ↦ 4 ↦ 0`). -/
theorem faceEdgePerm_L :
    faceEdgePerm .L = Equiv.swap 0 5 * Equiv.swap 5 8 * Equiv.swap 8 4 := by
  ext e; fin_cases e <;> decide
/-- Explicit 4-cycle evaluation for `faceEdgePerm .R` (`3 ↦ 6 ↦ 11 ↦ 7 ↦ 3`). -/
theorem faceEdgePerm_R :
    faceEdgePerm .R = Equiv.swap 3 6 * Equiv.swap 6 11 * Equiv.swap 11 7 := by
  ext e; fin_cases e <;> decide
/-- Explicit 4-cycle evaluation for `faceEdgePerm .U` (`2 ↦ 7 ↦ 10 ↦ 5 ↦ 2`). -/
theorem faceEdgePerm_U :
    faceEdgePerm .U = Equiv.swap 2 7 * Equiv.swap 7 10 * Equiv.swap 10 5 := by
  ext e; fin_cases e <;> decide

/-- Every face quarter turn acts as an odd 4-cycle on edges (`sign = -1`). -/
theorem sign_faceEdgePerm (f : CubeFace) : Equiv.Perm.sign (faceEdgePerm f) = -1 := by
  cases f
  · rw [faceEdgePerm_B]; exact sign_fourCycle (by decide) (by decide) (by decide)
  · rw [faceEdgePerm_D]; exact sign_fourCycle (by decide) (by decide) (by decide)
  · rw [faceEdgePerm_F]; exact sign_fourCycle (by decide) (by decide) (by decide)
  · rw [faceEdgePerm_L]; exact sign_fourCycle (by decide) (by decide) (by decide)
  · rw [faceEdgePerm_R]; exact sign_fourCycle (by decide) (by decide) (by decide)
  · rw [faceEdgePerm_U]; exact sign_fourCycle (by decide) (by decide) (by decide)

/-- Canonical local sticker reference frame at corner `c : Fin 8`, indexing its three face
normals in cyclic spatial order with `0` along the $z$-axis. -/
@[expose] def cornerFrame (c : Fin 8) : ZMod 3 → (CubeAxis → ℤ) :=
  let p := cornerCoord c
  fun k ↦ if k = 0 then (fun | .x => 0 | .y => 0 | .z => p .z)
    else if p .x * p .y * p .z = 1 then
      (if k = 1 then (fun | .x => p .x | .y => 0 | .z => 0)
       else (fun | .x => 0 | .y => p .y | .z => 0))
    else
      (if k = 1 then (fun | .x => 0 | .y => p .y | .z => 0)
       else (fun | .x => p .x | .y => 0 | .z => 0))
lemma cornerFrame_def (c : Fin 8) (k : ZMod 3) :
    cornerFrame c k =
      if k = 0 then (fun | .x => 0 | .y => 0 | .z => cornerCoord c .z)
      else if cornerCoord c .x * cornerCoord c .y * cornerCoord c .z = 1 then
        (if k = 1 then (fun | .x => cornerCoord c .x | .y => 0 | .z => 0)
         else (fun | .x => 0 | .y => cornerCoord c .y | .z => 0))
      else
        (if k = 1 then (fun | .x => 0 | .y => cornerCoord c .y | .z => 0)
         else (fun | .x => cornerCoord c .x | .y => 0 | .z => 0)) := rfl
/-- The three sticker normals in `cornerFrame c` are pairwise distinct. -/
theorem cornerFrame_injective (c : Fin 8) : Function.Injective (cornerFrame c) := by
  intro k₁ k₂ h; revert c k₁ k₂; decide

/-- Canonical local sticker reference frame at edge `e : Fin 12`, placing the $z$-sticker first
when `p .z ≠ 0` and the $x$-sticker first otherwise. -/
@[expose] def edgeFrame (e : Fin 12) : ZMod 2 → (CubeAxis → ℤ) :=
  let p := edgeCoord e
  fun k ↦ if p .z ≠ 0 then
      (if k = 0 then (fun | .x => 0 | .y => 0 | .z => p .z)
       else (fun | .x => p .x | .y => p .y | .z => 0))
    else
      (if k = 0 then (fun | .x => p .x | .y => 0 | .z => 0)
       else (fun | .x => 0 | .y => p .y | .z => 0))
lemma edgeFrame_def (e : Fin 12) (k : ZMod 2) :
    edgeFrame e k =
      if edgeCoord e .z ≠ 0 then
        (if k = 0 then (fun | .x => 0 | .y => 0 | .z => edgeCoord e .z)
         else (fun | .x => edgeCoord e .x | .y => edgeCoord e .y | .z => 0))
      else
        (if k = 0 then (fun | .x => edgeCoord e .x | .y => 0 | .z => 0)
         else (fun | .x => 0 | .y => edgeCoord e .y | .z => 0)) := rfl
/-- The two sticker normals in `edgeFrame e` are distinct. -/
theorem edgeFrame_injective (e : Fin 12) : Function.Injective (edgeFrame e) := by
  intro k₁ k₂ h; revert e k₁ k₂; decide

/-- Spatial embedding of corner stickers `(c, k) ∈ Fin 8 × ZMod 3` into position-normal pairs
in $\mathbb{Z}^3 \times \mathbb{Z}^3$. -/
@[expose] def cornerStickerEmbed : Fin 8 × ZMod 3 → (CubeAxis → ℤ) × (CubeAxis → ℤ) :=
  fun ck ↦ (cornerCoord ck.1, cornerFrame ck.1 ck.2)
lemma cornerStickerEmbed_def (ck : Fin 8 × ZMod 3) :
    cornerStickerEmbed ck = (cornerCoord ck.1, cornerFrame ck.1 ck.2) := rfl
/-- `cornerStickerEmbed` is injective on `Fin 8 × ZMod 3`. -/
theorem cornerStickerEmbed_injective : Function.Injective cornerStickerEmbed := by
  rintro ⟨c₁, k₁⟩ ⟨c₂, k₂⟩ h
  have hc : c₁ = c₂ := cornerCoord_injective (congrArg Prod.fst h); subst hc
  exact Prod.ext rfl (cornerFrame_injective c₁ (congrArg Prod.snd h))

/-- Spatial embedding of edge stickers `(e, k) ∈ Fin 12 × ZMod 2` into position-normal pairs
in $\mathbb{Z}^3 \times \mathbb{Z}^3$. -/
@[expose] def edgeStickerEmbed : Fin 12 × ZMod 2 → (CubeAxis → ℤ) × (CubeAxis → ℤ) :=
  fun ek ↦ (edgeCoord ek.1, edgeFrame ek.1 ek.2)
lemma edgeStickerEmbed_def (ek : Fin 12 × ZMod 2) :
    edgeStickerEmbed ek = (edgeCoord ek.1, edgeFrame ek.1 ek.2) := rfl
/-- `edgeStickerEmbed` is injective on `Fin 12 × ZMod 2`. -/
theorem edgeStickerEmbed_injective : Function.Injective edgeStickerEmbed := by
  rintro ⟨e₁, k₁⟩ ⟨e₂, k₂⟩ h
  have he : e₁ = e₂ := edgeCoord_injective (congrArg Prod.fst h); subst he
  exact Prod.ext rfl (edgeFrame_injective e₁ (congrArg Prod.snd h))

/-- Spatial action of rotating the `f`-slice on position-normal pairs `(p, u) ∈ ℤ³ × ℤ³`. -/
@[expose] def sliceFrameMap (f : CubeFace) :
    (CubeAxis → ℤ) × (CubeAxis → ℤ) → (CubeAxis → ℤ) × (CubeAxis → ℤ) :=
  fun pu ↦ if intDot pu.1 f.normal = 1 then
      (spatialQuarterTurn f.normal pu.1, spatialQuarterTurn f.normal pu.2) else pu
lemma sliceFrameMap_def (f : CubeFace) (pu : (CubeAxis → ℤ) × (CubeAxis → ℤ)) :
    sliceFrameMap f pu = if intDot pu.1 f.normal = 1 then
      (spatialQuarterTurn f.normal pu.1, spatialQuarterTurn f.normal pu.2) else pu := rfl
@[simp, grind =] lemma sliceFrameMap_apply (f : CubeFace) (p u : CubeAxis → ℤ) :
    sliceFrameMap f (p, u) = if intDot p f.normal = 1 then
      (spatialQuarterTurn f.normal p, spatialQuarterTurn f.normal u) else (p, u) := rfl

private theorem sliceFrameMap_iterate (f : CubeFace) (n : ℕ)
    (pu : (CubeAxis → ℤ) × (CubeAxis → ℤ)) :
    (sliceFrameMap f)^[n] pu = if intDot pu.1 f.normal = 1 then
      ((spatialQuarterTurn f.normal)^[n] pu.1, (spatialQuarterTurn f.normal)^[n] pu.2) else pu := by
  induction n generalizing pu with
  | zero => simp
  | succ n ih =>
    rcases pu with ⟨p, u⟩
    rw [Function.iterate_succ_apply, ih]
    by_cases hp : intDot p f.normal = 1
    · have hp' : intDot (spatialQuarterTurn f.normal p) f.normal = 1 := by
        rw [intDot_spatialQuarterTurn_normal, hp]
      simp only [sliceFrameMap_apply, hp, ↓reduceIte, hp']
      rw [← Function.iterate_succ_apply (spatialQuarterTurn f.normal) n p,
        ← Function.iterate_succ_apply (spatialQuarterTurn f.normal) n u]
    · simp only [sliceFrameMap_apply, hp, ↓reduceIte]

/-- Four applications of `sliceFrameMap f` act as the identity on all position-normal pairs. -/
theorem sliceFrameMap_iterate_four (f : CubeFace) (pu : (CubeAxis → ℤ) × (CubeAxis → ℤ)) :
    (sliceFrameMap f)^[4] pu = pu := by
  rw [sliceFrameMap_iterate]
  split_ifs
  · exact Prod.ext (spatialQuarterTurn_iterate_four f pu.1) (spatialQuarterTurn_iterate_four f pu.2)
  · rfl

/-- Slice frame maps of opposite faces commute everywhere because their slices are disjoint. -/
theorem commute_sliceFrameMap_opposite (f : CubeFace)
    (pu : (CubeAxis → ℤ) × (CubeAxis → ℤ)) :
    sliceFrameMap f (sliceFrameMap f.opposite pu) =
      sliceFrameMap f.opposite (sliceFrameMap f pu) := by
  rcases pu with ⟨p, u⟩
  by_cases hp : intDot p f.normal = 1
  · have hopp : intDot p f.opposite.normal ≠ 1 := by rw [intDot_normal_opposite, hp]; decide
    have hrot : intDot (spatialQuarterTurn f.normal p) f.opposite.normal ≠ 1 := by
      rw [intDot_normal_opposite, intDot_spatialQuarterTurn_normal, hp]; decide
    simp only [sliceFrameMap_apply, hp, hopp, hrot, ↓reduceIte]
  · by_cases hopp : intDot p f.opposite.normal = 1
    · have hrot : intDot (spatialQuarterTurn f.opposite.normal p) f.normal ≠ 1 := by
        intro h
        have hneg : intDot (spatialQuarterTurn f.opposite.normal p) f.opposite.normal = -1 := by
          rw [intDot_normal_opposite, h]
        rw [intDot_spatialQuarterTurn_normal, hopp] at hneg
        exact absurd hneg (by decide)
      simp only [sliceFrameMap_apply, hp, hopp, hrot, ↓reduceIte]
    · simp only [sliceFrameMap_apply, hp, hopp, ↓reduceIte]

/-- The `ZMod 3` orientation twist assigned at target corner `c` by a clockwise quarter turn
of face `f`. -/
@[expose] def faceCornerTwist (f : CubeFace) (c : Fin 8) : Multiplicative (ZMod 3) :=
  if cornerOnFace f c then
    match f.axis with
    | .z => 1
    | .x => if cornerCoord c .x * cornerCoord c .y * cornerCoord c .z = 1 then
        Multiplicative.ofAdd 2 else Multiplicative.ofAdd 1
    | .y => if cornerCoord c .x * cornerCoord c .y * cornerCoord c .z = 1 then
        Multiplicative.ofAdd 1 else Multiplicative.ofAdd 2
  else 1
lemma faceCornerTwist_def (f : CubeFace) (c : Fin 8) :
    faceCornerTwist f c =
      if cornerOnFace f c then
        match f.axis with
        | .z => 1
        | .x => if cornerCoord c .x * cornerCoord c .y * cornerCoord c .z = 1 then
            Multiplicative.ofAdd 2 else Multiplicative.ofAdd 1
        | .y => if cornerCoord c .x * cornerCoord c .y * cornerCoord c .z = 1 then
            Multiplicative.ofAdd 1 else Multiplicative.ofAdd 2
      else 1 := rfl
/-- Corners not on face `f` receive trivial twist `1`. -/
theorem faceCornerTwist_of_not_cornerOnFace {f : CubeFace} {c : Fin 8}
    (hc : cornerOnFace f c = false) : faceCornerTwist f c = 1 := by
  simp [faceCornerTwist_def, hc]
/-- **Corner sticker-frame transport identity**: rotating a corner's local reference frame in
$\mathbb{Z}^3$ shifts its frame index by `faceCornerTwist f (faceCornerPerm f c)`. -/
theorem cornerFrame_sliceSpatialPerm (f : CubeFace) (c : Fin 8) (k : ZMod 3) :
    (if intDot (cornerCoord c) f.normal = 1 then spatialQuarterTurn f.normal else id)
        (cornerFrame c k) =
      cornerFrame (faceCornerPerm f c)
        (Multiplicative.toAdd (faceCornerTwist f (faceCornerPerm f c)) + k) := by
  funext a; cases f <;> cases a <;> (revert c k; decide)

/-- The `ZMod 2` orientation flip assigned at target edge `e` by a clockwise quarter turn
of face `f`. -/
@[expose] def faceEdgeFlip (f : CubeFace) (e : Fin 12) : Multiplicative (ZMod 2) :=
  if edgeOnFace f e && f.axis == .x then Multiplicative.ofAdd 1 else 1
lemma faceEdgeFlip_def (f : CubeFace) (e : Fin 12) :
    faceEdgeFlip f e =
      if edgeOnFace f e && f.axis == .x then Multiplicative.ofAdd 1 else 1 := rfl
/-- Edges not on face `f` receive trivial flip `1`. -/
theorem faceEdgeFlip_of_not_edgeOnFace {f : CubeFace} {e : Fin 12}
    (he : edgeOnFace f e = false) : faceEdgeFlip f e = 1 := by
  simp [faceEdgeFlip_def, he]
/-- **Edge sticker-frame transport identity**: rotating an edge's local reference frame in
$\mathbb{Z}^3$ shifts its frame index by `faceEdgeFlip f (faceEdgePerm f e)`. -/
theorem edgeFrame_sliceSpatialPerm (f : CubeFace) (e : Fin 12) (k : ZMod 2) :
    (if intDot (edgeCoord e) f.normal = 1 then spatialQuarterTurn f.normal else id)
        (edgeFrame e k) =
      edgeFrame (faceEdgePerm f e)
        (Multiplicative.toAdd (faceEdgeFlip f (faceEdgePerm f e)) + k) := by
  funext a; cases f <;> cases a <;> (revert e k; decide)

end SpatialPermutationsAndFrames

section WreathAndSubgroups

/-- Full corner wreath product `Multiplicative (ZMod 3) ≀ Sym(Fin 8)` (carrier of the Pocket
cube). -/
abbrev CornerWreath : Type := TauCeti.WreathProduct (Multiplicative (ZMod 3)) (Fin 8)

/-- Full edge wreath product `Multiplicative (ZMod 2) ≀ Sym(Fin 12)`. -/
abbrev EdgeWreath : Type := TauCeti.WreathProduct (Multiplicative (ZMod 2)) (Fin 12)

/-- Ambient wreath-product group `CornerWreath × EdgeWreath` containing the Rubik's cube
group. -/
abbrev AmbientCube : Type := CornerWreath × EdgeWreath

/-- Computable `Fintype` instance on `CornerWreath` via `SemidirectProduct.equivProd`. -/
scoped instance instFintypeCornerWreath : Fintype CornerWreath :=
  Fintype.ofEquiv ((Fin 8 → ZMod 3) × Equiv.Perm (Fin 8))
    (((Equiv.piCongrRight fun _ ↦ Multiplicative.ofAdd).prodCongr (Equiv.refl _)).trans
      SemidirectProduct.equivProd.symm)

/-- Computable `Fintype` instance on `EdgeWreath` via `SemidirectProduct.equivProd`. -/
scoped instance instFintypeEdgeWreath : Fintype EdgeWreath :=
  Fintype.ofEquiv ((Fin 12 → ZMod 2) × Equiv.Perm (Fin 12))
    (((Equiv.piCongrRight fun _ ↦ Multiplicative.ofAdd).prodCongr (Equiv.refl _)).trans
      SemidirectProduct.equivProd.symm)

/-- The cardinality of `CornerWreath` is $3^8 \cdot 8!$. -/
theorem card_cornerWreath :
    Fintype.card CornerWreath = 3 ^ 8 * Nat.factorial 8 := by
  rw [Fintype.card_eq_nat_card, TauCeti.WreathProduct.card]
  simp [Nat.card_eq_fintype_card]

/-- The cardinality of `EdgeWreath` is $2^{12} \cdot 12!$. -/
theorem card_edgeWreath :
    Fintype.card EdgeWreath = 2 ^ 12 * Nat.factorial 12 := by
  rw [Fintype.card_eq_nat_card, TauCeti.WreathProduct.card]
  simp [Nat.card_eq_fintype_card]

/-- The corner wreath-product generator corresponding to a clockwise quarter turn of face `f`. -/
@[expose] def faceCornerGen (f : CubeFace) : CornerWreath := ⟨faceCornerTwist f, faceCornerPerm f⟩
lemma faceCornerGen_def (f : CubeFace) :
    faceCornerGen f = ⟨faceCornerTwist f, faceCornerPerm f⟩ := rfl
@[simp, grind =] lemma faceCornerGen_left (f : CubeFace) :
    (faceCornerGen f).left = faceCornerTwist f := rfl
@[simp, grind =] lemma faceCornerGen_right (f : CubeFace) :
    (faceCornerGen f).right = faceCornerPerm f := rfl

/-- The edge wreath-product generator corresponding to a clockwise quarter turn of face `f`. -/
@[expose] def faceEdgeGen (f : CubeFace) : EdgeWreath := ⟨faceEdgeFlip f, faceEdgePerm f⟩
lemma faceEdgeGen_def (f : CubeFace) :
    faceEdgeGen f = ⟨faceEdgeFlip f, faceEdgePerm f⟩ := rfl
@[simp, grind =] lemma faceEdgeGen_left (f : CubeFace) :
    (faceEdgeGen f).left = faceEdgeFlip f := rfl
@[simp, grind =] lemma faceEdgeGen_right (f : CubeFace) :
    (faceEdgeGen f).right = faceEdgePerm f := rfl

/-- The ambient cube generator corresponding to a clockwise quarter turn of face `f`. -/
@[expose] def faceGen (f : CubeFace) : AmbientCube := (faceCornerGen f, faceEdgeGen f)
lemma faceGen_def (f : CubeFace) : faceGen f = (faceCornerGen f, faceEdgeGen f) := rfl
@[simp, grind =] lemma faceGen_fst (f : CubeFace) : (faceGen f).1 = faceCornerGen f := rfl
@[simp, grind =] lemma faceGen_snd (f : CubeFace) : (faceGen f).2 = faceEdgeGen f := rfl

/-- The imprimitive action of `faceCornerGen f` on `Fin 8 × ZMod 3` intertwines
`cornerStickerEmbed` with `sliceFrameMap f`. -/
theorem cornerStickerEmbed_smul_faceCornerGen (f : CubeFace) (x : Fin 8 × ZMod 3) :
    cornerStickerEmbed (faceCornerGen f • x) = sliceFrameMap f (cornerStickerEmbed x) := by
  rcases x with ⟨c, k⟩
  rw [TauCeti.WreathProduct.imprimitive_smul, cornerStickerEmbed_def, sliceFrameMap_apply,
    cornerStickerEmbed_def, faceCornerGen_right, faceCornerGen_left,
    cornerCoord_faceCornerPerm, sliceSpatialPerm_def]
  have hfr := cornerFrame_sliceSpatialPerm f c k
  have hsmul : faceCornerTwist f (faceCornerPerm f c) • k =
      Multiplicative.toAdd (faceCornerTwist f (faceCornerPerm f c)) + k := rfl
  rw [hsmul, ← hfr]
  split_ifs <;> rfl

/-- The imprimitive action of `faceEdgeGen f` on `Fin 12 × ZMod 2` intertwines
`edgeStickerEmbed` with `sliceFrameMap f`. -/
theorem edgeStickerEmbed_smul_faceEdgeGen (f : CubeFace) (x : Fin 12 × ZMod 2) :
    edgeStickerEmbed (faceEdgeGen f • x) = sliceFrameMap f (edgeStickerEmbed x) := by
  rcases x with ⟨e, k⟩
  rw [TauCeti.WreathProduct.imprimitive_smul, edgeStickerEmbed_def, sliceFrameMap_apply,
    edgeStickerEmbed_def, faceEdgeGen_right, faceEdgeGen_left,
    edgeCoord_faceEdgePerm, sliceSpatialPerm_def]
  have hfr := edgeFrame_sliceSpatialPerm f e k
  have hsmul : faceEdgeFlip f (faceEdgePerm f e) • k =
      Multiplicative.toAdd (faceEdgeFlip f (faceEdgePerm f e)) + k := rfl
  rw [hsmul, ← hfr]
  split_ifs <;> rfl

private theorem imprimitive_zmod_eq_of_forall {n m : ℕ}
    {w z : TauCeti.WreathProduct (Multiplicative (ZMod n)) (Fin m)}
    (h : ∀ x : Fin m × ZMod n, w • x = z • x) : w = z := by
  have : FaithfulSMul (Multiplicative (ZMod n)) (ZMod n) :=
    ⟨fun {a b} hab ↦ Multiplicative.toAdd.injective (by
      have h0 : a.toAdd + (0 : ZMod n) = b.toAdd + 0 := hab 0
      simpa using h0)⟩
  exact TauCeti.WreathProduct.imprimitiveToPerm_injective
    (Multiplicative (ZMod n)) (Fin m) (ZMod n) (Equiv.ext fun x ↦ by simpa using h x)

private theorem smul_pow_intertwine {G X Y : Type*} [Monoid G] [MulAction G X]
    (embed : X → Y) (g : G) (step : Y → Y)
    (hstep : ∀ x : X, embed (g • x) = step (embed x)) (n : ℕ) (x : X) :
    embed ((g ^ n) • x) = step^[n] (embed x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, hstep, ih, ← Function.iterate_succ_apply' step n _]

/-- Four quarter turns of a face act trivially on corners and corner orientations. -/
theorem faceCornerGen_pow_four (f : CubeFace) : faceCornerGen f ^ 4 = 1 := by
  apply imprimitive_zmod_eq_of_forall; intro x; apply cornerStickerEmbed_injective
  rw [smul_pow_intertwine cornerStickerEmbed (faceCornerGen f) (sliceFrameMap f)
    (cornerStickerEmbed_smul_faceCornerGen f) 4 x, sliceFrameMap_iterate_four, one_smul]

/-- Four quarter turns of a face act trivially on edges and edge orientations. -/
theorem faceEdgeGen_pow_four (f : CubeFace) : faceEdgeGen f ^ 4 = 1 := by
  apply imprimitive_zmod_eq_of_forall; intro x; apply edgeStickerEmbed_injective
  rw [smul_pow_intertwine edgeStickerEmbed (faceEdgeGen f) (sliceFrameMap f)
    (edgeStickerEmbed_smul_faceEdgeGen f) 4 x, sliceFrameMap_iterate_four, one_smul]

/-- Every face quarter-turn generator satisfies `faceGen f ^ 4 = 1`. -/
theorem faceGen_pow_four (f : CubeFace) : faceGen f ^ 4 = 1 :=
  Prod.ext (faceCornerGen_pow_four f) (faceEdgeGen_pow_four f)

/-- Every corner face generator is nontrivial. -/
theorem faceCornerGen_ne_one (f : CubeFace) : faceCornerGen f ≠ 1 := by
  intro h; have hperm : faceCornerPerm f = 1 := congrArg SemidirectProduct.right h
  have hsign := sign_faceCornerPerm f; rw [hperm, map_one] at hsign
  exact absurd hsign (by decide)

/-- Every edge face generator is nontrivial. -/
theorem faceEdgeGen_ne_one (f : CubeFace) : faceEdgeGen f ≠ 1 := by
  intro h; have hperm : faceEdgePerm f = 1 := congrArg SemidirectProduct.right h
  have hsign := sign_faceEdgePerm f; rw [hperm, map_one] at hsign
  exact absurd hsign (by decide)

/-- Every ambient face generator is nontrivial. -/
theorem faceGen_ne_one (f : CubeFace) : faceGen f ≠ 1 :=
  fun h ↦ faceCornerGen_ne_one f (congrArg Prod.fst h)

private theorem orderOf_eq_four_of_pow_four {G : Type*} [Group G] {g : G}
    (h4 : g ^ 4 = 1) (h2 : g ^ 2 ≠ 1) : orderOf g = 4 := by
  have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hpos : 0 < orderOf g := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hdvd)
  have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hne1 : orderOf g ≠ 1 := fun h1 ↦ h2 (by rw [orderOf_eq_one_iff.mp h1, one_pow])
  have hne2 : orderOf g ≠ 2 := fun h2' ↦ h2 (by rw [← h2', pow_orderOf_eq_one])
  have hne3 : orderOf g ≠ 3 := fun h3 ↦ by rw [h3] at hdvd; exact absurd hdvd (by decide)
  omega

/-- Every corner face generator has exact order `4`. -/
theorem orderOf_faceCornerGen (f : CubeFace) : orderOf (faceCornerGen f) = 4 := by
  refine orderOf_eq_four_of_pow_four (faceCornerGen_pow_four f) fun h ↦ ?_
  have hperm : faceCornerPerm f ^ 2 = 1 := by
    simpa [map_pow] using
      congrArg (SemidirectProduct.rightHom : CornerWreath →* Equiv.Perm (Fin 8)) h
  have hex : ∃ c : Fin 8, (faceCornerPerm f ^ 2) c ≠ c := by cases f <;> decide
  obtain ⟨c, hc⟩ := hex; exact hc (by rw [hperm]; rfl)

/-- Every edge face generator has exact order `4`. -/
theorem orderOf_faceEdgeGen (f : CubeFace) : orderOf (faceEdgeGen f) = 4 := by
  refine orderOf_eq_four_of_pow_four (faceEdgeGen_pow_four f) fun h ↦ ?_
  have hperm : faceEdgePerm f ^ 2 = 1 := by
    simpa [map_pow] using
      congrArg (SemidirectProduct.rightHom : EdgeWreath →* Equiv.Perm (Fin 12)) h
  have hex : ∃ e : Fin 12, (faceEdgePerm f ^ 2) e ≠ e := by cases f <;> decide
  obtain ⟨e, he⟩ := hex; exact he (by rw [hperm]; rfl)

/-- Every ambient face generator has exact order `4`. -/
theorem orderOf_faceGen (f : CubeFace) : orderOf (faceGen f) = 4 := by
  have hdvd : orderOf (faceGen f) ∣ 4 := orderOf_dvd_of_pow_eq_one (faceGen_pow_four f)
  have hcorner : orderOf (faceCornerGen f) ∣ orderOf (faceGen f) :=
    orderOf_dvd_of_pow_eq_one (congrArg Prod.fst (pow_orderOf_eq_one (faceGen f)))
  rw [orderOf_faceCornerGen] at hcorner
  exact Nat.dvd_antisymm hdvd hcorner

private theorem pow_val_mul_mod_four {G : Type*} [Monoid G] {g : G} (hg : g ^ 4 = 1)
    (q₁ q₂ : ZMod 4) : g ^ q₁.val * g ^ q₂.val = g ^ (q₁ + q₂).val := by
  rw [← pow_add, ZMod.val_add]
  conv_lhs => rw [← Nat.div_add_mod (q₁.val + q₂.val) 4, pow_add, pow_mul, hg, one_pow, one_mul]

private theorem zmod_four_eq_of_pow_val_eq {G : Type*} [Group G] {g : G} (hord : orderOf g = 4)
    {q₁ q₂ : ZMod 4} (h : g ^ q₁.val = g ^ q₂.val) : q₁ = q₂ := by
  have hpow : g ^ 4 = 1 := by rw [← hord, pow_orderOf_eq_one]
  have h1 : g ^ (q₁ - q₂).val = 1 := by
    have hinv : (g ^ q₂.val)⁻¹ = g ^ (-q₂).val := by
      apply inv_eq_of_mul_eq_one_right
      rw [pow_val_mul_mod_four hpow, add_neg_cancel]; simp
    rw [sub_eq_add_neg, ← pow_val_mul_mod_four hpow, ← hinv, h, mul_inv_cancel]
  have hdvd : 4 ∣ (q₁ - q₂).val :=
    Nat.dvd_trans hord.symm.dvd (orderOf_dvd_of_pow_eq_one h1)
  have hv : (q₁ - q₂).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)
  exact sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (q₁ - q₂), hv, Nat.cast_zero])

/-- The `q`-quarter-turn move of face `f` (`q : ZMod 4`) in `AmbientCube`. -/
@[expose] def faceMove (f : CubeFace) (q : ZMod 4) : AmbientCube := faceGen f ^ q.val
lemma faceMove_def (f : CubeFace) (q : ZMod 4) : faceMove f q = faceGen f ^ q.val := rfl
/-- Zero quarter turns yield the identity element. -/
@[simp, grind =] theorem faceMove_zero (f : CubeFace) : faceMove f 0 = 1 := by simp [faceMove_def]
/-- One quarter turn equals the face generator `faceGen f`. -/
@[simp, grind =] theorem faceMove_one (f : CubeFace) : faceMove f 1 = faceGen f := by
  rw [faceMove_def, show (1 : ZMod 4).val = 1 from rfl, pow_one]
/-- Sequential quarter turns of the same face compose additively modulo `4`. -/
theorem faceMove_mul (f : CubeFace) (q₁ q₂ : ZMod 4) :
    faceMove f q₁ * faceMove f q₂ = faceMove f (q₁ + q₂) :=
  pow_val_mul_mod_four (faceGen_pow_four f) q₁ q₂
/-- Inverting a face move negates its quarter-turn count modulo `4`. -/
theorem faceMove_inv (f : CubeFace) (q : ZMod 4) : (faceMove f q)⁻¹ = faceMove f (-q) := by
  apply inv_eq_of_mul_eq_one_right; rw [faceMove_mul, add_neg_cancel, faceMove_zero]
/-- Different quarter-turn counts modulo `4` on the same face yield distinct elements. -/
theorem faceMove_injective (f : CubeFace) : Function.Injective (faceMove f) :=
  fun _ _ h ↦ zmod_four_eq_of_pow_val_eq (orderOf_faceGen f) h

/-- The `q`-quarter-turn move of face `f` (`q : ZMod 4`) in `CornerWreath`. -/
@[expose] def pocketFaceMove (f : CubeFace) (q : ZMod 4) : CornerWreath := faceCornerGen f ^ q.val
lemma pocketFaceMove_def (f : CubeFace) (q : ZMod 4) :
    pocketFaceMove f q = faceCornerGen f ^ q.val := rfl
/-- Zero quarter turns yield the identity element in `CornerWreath`. -/
@[simp, grind =]
theorem pocketFaceMove_zero (f : CubeFace) : pocketFaceMove f 0 = 1 := by simp [pocketFaceMove_def]
/-- One quarter turn equals `faceCornerGen f` in `CornerWreath`. -/
@[simp, grind =] theorem pocketFaceMove_one (f : CubeFace) :
    pocketFaceMove f 1 = faceCornerGen f := by
  rw [pocketFaceMove_def, show (1 : ZMod 4).val = 1 from rfl, pow_one]
/-- Sequential quarter turns of the same face compose additively modulo `4` in `CornerWreath`. -/
theorem pocketFaceMove_mul (f : CubeFace) (q₁ q₂ : ZMod 4) :
    pocketFaceMove f q₁ * pocketFaceMove f q₂ = pocketFaceMove f (q₁ + q₂) :=
  pow_val_mul_mod_four (faceCornerGen_pow_four f) q₁ q₂
/-- Inverting a pocket-cube face move negates its quarter-turn count modulo `4`. -/
theorem pocketFaceMove_inv (f : CubeFace) (q : ZMod 4) :
    (pocketFaceMove f q)⁻¹ = pocketFaceMove f (-q) := by
  apply inv_eq_of_mul_eq_one_right; rw [pocketFaceMove_mul, add_neg_cancel, pocketFaceMove_zero]
/-- Different quarter-turn counts modulo `4` on the same face yield distinct elements in
`CornerWreath`. -/
theorem pocketFaceMove_injective (f : CubeFace) : Function.Injective (pocketFaceMove f) :=
  fun _ _ h ↦ zmod_four_eq_of_pow_val_eq (orderOf_faceCornerGen f) h

/-- Corner generators of opposite faces commute. -/
theorem commute_faceCornerGen_opposite (f : CubeFace) :
    Commute (faceCornerGen f) (faceCornerGen f.opposite) := by
  apply imprimitive_zmod_eq_of_forall; intro x; apply cornerStickerEmbed_injective
  rw [mul_smul, cornerStickerEmbed_smul_faceCornerGen, cornerStickerEmbed_smul_faceCornerGen,
    mul_smul, cornerStickerEmbed_smul_faceCornerGen, cornerStickerEmbed_smul_faceCornerGen]
  exact commute_sliceFrameMap_opposite f (cornerStickerEmbed x)

/-- Edge generators of opposite faces commute. -/
theorem commute_faceEdgeGen_opposite (f : CubeFace) :
    Commute (faceEdgeGen f) (faceEdgeGen f.opposite) := by
  apply imprimitive_zmod_eq_of_forall; intro x; apply edgeStickerEmbed_injective
  rw [mul_smul, edgeStickerEmbed_smul_faceEdgeGen, edgeStickerEmbed_smul_faceEdgeGen,
    mul_smul, edgeStickerEmbed_smul_faceEdgeGen, edgeStickerEmbed_smul_faceEdgeGen]
  exact commute_sliceFrameMap_opposite f (edgeStickerEmbed x)

/-- Ambient face generators of opposite faces commute. -/
theorem commute_faceGen_opposite (f : CubeFace) : Commute (faceGen f) (faceGen f.opposite) :=
  Prod.ext (commute_faceCornerGen_opposite f) (commute_faceEdgeGen_opposite f)

/-- Arbitrary quarter-turn moves of opposite faces commute in `AmbientCube`. -/
theorem commute_faceMove_opposite (f : CubeFace) (q₁ q₂ : ZMod 4) :
    Commute (faceMove f q₁) (faceMove f.opposite q₂) :=
  (commute_faceGen_opposite f).pow_pow q₁.val q₂.val

/-- Arbitrary quarter-turn moves of opposite faces commute in `CornerWreath`. -/
theorem commute_pocketFaceMove_opposite (f : CubeFace) (q₁ q₂ : ZMod 4) :
    Commute (pocketFaceMove f q₁) (pocketFaceMove f.opposite q₂) :=
  (commute_faceCornerGen_opposite f).pow_pow q₁.val q₂.val

/-- The $3 \times 3 \times 3$ Rubik's cube group, defined as the subgroup of `AmbientCube`
generated by the six face quarter-turn generators. -/
@[expose] def rubikCubeGroup : Subgroup AmbientCube := Subgroup.closure (Set.range faceGen)
lemma rubikCubeGroup_def : rubikCubeGroup = Subgroup.closure (Set.range faceGen) := rfl

/-- Every face quarter-turn generator belongs to `rubikCubeGroup`. -/
theorem faceGen_mem_rubikCubeGroup (f : CubeFace) : faceGen f ∈ rubikCubeGroup :=
  Subgroup.subset_closure ⟨f, rfl⟩
/-- Every face move belongs to `rubikCubeGroup`. -/
theorem faceMove_mem_rubikCubeGroup (f : CubeFace) (q : ZMod 4) :
    faceMove f q ∈ rubikCubeGroup :=
  Subgroup.pow_mem _ (faceGen_mem_rubikCubeGroup f) q.val

/-- The $2 \times 2 \times 2$ Pocket cube group, defined as the subgroup of `CornerWreath`
generated by the six corner face generators. -/
@[expose] def pocketCubeGroup : Subgroup CornerWreath := Subgroup.closure (Set.range faceCornerGen)
lemma pocketCubeGroup_def : pocketCubeGroup = Subgroup.closure (Set.range faceCornerGen) := rfl

/-- Every corner face generator belongs to `pocketCubeGroup`. -/
theorem faceCornerGen_mem_pocketCubeGroup (f : CubeFace) : faceCornerGen f ∈ pocketCubeGroup :=
  Subgroup.subset_closure ⟨f, rfl⟩
/-- Every pocket-cube face move belongs to `pocketCubeGroup`. -/
theorem pocketFaceMove_mem_pocketCubeGroup (f : CubeFace) (q : ZMod 4) :
    pocketFaceMove f q ∈ pocketCubeGroup :=
  Subgroup.pow_mem _ (faceCornerGen_mem_pocketCubeGroup f) q.val

/-- Projection from `AmbientCube` onto the corner wreath product `CornerWreath`. -/
@[expose] def ambientToCornerWreathHom : AmbientCube →* CornerWreath :=
  MonoidHom.fst CornerWreath EdgeWreath
lemma ambientToCornerWreathHom_def :
    ambientToCornerWreathHom = MonoidHom.fst CornerWreath EdgeWreath := rfl
@[simp, grind =] lemma ambientToCornerWreathHom_apply (g : AmbientCube) :
    ambientToCornerWreathHom g = g.1 := rfl
/-- Projection of a face generator onto `CornerWreath` is `faceCornerGen`. -/
theorem ambientToCornerWreathHom_faceGen (f : CubeFace) :
    ambientToCornerWreathHom (faceGen f) = faceCornerGen f := rfl
/-- Projection of a face move onto `CornerWreath` is `pocketFaceMove`. -/
theorem ambientToCornerWreathHom_faceMove (f : CubeFace) (q : ZMod 4) :
    ambientToCornerWreathHom (faceMove f q) = pocketFaceMove f q := rfl

/-- Projecting any element of `rubikCubeGroup` to `CornerWreath` lands in `pocketCubeGroup`. -/
theorem ambientToCornerWreathHom_mem_pocketCubeGroup {g : AmbientCube}
    (hg : g ∈ rubikCubeGroup) : ambientToCornerWreathHom g ∈ pocketCubeGroup := by
  have hle : rubikCubeGroup ≤ pocketCubeGroup.comap ambientToCornerWreathHom := by
    rw [rubikCubeGroup_def, Subgroup.closure_le]
    rintro _ ⟨f, rfl⟩
    exact faceCornerGen_mem_pocketCubeGroup f
  exact hle hg

/-- Projection homomorphism from `CornerWreath` to its underlying permutation on `Fin 8`. -/
@[expose]
def cornerWreathToPermHom : CornerWreath →* Equiv.Perm (Fin 8) := SemidirectProduct.rightHom
lemma cornerWreathToPermHom_def : cornerWreathToPermHom = SemidirectProduct.rightHom := rfl
@[simp, grind =] lemma cornerWreathToPermHom_apply (g : CornerWreath) :
    cornerWreathToPermHom g = g.right := rfl

/-- Projection homomorphism from `EdgeWreath` to its underlying permutation on `Fin 12`. -/
@[expose] def edgeWreathToPermHom : EdgeWreath →* Equiv.Perm (Fin 12) := SemidirectProduct.rightHom
lemma edgeWreathToPermHom_def : edgeWreathToPermHom = SemidirectProduct.rightHom := rfl
@[simp, grind =] lemma edgeWreathToPermHom_apply (g : EdgeWreath) :
    edgeWreathToPermHom g = g.right := rfl

/-- Homomorphism sending an element of `AmbientCube` to the permutation it induces on all 20
movable cubies (`Corner ⊕ Edge`). -/
@[expose] def ambientCubiePermHom : AmbientCube →* Equiv.Perm Cubie where
  toFun g := Equiv.sumCongr g.1.right g.2.right
  map_one' := by ext x; cases x <;> rfl
  map_mul' g₁ g₂ := by ext x; cases x <;> rfl

lemma ambientCubiePermHom_def (g : AmbientCube) :
    ambientCubiePermHom g = Equiv.sumCongr g.1.right g.2.right := rfl
@[simp, grind =] lemma ambientCubiePermHom_apply (g : AmbientCube) :
    ambientCubiePermHom g = Equiv.sumCongr g.1.right g.2.right := rfl
lemma ambientCubiePermHom_inl (g : AmbientCube) (c : Fin 8) :
    ambientCubiePermHom g (Sum.inl c) = Sum.inl (g.1.right c) := rfl
lemma ambientCubiePermHom_inr (g : AmbientCube) (e : Fin 12) :
    ambientCubiePermHom g (Sum.inr e) = Sum.inr (g.2.right e) := rfl

/-- Canonical surjective projection from `rubikCubeGroup` onto `pocketCubeGroup`, forgetting
edges. -/
@[expose] def rubikToPocketHom : rubikCubeGroup →* pocketCubeGroup :=
  (ambientToCornerWreathHom.comp rubikCubeGroup.subtype).codRestrict pocketCubeGroup
    fun g ↦ ambientToCornerWreathHom_mem_pocketCubeGroup g.2

lemma rubikToPocketHom_def :
    rubikToPocketHom =
      (ambientToCornerWreathHom.comp rubikCubeGroup.subtype).codRestrict pocketCubeGroup
        fun g ↦ ambientToCornerWreathHom_mem_pocketCubeGroup g.2 := rfl
@[simp, grind =] lemma rubikToPocketHom_apply (g : rubikCubeGroup) :
    (rubikToPocketHom g : CornerWreath) = ambientToCornerWreathHom (g : AmbientCube) := rfl

/-- `rubikToPocketHom` sends each face generator of the Rubik's cube to the corresponding
corner generator of the Pocket cube. -/
theorem rubikToPocketHom_faceGen (f : CubeFace) :
    rubikToPocketHom ⟨faceGen f, faceGen_mem_rubikCubeGroup f⟩ =
      ⟨faceCornerGen f, faceCornerGen_mem_pocketCubeGroup f⟩ := rfl

/-- The corner projection `rubikToPocketHom : rubikCubeGroup →* pocketCubeGroup` is
surjective. -/
theorem rubikToPocketHom_surjective : Function.Surjective rubikToPocketHom := by
  rintro ⟨y, hy⟩
  suffices h : ∃ g : rubikCubeGroup, (rubikToPocketHom g : CornerWreath) = y by
    obtain ⟨g, hg⟩ := h
    exact ⟨g, Subtype.ext hg⟩
  induction hy using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    exact ⟨⟨faceGen f, faceGen_mem_rubikCubeGroup f⟩, rfl⟩
  | one => exact ⟨1, by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨g₁, hg₁⟩ := ihx; obtain ⟨g₂, hg₂⟩ := ihy
    exact ⟨g₁ * g₂, by simp [hg₁, hg₂]⟩
  | inv x _ ihx =>
    obtain ⟨g, hg⟩ := ihx
    exact ⟨g⁻¹, by simp [hg]⟩

/-- Action of `rubikCubeGroup` on the 20 cubie positions. -/
@[expose] def rubikCubiePermHom : rubikCubeGroup →* Equiv.Perm Cubie :=
  ambientCubiePermHom.comp rubikCubeGroup.subtype
lemma rubikCubiePermHom_def :
    rubikCubiePermHom = ambientCubiePermHom.comp rubikCubeGroup.subtype := rfl
@[simp, grind =] lemma rubikCubiePermHom_apply (g : rubikCubeGroup) :
    rubikCubiePermHom g = ambientCubiePermHom (g : AmbientCube) := rfl

/-- Action of `rubikCubeGroup` on the 8 corner positions. -/
@[expose] def rubikCornerPermHom : rubikCubeGroup →* Equiv.Perm (Fin 8) :=
  (cornerWreathToPermHom.comp ambientToCornerWreathHom).comp rubikCubeGroup.subtype
lemma rubikCornerPermHom_def :
    rubikCornerPermHom =
      (cornerWreathToPermHom.comp ambientToCornerWreathHom).comp rubikCubeGroup.subtype := rfl
@[simp, grind =] lemma rubikCornerPermHom_apply (g : rubikCubeGroup) :
    rubikCornerPermHom g = (g : AmbientCube).1.right := rfl

/-- Action of `pocketCubeGroup` on the 8 corner positions. -/
@[expose] def pocketCornerPermHom : pocketCubeGroup →* Equiv.Perm (Fin 8) :=
  cornerWreathToPermHom.comp pocketCubeGroup.subtype
lemma pocketCornerPermHom_def :
    pocketCornerPermHom = cornerWreathToPermHom.comp pocketCubeGroup.subtype := rfl
@[simp, grind =] lemma pocketCornerPermHom_apply (g : pocketCubeGroup) :
    pocketCornerPermHom g = (g : CornerWreath).right := rfl

/-- `rubikCornerPermHom` factors through `rubikToPocketHom` and `pocketCornerPermHom`. -/
theorem rubikCornerPermHom_eq : rubikCornerPermHom = pocketCornerPermHom.comp rubikToPocketHom := by
  ext g c; rfl

/-- Face quarter turns preserve membership on any face sharing the same axis. -/
theorem cubieOnFace_faceGen (f₁ f₂ : CubeFace) (hax : f₁.axis = f₂.axis) (c : Cubie) :
    cubieOnFace f₁ (ambientCubiePermHom (faceGen f₂) c) = cubieOnFace f₁ c := by
  rw [cubieOnFace_def, cubieOnFace_def]
  have hcoord : cubieCoord (ambientCubiePermHom (faceGen f₂) c) =
      sliceSpatialPerm f₂ (cubieCoord c) := by
    cases c with | inl c => simp | inr e => simp
  rw [hcoord, intDot_sliceSpatialPerm_of_axis_eq hax]

private theorem cubieOnFace_faceGen_pow (f₁ f₂ : CubeFace) (hax : f₁.axis = f₂.axis) (n : ℕ)
    (c : Cubie) :
    cubieOnFace f₁ ((ambientCubiePermHom (faceGen f₂) ^ n) c) = cubieOnFace f₁ c := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, cubieOnFace_faceGen f₁ f₂ hax]
    exact ih c

/-- Arbitrary quarter-turn face moves preserve membership on any face sharing the same axis. -/
theorem cubieOnFace_faceMove (f₁ f₂ : CubeFace) (hax : f₁.axis = f₂.axis) (q : ZMod 4)
    (c : Cubie) :
    cubieOnFace f₁ (ambientCubiePermHom (faceMove f₂ q) c) = cubieOnFace f₁ c := by
  rw [faceMove_def, map_pow]
  exact cubieOnFace_faceGen_pow f₁ f₂ hax q.val c

/-- Corners not lying on face `f` are fixed by `faceCornerPerm f`. -/
theorem faceCornerPerm_of_not_cornerOnFace {f : CubeFace} {c : Fin 8}
    (hc : cornerOnFace f c = false) : faceCornerPerm f c = c := by
  apply cornerCoord_injective
  rw [cornerCoord_faceCornerPerm]
  apply sliceSpatialPerm_apply_of_not_mem
  rw [cornerOnFace_def, cubieOnFace_def, cubieCoord_inl] at hc
  exact decide_eq_false_iff_not.mp hc

/-- Edges not lying on face `f` are fixed by `faceEdgePerm f`. -/
theorem faceEdgePerm_of_not_edgeOnFace {f : CubeFace} {e : Fin 12}
    (he : edgeOnFace f e = false) : faceEdgePerm f e = e := by
  apply edgeCoord_injective
  rw [edgeCoord_faceEdgePerm]
  apply sliceSpatialPerm_apply_of_not_mem
  rw [edgeOnFace_def, cubieOnFace_def, cubieCoord_inr] at he
  exact decide_eq_false_iff_not.mp he

/-- Corner face permutations preserve corner membership on any face sharing the same axis. -/
theorem cornerOnFace_faceCornerPerm (f₁ f₂ : CubeFace) (hax : f₁.axis = f₂.axis) (c : Fin 8) :
    cornerOnFace f₁ (faceCornerPerm f₂ c) = cornerOnFace f₁ c := by
  rw [cornerOnFace_def, cornerOnFace_def, cubieOnFace_def, cubieOnFace_def,
    cubieCoord_inl, cubieCoord_inl, cornerCoord_faceCornerPerm,
    intDot_sliceSpatialPerm_of_axis_eq hax]

/-- Edge face permutations preserve edge membership on any face sharing the same axis. -/
theorem edgeOnFace_faceEdgePerm (f₁ f₂ : CubeFace) (hax : f₁.axis = f₂.axis) (e : Fin 12) :
    edgeOnFace f₁ (faceEdgePerm f₂ e) = edgeOnFace f₁ e := by
  rw [edgeOnFace_def, edgeOnFace_def, cubieOnFace_def, cubieOnFace_def,
    cubieCoord_inr, cubieCoord_inr, edgeCoord_faceEdgePerm,
    intDot_sliceSpatialPerm_of_axis_eq hax]

/-- Corner face generators preserve corner membership on any face sharing the same axis. -/
theorem cornerOnFace_faceCornerGen (f₁ f₂ : CubeFace) (hax : f₁.axis = f₂.axis) (c : Fin 8) :
    cornerOnFace f₁ ((faceCornerGen f₂).right c) = cornerOnFace f₁ c :=
  cornerOnFace_faceCornerPerm f₁ f₂ hax c

/-- Pocket-cube face moves preserve corner membership on any face sharing the same axis. -/
theorem cornerOnFace_pocketFaceMove (f₁ f₂ : CubeFace) (hax : f₁.axis = f₂.axis) (q : ZMod 4)
    (c : Fin 8) :
    cornerOnFace f₁ ((pocketFaceMove f₂ q).right c) = cornerOnFace f₁ c := by
  have h := cubieOnFace_faceMove f₁ f₂ hax q (Sum.inl c)
  rw [ambientCubiePermHom_apply, faceMove_def] at h
  simpa [pocketFaceMove_def] using h

end WreathAndSubgroups

end PaperLib.RubikCube
