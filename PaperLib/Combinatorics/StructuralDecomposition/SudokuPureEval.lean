module

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuBandWeight

/-!
# Exact Evaluation of Pure-Pure and Pure-Mixed Sudoku Orbits

This module evaluates `Matrix.innerSum` on all 5 Pure-Pure orbit representatives
(identical-signature triples `(s, s, s)`) and all 10 Pure-Mixed orbit representatives
paired against the canonical base band `(0, 0, 0)` in the 9×9 Sudoku band-contraction
decomposition.

Each theorem reduces `Matrix.innerSum` to a kernel-checked `rfl` verification via
`Matrix.innerSum_eq_evalOrbitFast` using the corresponding orbit-class parameters and
reduced contraction count (scaled by `1728`).

Declarations are placed in `namespace Matrix` to match `Matrix.innerSum` and preserve
API compatibility with downstream modules.

## Main declarations

* `Matrix.innerSum_pp_0` through `Matrix.innerSum_pp_4` (5 Pure-Pure orbit evaluations)
* `Matrix.innerSum_pm_0` through `Matrix.innerSum_pm_9` (10 Pure-Mixed orbit evaluations)
-/

namespace Matrix

/-- Exact inner contraction sum for Pure-Pure orbit `0` at `(0, 0, 0)`. -/
public theorem innerSum_pp_0 :
    innerSum (0, 0, 0) (0, 0, 0) = 1728 * 712212480 :=
  innerSum_eq_evalOrbitFast 0 36344967696 0 36344967696 0 36344967696 712212480 rfl

/-- Exact inner contraction sum for Pure-Pure orbit `1` at `(1, 1, 1)`. -/
public theorem innerSum_pp_1 :
    innerSum (0, 0, 0) (1, 1, 1) = 1728 * 646354944 :=
  innerSum_eq_evalOrbitFast 1 36344967696 1 36344967696 1 36344967696 646354944 rfl

/-- Exact inner contraction sum for Pure-Pure orbit `2` at `(11, 11, 11)`. -/
public theorem innerSum_pp_2 :
    innerSum (0, 0, 0) (11, 11, 11) = 1728 * 427124736 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 36344967696 2 36344967696 427124736 rfl

/-- Exact inner contraction sum for Pure-Pure orbit `3` at `(17, 17, 17)`. -/
public theorem innerSum_pp_3 :
    innerSum (0, 0, 0) (17, 17, 17) = 1728 * 614841408 :=
  innerSum_eq_evalOrbitFast 3 36344967696 3 36344967696 3 36344967696 614841408 rfl

/-- Exact inner contraction sum for Pure-Pure orbit `4` at `(155, 155, 155)`. -/
public theorem innerSum_pp_4 :
    innerSum (0, 0, 0) (155, 155, 155) = 1728 * 224707392 :=
  innerSum_eq_evalOrbitFast 4 36344967696 4 36344967696 4 36344967696 224707392 rfl

/-- Exact inner contraction sum for Pure-Mixed orbit `0` at `(0, 17, 64)`. -/
public theorem innerSum_pm_0 :
    innerSum (0, 0, 0) (0, 17, 64) = 1728 * 616317696 :=
  innerSum_eq_evalOrbitFast 0 36344967696 3 36344967696 3 14301954576 616317696 rfl

/-- Exact inner contraction sum for Pure-Mixed orbit `1` at `(1, 15, 65)`. -/
public theorem innerSum_pm_1 :
    innerSum (0, 0, 0) (1, 15, 65) = 1728 * 476264208 :=
  innerSum_eq_evalOrbitFast 1 36344967696 2 36092326416 2 22355018256 476264208 rfl

/-- Exact inner contraction sum for Pure-Mixed orbit `2` at `(1, 19, 34)`. -/
public theorem innerSum_pm_2 :
    innerSum (0, 0, 0) (1, 19, 34) = 1728 * 537411360 :=
  innerSum_eq_evalOrbitFast 1 36344967696 3 28040245776 2 36342878736 537411360 rfl

/-- Exact inner contraction sum for Pure-Mixed orbit `3` at `(1, 30, 49)`. -/
public theorem innerSum_pm_3 :
    innerSum (0, 0, 0) (1, 30, 49) = 1728 * 620827392 :=
  innerSum_eq_evalOrbitFast 1 36344967696 1 18071226486 1 36341613891 620827392 rfl

/-- Exact inner contraction sum for Pure-Mixed orbit `4` at `(11, 24, 31)`. -/
public theorem innerSum_pm_4 :
    innerSum (0, 0, 0) (11, 24, 31) = 1728 * 423275232 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 36342940176 2 36343861776 423275232 rfl

/-- Exact inner contraction sum for Pure-Mixed orbit `5` at `(11, 27, 52)`. -/
public theorem innerSum_pm_5 :
    innerSum (0, 0, 0) (11, 27, 52) = 1728 * 473818464 :=
  innerSum_eq_evalOrbitFast 2 36344967696 3 36344906256 2 22607720976 473818464 rfl

/-- Exact inner contraction sum for Pure-Mixed orbit `6` at `(11, 75, 175)`. -/
public theorem innerSum_pm_6 :
    innerSum (0, 0, 0) (11, 75, 175) = 1728 * 340581456 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 36092326176 4 31815119376 340581456 rfl

/-- Exact inner contraction sum for Pure-Mixed orbit `7` at `(11, 102, 244)`. -/
public theorem innerSum_pm_7 :
    innerSum (0, 0, 0) (11, 102, 244) = 1728 * 420159888 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 22607782176 2 31811704131 420159888 rfl

/-- Exact inner contraction sum for Pure-Mixed orbit `8` at `(17, 100, 246)`. -/
public theorem innerSum_pm_8 :
    innerSum (0, 0, 0) (17, 100, 246) = 1728 * 431825760 :=
  innerSum_eq_evalOrbitFast 3 36344967696 3 22607782176 4 27787481616 431825760 rfl

/-- Exact inner contraction sum for Pure-Mixed orbit `9` at `(155, 166, 175)`. -/
public theorem innerSum_pm_9 :
    innerSum (0, 0, 0) (155, 166, 175) = 1728 * 224679360 :=
  innerSum_eq_evalOrbitFast 4 36344967696 4 28040245776 4 31815119376 224679360 rfl

end Matrix
