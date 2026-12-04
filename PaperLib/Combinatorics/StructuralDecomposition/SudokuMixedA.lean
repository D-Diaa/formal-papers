module

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuBandWeight

/-!
# Exact Evaluation of Mixed-Mixed Sudoku Orbits (Chunk A)

This module evaluates `Matrix.innerSum` on 31 unique Mixed-Mixed orbit
representatives (batch 0..30) via `Matrix.innerSum_eq_evalOrbitFast`.

## Main declarations

* `Matrix.innerSum_mm_0` through `Matrix.innerSum_mm_30`
  (31 unique Mixed-Mixed orbit evaluations)
-/

@[expose] public section

namespace Matrix

/-- Exact inner contraction sum for Mixed-Mixed orbit `0` at `(0, 17, 64)`. -/
theorem innerSum_mm_0 :
    innerSum s0Star (0, 17, 64) = 1728 * 654753792 :=
  innerSum_eq_evalOrbitFast 0 36344967696 0 35776766736 0 31731230736 654753792 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `1` at `(0, 18, 54)`. -/
theorem innerSum_mm_1 :
    innerSum s0Star (0, 18, 54) = 1728 * 607841280 :=
  innerSum_eq_evalOrbitFast 0 36344967696 1 22690538256 1 26701006146 607841280 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `2` at `(0, 28, 51)`. -/
theorem innerSum_mm_2 :
    innerSum s0Star (0, 28, 51) = 1728 * 471493248 :=
  innerSum_eq_evalOrbitFast 0 36344967696 2 26432848656 2 22082385936 471493248 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `3` at `(0, 40, 39)`. -/
theorem innerSum_mm_3 :
    innerSum s0Star (0, 40, 39) = 1728 * 471964416 :=
  innerSum_eq_evalOrbitFast 0 36344967696 2 35776520976 2 26696898576 471964416 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `4` at `(0, 44, 19)`. -/
theorem innerSum_mm_4 :
    innerSum s0Star (0, 44, 19) = 1728 * 467172096 :=
  innerSum_eq_evalOrbitFast 0 36344967696 2 22685377296 2 22588897296 467172096 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `5` at `(0, 64, 17)`. -/
theorem innerSum_mm_5 :
    innerSum s0Star (0, 64, 17) = 1728 * 578331648 :=
  innerSum_eq_evalOrbitFast 0 36344967696 3 10575184656 3 10006968336 578331648 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `6` at `(0, 88, 111)`. -/
theorem innerSum_mm_6 :
    innerSum s0Star (0, 88, 111) = 1728 * 312113472 :=
  innerSum_eq_evalOrbitFast 0 36344967696 4 23697171216 4 26697082896 312113472 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `7` at `(0, 100, 99)`. -/
theorem innerSum_mm_7 :
    innerSum s0Star (0, 100, 99) = 1728 * 608276352 :=
  innerSum_eq_evalOrbitFast 0 36344967696 3 31717670961 3 18562117761 608276352 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `8` at `(1, 15, 65)`. -/
theorem innerSum_mm_8 :
    innerSum s0Star (1, 15, 65) = 1728 * 611532672 :=
  innerSum_eq_evalOrbitFast 1 36344967696 1 35524125456 1 30976256016 611532672 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `9` at `(1, 16, 55)`. -/
theorem innerSum_mm_9 :
    innerSum s0Star (1, 16, 55) = 1728 * 529919232 :=
  innerSum_eq_evalOrbitFast 1 36344967696 1 35771605776 2 17807144976 529919232 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `10` at `(1, 19, 34)`. -/
theorem innerSum_mm_10 :
    innerSum s0Star (1, 19, 34) = 1728 * 595022880 :=
  innerSum_eq_evalOrbitFast 1 36344967696 1 22689555216 3 27703531536 595022880 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `11` at `(1, 26, 52)`. -/
theorem innerSum_mm_11 :
    innerSum s0Star (1, 26, 52) = 1728 * 586308480 :=
  innerSum_eq_evalOrbitFast 1 36344967696 3 10578379536 3 10005739536 586308480 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `12` at `(1, 29, 31)`. -/
theorem innerSum_mm_12 :
    innerSum s0Star (1, 29, 31) = 1728 * 468300912 :=
  innerSum_eq_evalOrbitFast 1 36344967696 2 30711038736 2 26694932496 468300912 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `13` at `(1, 30, 49)`. -/
theorem innerSum_mm_13 :
    innerSum s0Star (1, 30, 49) = 1728 * 467859168 :=
  innerSum_eq_evalOrbitFast 1 36344967696 2 31717610256 2 22585763856 467859168 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `14` at `(1, 31, 29)`. -/
theorem innerSum_mm_14 :
    innerSum s0Star (1, 31, 29) = 1728 * 528331440 :=
  innerSum_eq_evalOrbitFast 1 36344967696 3 31717610256 2 26697943056 528331440 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `15` at `(1, 34, 19)`. -/
theorem innerSum_mm_15 :
    innerSum s0Star (1, 34, 19) = 1728 * 469161504 :=
  innerSum_eq_evalOrbitFast 1 36344967696 2 26428855056 2 22588897296 469161504 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `16` at `(1, 49, 30)`. -/
theorem innerSum_mm_16 :
    innerSum s0Star (1, 49, 30) = 1728 * 590834064 :=
  innerSum_eq_evalOrbitFast 1 36344967696 3 35776520976 3 14868961296 590834064 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `17` at `(1, 52, 26)`. -/
theorem innerSum_mm_17 :
    innerSum s0Star (1, 52, 26) = 1728 * 619340928 :=
  innerSum_eq_evalOrbitFast 1 36344967696 1 26427328596 1 22087272291 619340928 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `18` at `(1, 55, 16)`. -/
theorem innerSum_mm_18 :
    innerSum s0Star (1, 55, 16) = 1728 * 596233824 :=
  innerSum_eq_evalOrbitFast 1 36344967696 3 19417690896 3 18563348496 596233824 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `19` at `(1, 65, 15)`. -/
theorem innerSum_mm_19 :
    innerSum s0Star (1, 65, 15) = 1728 * 471048288 :=
  innerSum_eq_evalOrbitFast 1 36344967696 2 26428670736 2 22086563856 471048288 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `20` at `(1, 75, 125)`. -/
theorem innerSum_mm_20 :
    innerSum s0Star (1, 75, 125) = 1728 * 478288224 :=
  innerSum_eq_evalOrbitFast 1 36344967696 2 35524124976 2 30976254336 478288224 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `21` at `(1, 76, 115)`. -/
theorem innerSum_mm_21 :
    innerSum s0Star (1, 76, 115) = 1728 * 434260512 :=
  innerSum_eq_evalOrbitFast 1 36344967696 3 19418980656 4 14618470416 434260512 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `22` at `(1, 79, 94)`. -/
theorem innerSum_mm_22 :
    innerSum s0Star (1, 79, 94) = 1728 * 474752160 :=
  innerSum_eq_evalOrbitFast 1 36344967696 2 22689554736 2 30979195986 474752160 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `23` at `(1, 86, 112)`. -/
theorem innerSum_mm_23 :
    innerSum s0Star (1, 86, 112) = 1728 * 470924640 :=
  innerSum_eq_evalOrbitFast 1 36344967696 2 35770086006 2 26693632596 470924640 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `24` at `(1, 89, 91)`. -/
theorem innerSum_mm_24 :
    innerSum s0Star (1, 89, 91) = 1728 * 384508344 :=
  innerSum_eq_evalOrbitFast 1 36344967696 4 23696188176 2 26694124626 384508344 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `25` at `(1, 90, 109)`. -/
theorem innerSum_mm_25 :
    innerSum s0Star (1, 90, 109) = 1728 * 473169888 :=
  innerSum_eq_evalOrbitFast 1 36344967696 2 31717670961 2 22585700481 473169888 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `26` at `(1, 91, 89)`. -/
theorem innerSum_mm_26 :
    innerSum s0Star (1, 91, 89) = 1728 * 533465376 :=
  innerSum_eq_evalOrbitFast 1 36344967696 2 35524862001 3 22588649601 533465376 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `27` at `(1, 94, 79)`. -/
theorem innerSum_mm_27 :
    innerSum s0Star (1, 94, 79) = 1728 * 383929128 :=
  innerSum_eq_evalOrbitFast 1 36344967696 4 35525108496 2 22588649601 383929128 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `28` at `(1, 109, 90)`. -/
theorem innerSum_mm_28 :
    innerSum s0Star (1, 109, 90) = 1728 * 473453520 :=
  innerSum_eq_evalOrbitFast 1 36344967696 2 22686009186 2 31734170706 473453520 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `29` at `(1, 112, 86)`. -/
theorem innerSum_mm_29 :
    innerSum s0Star (1, 112, 86) = 1728 * 625987584 :=
  innerSum_eq_evalOrbitFast 1 36344967696 1 30702508116 1 17801156451 625987584 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `30` at `(1, 115, 76)`. -/
theorem innerSum_mm_30 :
    innerSum s0Star (1, 115, 76) = 1728 * 474237408 :=
  innerSum_eq_evalOrbitFast 1 36344967696 2 35772237426 2 31730061441 474237408 rfl

end Matrix
