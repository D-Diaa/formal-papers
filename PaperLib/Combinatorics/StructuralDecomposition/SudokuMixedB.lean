module

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuBandWeight

/-!
# Exact Evaluation of Mixed-Mixed Sudoku Orbits (Chunk B)

This module evaluates `Matrix.innerSum` on 31 unique Mixed-Mixed orbit
representatives (batch 31..61) via `Matrix.innerSum_eq_evalOrbitFast`.

## Main declarations

* `Matrix.innerSum_mm_31` through `Matrix.innerSum_mm_75`
  (31 unique Mixed-Mixed orbit evaluations)
-/

@[expose] public section

namespace Matrix

/-- Exact inner contraction sum for Mixed-Mixed orbit `31` at `(1, 125, 75)`. -/
theorem innerSum_mm_31 :
    innerSum s0Star (1, 125, 75) = 1728 * 312340320 :=
  innerSum_eq_evalOrbitFast 1 36344967696 4 22690538256 4 27703715856 312340320 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `33` at `(3, 27, 33)`. -/
theorem innerSum_mm_33 :
    innerSum s0Star (3, 27, 33) = 1728 * 523232640 :=
  innerSum_eq_evalOrbitFast 1 31815119376 1 35772237666 2 31730063376 523232640 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `34` at `(3, 30, 69)`. -/
theorem innerSum_mm_34 :
    innerSum s0Star (3, 30, 69) = 1728 * 532019328 :=
  innerSum_eq_evalOrbitFast 1 31815119376 2 31717610256 1 31728158736 532019328 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `35` at `(3, 33, 27)`. -/
theorem innerSum_mm_35 :
    innerSum s0Star (3, 33, 27) = 1728 * 470347968 :=
  innerSum_eq_evalOrbitFast 1 31815119376 2 31713678096 2 31728158736 470347968 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `36` at `(3, 36, 17)`. -/
theorem innerSum_mm_36 :
    innerSum s0Star (3, 36, 17) = 1728 * 588763008 :=
  innerSum_eq_evalOrbitFast 1 31815119376 3 10578318096 3 10006968336 588763008 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `39` at `(3, 67, 50)`. -/
theorem innerSum_mm_39 :
    innerSum s0Star (3, 67, 50) = 1728 * 467596800 :=
  innerSum_eq_evalOrbitFast 1 31815119376 2 26429653776 2 17804195856 467596800 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `40` at `(3, 69, 30)`. -/
theorem innerSum_mm_40 :
    innerSum s0Star (3, 69, 30) = 1728 * 586606464 :=
  innerSum_eq_evalOrbitFast 1 31815119376 1 22686009186 3 14868961296 586606464 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `43` at `(3, 87, 93)`. -/
theorem innerSum_mm_43 :
    innerSum s0Star (3, 87, 93) = 1728 * 533502816 :=
  innerSum_eq_evalOrbitFast 1 31815119376 2 35772174966 3 18563346561 533502816 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `44` at `(3, 90, 129)`. -/
theorem innerSum_mm_44 :
    innerSum s0Star (3, 90, 129) = 1728 * 533509776 :=
  innerSum_eq_evalOrbitFast 1 31815119376 2 31717670961 3 14870126976 533509776 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `45` at `(3, 93, 87)`. -/
theorem innerSum_mm_45 :
    innerSum s0Star (3, 93, 87) = 1728 * 473293440 :=
  innerSum_eq_evalOrbitFast 1 31815119376 2 31713493041 2 31727289666 473293440 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `46` at `(3, 96, 77)`. -/
theorem innerSum_mm_46 :
    innerSum s0Star (3, 96, 77) = 1728 * 470080896 :=
  innerSum_eq_evalOrbitFast 1 31815119376 2 35518427766 2 31726797396 470080896 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `47` at `(3, 100, 128)`. -/
theorem innerSum_mm_47 :
    innerSum s0Star (3, 100, 128) = 1728 * 534616416 :=
  innerSum_eq_evalOrbitFast 1 31815119376 3 31717670961 2 26697081216 534616416 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `50` at `(3, 127, 110)`. -/
theorem innerSum_mm_50 :
    innerSum s0Star (3, 127, 110) = 1728 * 311432256 :=
  innerSum_eq_evalOrbitFast 1 31815119376 4 18664006416 4 26698065936 311432256 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `51` at `(3, 129, 90)`. -/
theorem innerSum_mm_51 :
    innerSum s0Star (3, 129, 90) = 1728 * 471069312 :=
  innerSum_eq_evalOrbitFast 1 31815119376 2 22685946486 2 31734170706 471069312 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `52` at `(7, 10, 69)`. -/
theorem innerSum_mm_52 :
    innerSum s0Star (7, 10, 69) = 1728 * 618585600 :=
  innerSum_eq_evalOrbitFast 1 31813091856 1 22685377296 1 31728158736 618585600 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `55` at `(7, 69, 10)`. -/
theorem innerSum_mm_55 :
    innerSum s0Star (7, 69, 10) = 1728 * 579442176 :=
  innerSum_eq_evalOrbitFast 1 31813091856 1 22686009186 1 31734170946 579442176 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `56` at `(7, 70, 129)`. -/
theorem innerSum_mm_56 :
    innerSum s0Star (7, 70, 129) = 1728 * 605183616 :=
  innerSum_eq_evalOrbitFast 1 31813091856 3 35776766256 3 14870126976 605183616 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `61` at `(7, 129, 70)`. -/
theorem innerSum_mm_61 :
    innerSum s0Star (7, 129, 70) = 1728 * 470965248 :=
  innerSum_eq_evalOrbitFast 1 31813091856 2 22685946486 2 31734108756 470965248 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `62` at `(11, 6, 58)`. -/
theorem innerSum_mm_62 :
    innerSum s0Star (11, 6, 58) = 1728 * 531035472 :=
  innerSum_eq_evalOrbitFast 2 36344967696 3 19418981136 3 18562119696 531035472 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `63` at `(11, 9, 39)`. -/
theorem innerSum_mm_63 :
    innerSum s0Star (11, 9, 39) = 1728 * 420617808 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 22689555216 2 26696898576 420617808 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `64` at `(11, 24, 31)`. -/
theorem innerSum_mm_64 :
    innerSum s0Star (11, 24, 31) = 1728 * 419573808 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 26429899536 2 26694932496 419573808 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `65` at `(11, 31, 24)`. -/
theorem innerSum_mm_65 :
    innerSum s0Star (11, 31, 24) = 1728 * 532140936 :=
  innerSum_eq_evalOrbitFast 2 36344967696 3 31717610256 3 27704576016 532140936 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `66` at `(11, 39, 9)`. -/
theorem innerSum_mm_66 :
    innerSum s0Star (11, 39, 9) = 1728 * 472930080 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 30710977296 3 27704698896 472930080 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `67` at `(11, 44, 30)`. -/
theorem innerSum_mm_67 :
    innerSum s0Star (11, 44, 30) = 1728 * 469285416 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 22685377296 3 14868961296 469285416 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `68` at `(11, 45, 50)`. -/
theorem innerSum_mm_68 :
    innerSum s0Star (11, 45, 50) = 1728 * 470779080 :=
  innerSum_eq_evalOrbitFast 2 36344967696 3 19418735376 2 17804195856 470779080 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `69` at `(11, 50, 45)`. -/
theorem innerSum_mm_69 :
    innerSum s0Star (11, 50, 45) = 1728 * 419546184 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 35775476496 2 17808189456 419546184 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `70` at `(11, 58, 6)`. -/
theorem innerSum_mm_70 :
    innerSum s0Star (11, 58, 6) = 1728 * 418951248 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 35771544336 2 31730247696 418951248 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `72` at `(11, 62, 28)`. -/
theorem innerSum_mm_72 :
    innerSum s0Star (11, 62, 28) = 1728 * 475309656 :=
  innerSum_eq_evalOrbitFast 2 36344967696 3 31714476816 2 30976133136 475309656 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `73` at `(11, 68, 5)`. -/
theorem innerSum_mm_73 :
    innerSum s0Star (11, 68, 5) = 1728 * 422784336 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 30707843856 2 30976256016 422784336 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `74` at `(11, 75, 175)`. -/
theorem innerSum_mm_74 :
    innerSum s0Star (11, 75, 175) = 1728 * 419992032 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 35524124976 2 22086562176 419992032 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `75` at `(11, 76, 165)`. -/
theorem innerSum_mm_75 :
    innerSum s0Star (11, 76, 165) = 1728 * 469932468 :=
  innerSum_eq_evalOrbitFast 2 36344967696 3 19418980656 2 30970840146 469932468 rfl

end Matrix
