module

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuBandWeight

/-!
# Exact Evaluation of Mixed-Mixed Sudoku Orbits (Chunk C)

This module evaluates `Matrix.innerSum` on 31 unique Mixed-Mixed orbit
representatives (batch 62..92) via `Matrix.innerSum_eq_evalOrbitFast`.

## Main declarations

* `Matrix.innerSum_mm_76` through `Matrix.innerSum_mm_121`
  (31 unique Mixed-Mixed orbit evaluations)
-/

@[expose] public section

namespace Matrix

/-- Exact inner contraction sum for Mixed-Mixed orbit `76` at `(11, 79, 144)`. -/
theorem innerSum_mm_76 :
    innerSum s0Star (11, 79, 144) = 1728 * 340345080 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 22689554736 4 31728097296 340345080 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `77` at `(11, 82, 245)`. -/
theorem innerSum_mm_77 :
    innerSum s0Star (11, 82, 245) = 1728 * 472511172 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 35775475761 3 31730061696 472511172 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `78` at `(11, 83, 235)`. -/
theorem innerSum_mm_78 :
    innerSum s0Star (11, 83, 235) = 1728 * 418980876 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 31714476081 2 26693633346 418980876 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `79` at `(11, 101, 274)`. -/
theorem innerSum_mm_79 :
    innerSum s0Star (11, 101, 274) = 1728 * 471771672 :=
  innerSum_eq_evalOrbitFast 2 36344967696 3 31717609521 2 22085333376 471771672 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `80` at `(11, 103, 234)`. -/
theorem innerSum_mm_80 :
    innerSum s0Star (11, 103, 234) = 1728 * 383966484 :=
  innerSum_eq_evalOrbitFast 2 36344967696 3 31714476081 4 26694932496 383966484 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `81` at `(11, 135, 172)`. -/
theorem innerSum_mm_81 :
    innerSum s0Star (11, 135, 172) = 1728 * 419282232 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 26432848176 2 22589878656 419282232 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `82` at `(11, 139, 141)`. -/
theorem innerSum_mm_82 :
    innerSum s0Star (11, 139, 141) = 1728 * 340629780 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 26429899056 4 31730063376 340629780 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `84` at `(11, 157, 170)`. -/
theorem innerSum_mm_84 :
    innerSum s0Star (11, 157, 170) = 1728 * 470292072 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 35519947056 3 22589878656 470292072 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `85` at `(11, 158, 160)`. -/
theorem innerSum_mm_85 :
    innerSum s0Star (11, 158, 160) = 1728 * 471359928 :=
  innerSum_eq_evalOrbitFast 2 36344967696 3 19418734896 2 30971270466 471359928 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `86` at `(11, 159, 140)`. -/
theorem innerSum_mm_86 :
    innerSum s0Star (11, 159, 140) = 1728 * 418021404 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 22685376816 2 31734109506 418021404 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `87` at `(11, 165, 76)`. -/
theorem innerSum_mm_87 :
    innerSum s0Star (11, 165, 76) = 1728 * 418519932 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 35771543856 2 31730061441 418519932 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `88` at `(11, 175, 75)`. -/
theorem innerSum_mm_88 :
    innerSum s0Star (11, 175, 75) = 1728 * 341255088 :=
  innerSum_eq_evalOrbitFast 2 36344967696 2 30707843376 4 27703715856 341255088 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `89` at `(13, 26, 33)`. -/
theorem innerSum_mm_89 :
    innerSum s0Star (13, 26, 33) = 1728 * 471802032 :=
  innerSum_eq_evalOrbitFast 2 31815119376 3 10578379536 2 31730063376 471802032 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `92` at `(13, 64, 30)`. -/
theorem innerSum_mm_92 :
    innerSum s0Star (13, 64, 30) = 1728 * 530459088 :=
  innerSum_eq_evalOrbitFast 2 31815119376 3 10575184656 3 14868961296 530459088 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `93` at `(13, 74, 166)`. -/
theorem innerSum_mm_93 :
    innerSum s0Star (13, 74, 166) = 1728 * 471527136 :=
  innerSum_eq_evalOrbitFast 2 31815119376 2 35525108016 3 27704574081 471527136 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `95` at `(13, 121, 254)`. -/
theorem innerSum_mm_95 :
    innerSum s0Star (13, 121, 254) = 1728 * 418021536 :=
  innerSum_eq_evalOrbitFast 2 31815119376 2 31713677361 2 31725814866 418021536 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `98` at `(13, 137, 143)`. -/
theorem innerSum_mm_98 :
    innerSum s0Star (13, 137, 143) = 1728 * 470504040 :=
  innerSum_eq_evalOrbitFast 2 31815119376 3 10578379056 2 31730245761 470504040 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `99` at `(13, 156, 75)`. -/
theorem innerSum_mm_99 :
    innerSum s0Star (13, 156, 75) = 1728 * 382766028 :=
  innerSum_eq_evalOrbitFast 2 31815119376 3 23696924976 4 27703715856 382766028 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `101` at `(17, 21, 55)`. -/
theorem innerSum_mm_101 :
    innerSum s0Star (17, 21, 55) = 1728 * 529489392 :=
  innerSum_eq_evalOrbitFast 3 36344967696 3 31717671696 2 17807144976 529489392 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `102` at `(17, 45, 22)`. -/
theorem innerSum_mm_102 :
    innerSum s0Star (17, 45, 22) = 1728 * 527297376 :=
  innerSum_eq_evalOrbitFast 3 36344967696 3 19418735376 2 30973184016 527297376 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `103` at `(17, 64, 0)`. -/
theorem innerSum_mm_103 :
    innerSum s0Star (17, 64, 0) = 1728 * 598358496 :=
  innerSum_eq_evalOrbitFast 3 36344967696 3 10575184656 3 14870128656 598358496 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `104` at `(17, 100, 246)`. -/
theorem innerSum_mm_104 :
    innerSum s0Star (17, 100, 246) = 1728 * 596089092 :=
  innerSum_eq_evalOrbitFast 3 36344967696 3 31717670961 3 27703529856 596089092 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `105` at `(17, 156, 142)`. -/
theorem innerSum_mm_105 :
    innerSum s0Star (17, 156, 142) = 1728 * 429168648 :=
  innerSum_eq_evalOrbitFast 3 36344967696 3 23696924976 4 27703531536 429168648 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `108` at `(18, 49, 53)`. -/
theorem innerSum_mm_108 :
    innerSum s0Star (18, 49, 53) = 1728 * 531285888 :=
  innerSum_eq_evalOrbitFast 3 32318435856 3 35776520976 2 22588651536 531285888 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `110` at `(18, 100, 236)`. -/
theorem innerSum_mm_110 :
    innerSum s0Star (18, 100, 236) = 1728 * 529558584 :=
  innerSum_eq_evalOrbitFast 3 32318435856 3 31717670961 2 17807388801 529558584 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `114` at `(18, 154, 163)`. -/
theorem innerSum_mm_114 :
    innerSum s0Star (18, 154, 163) = 1728 * 598556184 :=
  innerSum_eq_evalOrbitFast 3 32318435856 3 35776520496 3 27704696961 598556184 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `117` at `(21, 72, 247)`. -/
theorem innerSum_mm_117 :
    innerSum s0Star (21, 72, 247) = 1728 * 419349480 :=
  innerSum_eq_evalOrbitFast 2 36344906256 2 35775783216 2 30973120896 419349480 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `118` at `(21, 73, 237)`. -/
theorem innerSum_mm_118 :
    innerSum s0Star (21, 73, 237) = 1728 * 384131052 :=
  innerSum_eq_evalOrbitFast 2 36344906256 3 23697170736 4 14615336976 384131052 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `119` at `(21, 85, 215)`. -/
theorem innerSum_mm_119 :
    innerSum s0Star (21, 85, 215) = 1728 * 384858552 :=
  innerSum_eq_evalOrbitFast 2 36344906256 4 35775783696 3 31731106176 384858552 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `120` at `(21, 89, 184)`. -/
theorem innerSum_mm_120 :
    innerSum s0Star (21, 89, 184) = 1728 * 340682760 :=
  innerSum_eq_evalOrbitFast 2 36344906256 4 23696188176 2 26694124116 340682760 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `121` at `(21, 104, 274)`. -/
theorem innerSum_mm_121 :
    innerSum s0Star (21, 104, 274) = 1728 * 419023896 :=
  innerSum_eq_evalOrbitFast 2 36344906256 2 22684043106 2 22085333376 419023896 rfl

end Matrix
