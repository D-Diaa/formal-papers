module

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuBandWeight

/-!
# Exact Evaluation of Mixed-Mixed Sudoku Orbits (Chunk D)

This module evaluates `Matrix.innerSum` on 31 unique Mixed-Mixed orbit
representatives (batch 93..123) via `Matrix.innerSum_eq_evalOrbitFast`.

## Main declarations

* `Matrix.innerSum_mm_122` through `Matrix.innerSum_mm_165`
  (31 unique Mixed-Mixed orbit evaluations)
-/

@[expose] public section

namespace Matrix

/-- Exact inner contraction sum for Mixed-Mixed orbit `122` at `(21, 106, 234)`. -/
theorem innerSum_mm_122 :
    innerSum s0Star (21, 106, 234) = 1728 * 342173568 :=
  innerSum_eq_evalOrbitFast 2 36344906256 2 35518613346 4 26694932496 342173568 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `123` at `(21, 135, 212)`. -/
theorem innerSum_mm_123 :
    innerSum s0Star (21, 135, 212) = 1728 * 421636164 :=
  innerSum_eq_evalOrbitFast 2 36344906256 2 26432848176 2 30976131456 421636164 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `124` at `(21, 139, 181)`. -/
theorem innerSum_mm_124 :
    innerSum s0Star (21, 139, 181) = 1728 * 420125580 :=
  innerSum_eq_evalOrbitFast 2 36344906256 2 26429899056 2 30979195476 420125580 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `125` at `(21, 154, 271)`. -/
theorem innerSum_mm_125 :
    innerSum s0Star (21, 154, 271) = 1728 * 530968752 :=
  innerSum_eq_evalOrbitFast 2 36344906256 3 35776520496 3 22588649856 530968752 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `126` at `(21, 156, 231)`. -/
theorem innerSum_mm_126 :
    innerSum s0Star (21, 156, 231) = 1728 * 475007316 :=
  innerSum_eq_evalOrbitFast 2 36344906256 3 23696924976 2 26700944706 475007316 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `127` at `(21, 197, 210)`. -/
theorem innerSum_mm_127 :
    innerSum s0Star (21, 197, 210) = 1728 * 340968888 :=
  innerSum_eq_evalOrbitFast 2 36344906256 4 35771605776 2 31731106176 340968888 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `128` at `(21, 198, 200)`. -/
theorem innerSum_mm_128 :
    innerSum s0Star (21, 198, 200) = 1728 * 340933104 :=
  innerSum_eq_evalOrbitFast 2 36344906256 2 35770087026 4 26697943056 340933104 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `129` at `(23, 71, 238)`. -/
theorem innerSum_mm_129 :
    innerSum s0Star (23, 71, 238) = 1728 * 419704104 :=
  innerSum_eq_evalOrbitFast 2 31815057936 2 35776766256 2 26694992001 419704104 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `130` at `(23, 84, 206)`. -/
theorem innerSum_mm_130 :
    innerSum s0Star (23, 84, 206) = 1728 * 341192472 :=
  innerSum_eq_evalOrbitFast 2 31815057936 4 35776766736 2 22085578881 341192472 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `131` at `(23, 125, 234)`. -/
theorem innerSum_mm_131 :
    innerSum s0Star (23, 125, 234) = 1728 * 276917472 :=
  innerSum_eq_evalOrbitFast 2 31815057936 4 22690538256 4 26694932496 276917472 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `132` at `(23, 134, 203)`. -/
theorem innerSum_mm_132 :
    innerSum s0Star (23, 134, 203) = 1728 * 420031224 :=
  innerSum_eq_evalOrbitFast 2 31815057936 2 30711038256 2 26698064001 420031224 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `133` at `(24, 82, 217)`. -/
theorem innerSum_mm_133 :
    innerSum s0Star (24, 82, 217) = 1728 * 419407440 :=
  innerSum_eq_evalOrbitFast 2 36342940176 2 35775475761 2 30973182336 419407440 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `134` at `(24, 83, 207)`. -/
theorem innerSum_mm_134 :
    innerSum s0Star (24, 83, 207) = 1728 * 340355232 :=
  innerSum_eq_evalOrbitFast 2 36342940176 2 31714476081 4 14615398416 340355232 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `135` at `(24, 89, 134)`. -/
theorem innerSum_mm_135 :
    innerSum s0Star (24, 89, 134) = 1728 * 276734052 :=
  innerSum_eq_evalOrbitFast 2 36342940176 4 23696188176 4 31728158736 276734052 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `138` at `(24, 134, 89)`. -/
theorem innerSum_mm_138 :
    innerSum s0Star (24, 134, 89) = 1728 * 474290808 :=
  innerSum_eq_evalOrbitFast 2 36342940176 2 30711038256 3 22588649601 474290808 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `139` at `(24, 164, 106)`. -/
theorem innerSum_mm_139 :
    innerSum s0Star (24, 164, 106) = 1728 * 472948392 :=
  innerSum_eq_evalOrbitFast 2 36342940176 3 35775476016 2 30976131201 472948392 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `140` at `(24, 175, 95)`. -/
theorem innerSum_mm_140 :
    innerSum s0Star (24, 175, 95) = 1728 * 420895728 :=
  innerSum_eq_evalOrbitFast 2 36342940176 2 30707843376 2 26701005906 420895728 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `142` at `(24, 207, 83)`. -/
theorem innerSum_mm_142 :
    innerSum s0Star (24, 207, 83) = 1728 * 384166356 :=
  innerSum_eq_evalOrbitFast 2 36342940176 4 35771544336 3 22589878401 384166356 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `144` at `(28, 82, 188)`. -/
theorem innerSum_mm_144 :
    innerSum s0Star (28, 82, 188) = 1728 * 527232192 :=
  innerSum_eq_evalOrbitFast 3 32318374416 2 35775475761 3 10006782081 527232192 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `145` at `(28, 85, 138)`. -/
theorem innerSum_mm_145 :
    innerSum s0Star (28, 85, 138) = 1728 * 383733960 :=
  innerSum_eq_evalOrbitFast 3 32318374416 4 35775783696 2 22086377601 383733960 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `146` at `(28, 100, 238)`. -/
theorem innerSum_mm_146 :
    innerSum s0Star (28, 100, 238) = 1728 * 531961272 :=
  innerSum_eq_evalOrbitFast 3 32318374416 3 31717670961 2 26694992001 531961272 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `147` at `(28, 126, 144)`. -/
theorem innerSum_mm_147 :
    innerSum s0Star (28, 126, 144) = 1728 * 311590932 :=
  innerSum_eq_evalOrbitFast 3 32318374416 4 22689555216 4 31728097296 311590932 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `148` at `(28, 138, 85)`. -/
theorem innerSum_mm_148 :
    innerSum s0Star (28, 138, 85) = 1728 * 475026360 :=
  innerSum_eq_evalOrbitFast 3 32318374416 2 30708089136 2 26701006146 475026360 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `149` at `(28, 144, 126)`. -/
theorem innerSum_mm_149 :
    innerSum s0Star (28, 144, 126) = 1728 * 473458320 :=
  innerSum_eq_evalOrbitFast 3 32318374416 2 30710976816 2 26698064256 473458320 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `158` at `(71, 197, 230)`. -/
theorem innerSum_mm_158 :
    innerSum s0Star (71, 197, 230) = 1728 * 277158072 :=
  innerSum_eq_evalOrbitFast 2 36344967456 4 35771605776 4 26696898576 277158072 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `159` at `(71, 230, 197)`. -/
theorem innerSum_mm_159 :
    innerSum s0Star (71, 230, 197) = 1728 * 342297216 :=
  innerSum_eq_evalOrbitFast 2 36344967456 2 35524124721 4 14867056656 342297216 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `161` at `(81, 138, 212)`. -/
theorem innerSum_mm_161 :
    innerSum s0Star (81, 138, 212) = 1728 * 423879048 :=
  innerSum_eq_evalOrbitFast 2 36344906016 2 30708089136 2 30976131456 423879048 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `162` at `(81, 212, 138)`. -/
theorem innerSum_mm_162 :
    innerSum s0Star (81, 212, 138) = 1728 * 424032144 :=
  innerSum_eq_evalOrbitFast 2 36344906016 2 35517568866 2 22086377601 424032144 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `163` at `(88, 131, 215)`. -/
theorem innerSum_mm_163 :
    innerSum s0Star (88, 131, 215) = 1728 * 603566760 :=
  innerSum_eq_evalOrbitFast 3 32318374176 3 31717671216 3 31731106176 603566760 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `164` at `(88, 215, 131)`. -/
theorem innerSum_mm_164 :
    innerSum s0Star (88, 215, 131) = 1728 * 436695552 :=
  innerSum_eq_evalOrbitFast 3 32318374176 3 23696924721 4 31731107856 436695552 rfl

/-- Exact inner contraction sum for Mixed-Mixed orbit `165` at `(156, 261, 100)`. -/
theorem innerSum_mm_165 :
    innerSum s0Star (156, 261, 100) = 1728 * 225266784 :=
  innerSum_eq_evalOrbitFast 4 32318435856 4 22690292496 4 30976256016 225266784 rfl

end Matrix
