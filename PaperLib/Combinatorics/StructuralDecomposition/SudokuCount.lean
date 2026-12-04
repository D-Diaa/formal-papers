module

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuPartitions

import PaperLib.Combinatorics.StructuralDecomposition.SudokuMixedA
import PaperLib.Combinatorics.StructuralDecomposition.SudokuMixedB
import PaperLib.Combinatorics.StructuralDecomposition.SudokuMixedC
import PaperLib.Combinatorics.StructuralDecomposition.SudokuMixedD
import PaperLib.Combinatorics.StructuralDecomposition.SudokuOrbitCover
import PaperLib.Combinatorics.StructuralDecomposition.SudokuPureEval

/-!
# Exact Count of Valid $9 \times 9$ Sudoku Block-Pairs

This module combines the master orbit decomposition
`PaperLib.Combinatorics.StructuralDecomposition.Sudoku.sudokuTensorSum_eq_orbits` with the 139
exact kernel-verified orbit evaluations (`innerSum_pp_0..4`, `innerSum_pm_0..9`, and the 124
unique Mixed-Mixed orbit theorems in `SudokuMixedA`–`SudokuMixedD`) to prove
`Matrix.card_sudokuBlockPair_eq`.

## Main declarations

* `Matrix.sudokuTensorSum_eq`
* `Matrix.card_sudokuBlockPair_eq`
-/

public section

namespace Matrix

/-- Exact value of the $9 \times 9$ Sudoku tensor contraction sum:
`Matrix.sudokuTensorSum = 6670903752021072936960`. -/
theorem sudokuTensorSum_eq : sudokuTensorSum = 6670903752021072936960 := by
  rw [PaperLib.Combinatorics.StructuralDecomposition.Sudoku.sudokuTensorSum_eq_orbits]
  rw [innerSum_pp_0, innerSum_pp_1, innerSum_pp_2, innerSum_pp_3, innerSum_pp_4, innerSum_pm_0,
    innerSum_pm_1, innerSum_pm_2, innerSum_pm_3, innerSum_pm_4, innerSum_pm_5, innerSum_pm_6,
    innerSum_pm_7, innerSum_pm_8, innerSum_pm_9]
  rw [innerSum_mm_0, innerSum_mm_1, innerSum_mm_2, innerSum_mm_3, innerSum_mm_4, innerSum_mm_5,
    innerSum_mm_6, innerSum_mm_7, innerSum_mm_8, innerSum_mm_9, innerSum_mm_10, innerSum_mm_11,
    innerSum_mm_12, innerSum_mm_13, innerSum_mm_14, innerSum_mm_15, innerSum_mm_16, innerSum_mm_17,
    innerSum_mm_18, innerSum_mm_19, innerSum_mm_20, innerSum_mm_21, innerSum_mm_22, innerSum_mm_23,
    innerSum_mm_24, innerSum_mm_25, innerSum_mm_26, innerSum_mm_27, innerSum_mm_28, innerSum_mm_29,
    innerSum_mm_30]
  rw [innerSum_mm_31, innerSum_mm_33, innerSum_mm_34, innerSum_mm_35, innerSum_mm_36,
    innerSum_mm_39, innerSum_mm_40, innerSum_mm_43, innerSum_mm_44, innerSum_mm_45, innerSum_mm_46,
    innerSum_mm_47, innerSum_mm_50, innerSum_mm_51, innerSum_mm_52, innerSum_mm_55, innerSum_mm_56,
    innerSum_mm_61, innerSum_mm_62, innerSum_mm_63, innerSum_mm_64, innerSum_mm_65, innerSum_mm_66,
    innerSum_mm_67, innerSum_mm_68, innerSum_mm_69, innerSum_mm_70, innerSum_mm_72, innerSum_mm_73,
    innerSum_mm_74, innerSum_mm_75]
  rw [innerSum_mm_76, innerSum_mm_77, innerSum_mm_78, innerSum_mm_79, innerSum_mm_80,
    innerSum_mm_81, innerSum_mm_82, innerSum_mm_84, innerSum_mm_85, innerSum_mm_86, innerSum_mm_87,
    innerSum_mm_88, innerSum_mm_89, innerSum_mm_92, innerSum_mm_93, innerSum_mm_95, innerSum_mm_98,
    innerSum_mm_99, innerSum_mm_101, innerSum_mm_102, innerSum_mm_103, innerSum_mm_104,
    innerSum_mm_105, innerSum_mm_108, innerSum_mm_110, innerSum_mm_114, innerSum_mm_117,
    innerSum_mm_118, innerSum_mm_119, innerSum_mm_120, innerSum_mm_121]
  rw [innerSum_mm_122, innerSum_mm_123, innerSum_mm_124, innerSum_mm_125, innerSum_mm_126,
    innerSum_mm_127, innerSum_mm_128, innerSum_mm_129, innerSum_mm_130, innerSum_mm_131,
    innerSum_mm_132, innerSum_mm_133, innerSum_mm_134, innerSum_mm_135, innerSum_mm_138,
    innerSum_mm_139, innerSum_mm_140, innerSum_mm_142, innerSum_mm_144, innerSum_mm_145,
    innerSum_mm_146, innerSum_mm_147, innerSum_mm_148, innerSum_mm_149, innerSum_mm_158,
    innerSum_mm_159, innerSum_mm_161, innerSum_mm_162, innerSum_mm_163, innerSum_mm_164,
    innerSum_mm_165]

/-- Exact cardinality of valid $9 \times 9$ Sudoku block-pairs:
$|\{(R, C) \mid \mathrm{IsSudokuBlockPair}\,R\,C\}| = 6\,670\,903\,752\,021\,072\,936\,960$. -/
theorem card_sudokuBlockPair_eq :
    Fintype.card
      {p : (Fin 3 → Fin 3 → Fin 9 → Fin 3) × (Fin 3 → Fin 3 → Fin 9 → Fin 3) //
        IsSudokuBlockPair p.1 p.2} = 6670903752021072936960 := by
  rw [card_validBlockPair_eq_sudokuTensorSum, sudokuTensorSum_eq]

end Matrix
