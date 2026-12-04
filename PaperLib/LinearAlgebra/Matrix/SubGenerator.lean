/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.HMatrixSplitting
public import PaperLib.LinearAlgebra.Matrix.NextGeneration
public import PaperLib.Probability.MarkovProcess.MatrixUniformization

import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Markov Sub-Generators, Next-Generation Pairs, and Explicit Perron-Root Formulas

Complements `PaperLib.LinearAlgebra.Matrix.NextGeneration` with:

1. **Markov sub-generators and M-matrices**: `Matrix.IsSubGenerator`, embedding of conservative
   Markov generators (`Matrix.IsMarkovGenerator.isSubGenerator`), negation into Z-matrices and
   M-matrices (`Matrix.IsSubGenerator.neg_isZMatrix`, `Matrix.IsSubGenerator.neg_isMMatrix`),
   nonsingular M-matrix criteria (`Matrix.IsSubGenerator.neg_isNonsingularMMatrix_iff_det_ne_zero`,
   `Matrix.IsSubGenerator.neg_isNonsingularMMatrix_of_row_sum_neg`), and `Fin 2` sharpness
   witnesses.
2. **Next-generation pairs**: `Matrix.IsNextGenPair` bundling `F.IsEntrywiseNonneg` and
   `V.IsNonsingularMMatrix`, with dot-notation bridges to `Matrix.nextGenerationMatrix`,
   `Matrix.nextGenerationNumber`, M-splittings, and the van den Driessche–Watmough thresholds.
3. **Block-triangular and `2 × 2` Perron-root formulas**: `Matrix.perronRoot_fromBlocks_zero₁₂`,
   `Matrix.perronRoot_fromBlocks_zero₂₁`, `Matrix.perronRoot_fin_two_of_nonneg`, and
   `Matrix.perronRoot_fin_two_antidiag`.

## Main declarations

* `Matrix.IsSubGenerator`, `Matrix.isSubGenerator_def`, `Matrix.isSubGenerator_iff`,
  `Matrix.IsMarkovGenerator.isSubGenerator`, `Matrix.IsSubGenerator.isMetzler`,
  `Matrix.IsSubGenerator.row_sum_nonpos`, `Matrix.IsSubGenerator.neg_isZMatrix`,
  `Matrix.IsSubGenerator.neg_isNonsingularMMatrix_of_row_sum_neg`,
  `Matrix.IsSubGenerator.neg_isMMatrix`,
  `Matrix.IsSubGenerator.neg_isNonsingularMMatrix_iff_det_ne_zero`,
  `Matrix.exists_isSubGenerator_det_eq_zero`,
  `Matrix.exists_isNonsingularMMatrix_not_neg_isSubGenerator`.
* `Matrix.IsNextGenPair`, `Matrix.isNextGenPair_def`, `Matrix.isNextGenPair_iff`,
  `Matrix.IsNextGenPair.nonneg`, `Matrix.IsNextGenPair.isNonsingularMMatrix`,
  `Matrix.IsNextGenPair.sub_isMetzler`, `Matrix.IsNextGenPair.sub_rev_isZMatrix`,
  `Matrix.IsNextGenPair.sub_rev_isMSplitting`,
  `Matrix.IsNextGenPair.nextGenerationMatrix_isEntrywiseNonneg`,
  `Matrix.nextGenerationNumber_eq_perronRoot_inv_mul`,
  `Matrix.IsNextGenPair.isHurwitzStable_sub_iff_isNonsingularMMatrix`,
  `Matrix.IsNextGenPair.isHurwitzStable_sub_iff_lt_one`,
  `Matrix.IsNextGenPair.isMMatrix_sub_iff_le_one`,
  `Matrix.IsNextGenPair.one_lt_iff_exists_pos_isRoot_charpoly`,
  `Matrix.IsNextGenPair.not_isHurwitzStable_of_one_lt`.
* `Matrix.perronRoot_fromBlocks_zero₁₂`, `Matrix.perronRoot_fromBlocks_zero₂₁`,
  `Matrix.perronRoot_fin_two_of_nonneg`, `Matrix.perronRoot_fin_two_antidiag`.
-/

public section

open Filter Polynomial
open scoped Matrix NNReal ENNReal Topology

namespace Matrix

/-! ### 1. Markov sub-generators and M-matrices -/

section SubGeneratorBasic

variable {ι : Type*} [Fintype ι]

/-- A real square matrix `Q : Matrix ι ι ℝ` is a **Markov sub-generator** (sub-Markov rate matrix)
if it is Metzler (nonnegative off-diagonal entries) and every row sum is nonpositive. -/
def IsSubGenerator (Q : Matrix ι ι ℝ) : Prop :=
  Q.IsMetzler ∧ ∀ i, ∑ j, Q i j ≤ 0

/-- Definitional expansion of `Matrix.IsSubGenerator`. -/
theorem isSubGenerator_def (Q : Matrix ι ι ℝ) :
    Q.IsSubGenerator ↔ Q.IsMetzler ∧ ∀ i, ∑ j, Q i j ≤ 0 :=
  Iff.rfl

/-- `Q.IsSubGenerator` holds iff `Q` is Metzler and every row sum is nonpositive. -/
@[simp, grind =]
theorem isSubGenerator_iff {Q : Matrix ι ι ℝ} :
    Q.IsSubGenerator ↔ Q.IsMetzler ∧ ∀ i, ∑ j, Q i j ≤ 0 :=
  Iff.rfl

/-- Every conservative Markov generator (`∑ j, Q i j = 0`) is a Markov sub-generator. -/
theorem IsMarkovGenerator.isSubGenerator {Q : Matrix ι ι ℝ} (hQ : Q.IsMarkovGenerator) :
    Q.IsSubGenerator :=
  ⟨hQ.isMetzler, fun i ↦ (hQ.row_sum i).le⟩

/-- A Markov sub-generator is a Metzler matrix. -/
theorem IsSubGenerator.isMetzler {Q : Matrix ι ι ℝ} (hQ : Q.IsSubGenerator) :
    Q.IsMetzler :=
  hQ.1

/-- Every row of a Markov sub-generator has nonpositive sum. -/
theorem IsSubGenerator.row_sum_nonpos {Q : Matrix ι ι ℝ} (hQ : Q.IsSubGenerator) (i : ι) :
    ∑ j, Q i j ≤ 0 :=
  hQ.2 i

/-- The negation `-Q` of any Markov sub-generator `Q` is a Z-matrix. -/
theorem IsSubGenerator.neg_isZMatrix {Q : Matrix ι ι ℝ} (hQ : Q.IsSubGenerator) :
    (-Q).IsZMatrix :=
  isZMatrix_iff.mpr fun _ _ hij ↦ neg_nonpos.mpr (hQ.isMetzler.offDiag hij)

end SubGeneratorBasic

section SubGeneratorMMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `Q` is Metzler and every row sum is strictly negative, then `-Q` is a nonsingular M-matrix
by strict row diagonal dominance. -/
theorem IsSubGenerator.neg_isNonsingularMMatrix_of_row_sum_neg {Q : Matrix ι ι ℝ}
    (hQ : Q.IsMetzler) (hrow : ∀ i, ∑ j, Q i j < 0) : (-Q).IsNonsingularMMatrix := by
  have hZ : (-Q).IsZMatrix :=
    isZMatrix_iff.mpr fun _ _ hij ↦ neg_nonpos.mpr (hQ.offDiag hij)
  have hoff_sum : ∀ i, ∑ j ∈ Finset.univ.erase i, Q i j < -Q i i := fun i ↦ by
    have hsplit : Q i i + ∑ j ∈ Finset.univ.erase i, Q i j = ∑ j, Q i j :=
      Finset.add_sum_erase Finset.univ (fun j ↦ Q i j) (Finset.mem_univ i)
    linarith [hrow i]
  have hoff_nn : ∀ i, 0 ≤ ∑ j ∈ Finset.univ.erase i, Q i j := fun i ↦
    Finset.sum_nonneg fun j hj ↦ hQ.offDiag (Finset.ne_of_mem_erase hj).symm
  have hdiag : ∀ i, 0 < (-Q) i i := fun i ↦ by
    change 0 < -Q i i
    exact (hoff_nn i).trans_lt (hoff_sum i)
  have hdom : (-Q).IsStrictlyRowDiagDominant := fun i ↦ by
    rw [offDiagRowSum_def]
    have hsum_eq : ∑ j ∈ Finset.univ.erase i, ‖(-Q) i j‖ =
        ∑ j ∈ Finset.univ.erase i, Q i j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        rw [Matrix.neg_apply, norm_neg, Real.norm_of_nonneg (hQ.offDiag hij)]
    rw [hsum_eq, Matrix.neg_apply, norm_neg, Real.norm_eq_abs, abs_of_neg (neg_pos.mp (hdiag i))]
    exact hoff_sum i
  exact isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hZ, isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hdom hdiag⟩

/-- The negation `-Q` of any Markov sub-generator `Q` is an M-matrix. -/
theorem IsSubGenerator.neg_isMMatrix {Q : Matrix ι ι ℝ} (hQ : Q.IsSubGenerator) :
    (-Q).IsMMatrix := by
  rw [isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
  refine ⟨hQ.neg_isZMatrix, fun ε hε ↦ ?_⟩
  let Q' : Matrix ι ι ℝ := Q - ε • (1 : Matrix ι ι ℝ)
  have hQ'_metz : Q'.IsMetzler := by
    rw [isMetzler_iff]
    intro i j hij
    simpa [Q', hij] using hQ.isMetzler.offDiag hij
  have hQ'_row : ∀ i, ∑ j, Q' i j < 0 := fun i ↦ by
    have hsum : ∑ j, Q' i j = (∑ j, Q i j) - ε := by
      simp [Q', Finset.sum_sub_distrib, Matrix.one_apply]
    linarith [hQ.row_sum_nonpos i]
  have hneg_eq : -Q' = -Q + ε • (1 : Matrix ι ι ℝ) := by
    ext i j; simp [Q']; ring
  exact hneg_eq ▸ IsSubGenerator.neg_isNonsingularMMatrix_of_row_sum_neg hQ'_metz hQ'_row

private lemma isNonsingularMMatrix_of_isMMatrix_of_det_ne_zero {A : Matrix ι ι ℝ}
    (hA : A.IsMMatrix) (hdet : A.det ≠ 0) : A.IsNonsingularMMatrix := by
  rcases isEmpty_or_nonempty ι with _ | _
  · refine ⟨1, 0, zero_le_one, isEntrywiseNonneg_zero, ?_, Subsingleton.elim _ _⟩
    rw [perronRoot_eq_zero_of_isEmpty]
    exact zero_lt_one
  · obtain ⟨α, N, hα, hN, hle, hAeq⟩ := isMMatrix_iff.mp hA
    rcases hle.lt_or_eq with hlt | h_eq
    · exact ⟨α, N, hα, hN, hlt, hAeq⟩
    · exfalso
      obtain ⟨r, hr0, hspec, v, _, hv_ne, hNv⟩ :=
        exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hN.apply i j)
      have hr : r = α := by
        have hpr : perronRoot N = r := by
          rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
        linarith
      have hAv : A *ᵥ v = 0 := by
        rw [hAeq, sub_mulVec, smul_mulVec, one_mulVec, hNv, hr, sub_self]
      have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
      have hv0 : v = 0 := by
        calc v = (A⁻¹ * A) *ᵥ v := by rw [Matrix.nonsing_inv_mul A hunit, one_mulVec]
          _ = A⁻¹ *ᵥ (A *ᵥ v) := (Matrix.mulVec_mulVec v A⁻¹ A).symm
          _ = 0 := by rw [hAv, mulVec_zero]
      exact hv_ne hv0

/-- For a Markov sub-generator `Q`, `-Q` is a nonsingular M-matrix if and only if
`(-Q).det ≠ 0`. -/
theorem IsSubGenerator.neg_isNonsingularMMatrix_iff_det_ne_zero {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSubGenerator) : (-Q).IsNonsingularMMatrix ↔ (-Q).det ≠ 0 :=
  ⟨fun h ↦ h.det_ne_zero, isNonsingularMMatrix_of_isMMatrix_of_det_ne_zero hQ.neg_isMMatrix⟩

/-- Sharpness witness on `Fin 2`: a conservative Markov sub-generator `Q` with `(-Q).det = 0`, so
`-Q` is a singular M-matrix and not a nonsingular M-matrix. -/
theorem exists_isSubGenerator_det_eq_zero :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
      Q.IsSubGenerator ∧ (-Q).det = 0 ∧ ¬ (-Q).IsNonsingularMMatrix := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then -1 else 1
  have hmetz : Q.IsMetzler := isMetzler_iff.mpr fun i j hij ↦ by simp [Q, hij]
  have hrow : ∀ i, ∑ j, Q i j ≤ 0 := fun i ↦ by
    fin_cases i <;> simp [Q, Fin.sum_univ_two]
  have hdet : (-Q).det = 0 := by
    simp [Q, Matrix.det_fin_two]
  exact ⟨Q, ⟨hmetz, hrow⟩, hdet, fun hM ↦ hM.det_ne_zero hdet⟩

/-- Separation witness on `Fin 2`: a nonsingular M-matrix `V` whose negation `-V` has a strictly
positive row sum and is therefore not a Markov sub-generator. -/
theorem exists_isNonsingularMMatrix_not_neg_isSubGenerator :
    ∃ V : Matrix (Fin 2) (Fin 2) ℝ, V.IsNonsingularMMatrix ∧ ¬ (-V).IsSubGenerator := by
  let V : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else -2) else (if j = 0 then 0 else 3)
  have hZ : V.IsZMatrix := isZMatrix_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [V]
  have hM : V.IsNonsingularMMatrix := by
    refine ((isNonsingularMMatrix_finTwo_tfae hZ).out 1 2).mpr ?_
    simp [V, Matrix.det_fin_two]
  have hnot : ¬ (-V).IsSubGenerator := fun hsub ↦ by
    have h0 := hsub.row_sum_nonpos 0
    simp [V, Fin.sum_univ_two] at h0
  exact ⟨V, hM, hnot⟩

end SubGeneratorMMatrix

/-! ### 2. Next-generation pairs and dot-notation threshold bridges -/

section NextGenPair

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An ordered pair `(F, V)` of real square matrices is a **next-generation pair** (van den
Driessche–Watmough splitting of `F - V`) if `F` is entrywise nonnegative and `V` is a nonsingular
M-matrix. -/
def IsNextGenPair (F V : Matrix ι ι ℝ) : Prop :=
  F.IsEntrywiseNonneg ∧ V.IsNonsingularMMatrix

/-- Definitional expansion of `Matrix.IsNextGenPair`. -/
theorem isNextGenPair_def (F V : Matrix ι ι ℝ) :
    IsNextGenPair F V ↔ F.IsEntrywiseNonneg ∧ V.IsNonsingularMMatrix :=
  Iff.rfl

/-- `IsNextGenPair F V` holds iff `F` is entrywise nonnegative and `V` is a nonsingular M-matrix. -/
@[simp, grind =]
theorem isNextGenPair_iff {F V : Matrix ι ι ℝ} :
    IsNextGenPair F V ↔ F.IsEntrywiseNonneg ∧ V.IsNonsingularMMatrix :=
  Iff.rfl

/-- Projection to entrywise nonnegativity of `F`. -/
theorem IsNextGenPair.nonneg {F V : Matrix ι ι ℝ} (h : IsNextGenPair F V) :
    F.IsEntrywiseNonneg :=
  h.1

/-- Projection to the nonsingular M-matrix property of `V`. -/
theorem IsNextGenPair.isNonsingularMMatrix {F V : Matrix ι ι ℝ} (h : IsNextGenPair F V) :
    V.IsNonsingularMMatrix :=
  h.2

/-- For a next-generation pair `(F, V)`, `F - V` is a Metzler matrix. -/
theorem IsNextGenPair.sub_isMetzler {F V : Matrix ι ι ℝ} (h : IsNextGenPair F V) :
    (F - V).IsMetzler :=
  isMetzler_sub_of_nonneg_of_isZMatrix h.nonneg h.isNonsingularMMatrix.isZMatrix

/-- For a next-generation pair `(F, V)`, `V - F` is a Z-matrix. -/
theorem IsNextGenPair.sub_rev_isZMatrix {F V : Matrix ι ι ℝ} (h : IsNextGenPair F V) :
    (V - F).IsZMatrix :=
  isZMatrix_sub_of_isZMatrix_of_nonneg h.isNonsingularMMatrix.isZMatrix h.nonneg

/-- For a next-generation pair `(F, V)`, `(V, F)` is an M-splitting of `V - F`. -/
theorem IsNextGenPair.sub_rev_isMSplitting {F V : Matrix ι ι ℝ} (h : IsNextGenPair F V) :
    (V - F).IsMSplitting V F :=
  isMSplitting_iff.mpr ⟨rfl, h.isNonsingularMMatrix, h.nonneg⟩

/-- The next-generation matrix `nextGenerationMatrix F V` of a next-generation pair is entrywise
nonnegative. -/
theorem IsNextGenPair.nextGenerationMatrix_isEntrywiseNonneg {F V : Matrix ι ι ℝ}
    (h : IsNextGenPair F V) : (nextGenerationMatrix F V).IsEntrywiseNonneg :=
  _root_.Matrix.nextGenerationMatrix_isEntrywiseNonneg h.nonneg h.isNonsingularMMatrix

/-- Similarity invariance: `nextGenerationNumber F V = perronRoot (V⁻¹ * F)`. -/
theorem nextGenerationNumber_eq_perronRoot_inv_mul (F V : Matrix ι ι ℝ) :
    nextGenerationNumber F V = perronRoot (V⁻¹ * F) := by
  rw [nextGenerationNumber_def, perronRoot_mul_comm]

/-- For a next-generation pair `(F, V)`, `F - V` is Hurwitz stable iff `V - F` is a nonsingular
M-matrix. -/
theorem IsNextGenPair.isHurwitzStable_sub_iff_isNonsingularMMatrix {F V : Matrix ι ι ℝ}
    (h : IsNextGenPair F V) :
    (F - V).IsHurwitzStable ↔ (V - F).IsNonsingularMMatrix :=
  _root_.Matrix.isHurwitzStable_sub_iff_isNonsingularMMatrix h.nonneg
    h.isNonsingularMMatrix.isZMatrix

/-- **Van den Driessche–Watmough stability threshold**: for a next-generation pair `(F, V)`,
`F - V` is Hurwitz stable iff `nextGenerationNumber F V < 1`. -/
theorem IsNextGenPair.isHurwitzStable_sub_iff_lt_one {F V : Matrix ι ι ℝ}
    (h : IsNextGenPair F V) :
    (F - V).IsHurwitzStable ↔ nextGenerationNumber F V < 1 :=
  isHurwitzStable_sub_iff_nextGenerationNumber_lt_one h.nonneg h.isNonsingularMMatrix

/-- **Singular M-matrix threshold**: for a next-generation pair `(F, V)`, `V - F` is an M-matrix
iff `nextGenerationNumber F V ≤ 1`. -/
theorem IsNextGenPair.isMMatrix_sub_iff_le_one {F V : Matrix ι ι ℝ}
    (h : IsNextGenPair F V) :
    (V - F).IsMMatrix ↔ nextGenerationNumber F V ≤ 1 :=
  isMMatrix_sub_iff_nextGenerationNumber_le_one h.nonneg h.isNonsingularMMatrix

/-- **Supercritical positive real root characterization**: for a next-generation pair `(F, V)`,
`1 < nextGenerationNumber F V` iff `(F - V).charpoly` has a strictly positive real root. -/
theorem IsNextGenPair.one_lt_iff_exists_pos_isRoot_charpoly {F V : Matrix ι ι ℝ}
    (h : IsNextGenPair F V) :
    1 < nextGenerationNumber F V ↔ ∃ r : ℝ, 0 < r ∧ (F - V).charpoly.IsRoot r := by
  constructor
  · intro hgt
    obtain ⟨hpos, haeval, -, -⟩ :=
      exists_pos_real_eigenvalue_sub_of_one_lt_nextGenerationNumber
        h.nonneg h.isNonsingularMMatrix hgt
    have hroot : (F - V).charpoly.IsRoot (spectralBound (F - V)) := by
      have h1 : aeval (spectralBound (F - V) : ℂ) (F - V).charpoly =
          (algebraMap ℝ ℂ) ((F - V).charpoly.eval (spectralBound (F - V))) := by
        simpa using (Polynomial.aeval_algebraMap_apply ℂ (spectralBound (F - V)) (F - V).charpoly)
      rw [h1] at haeval
      exact Complex.ofReal_eq_zero.mp haeval
    exact ⟨spectralBound (F - V), hpos, hroot⟩
  · rintro ⟨r, hr, hroot⟩
    by_contra hle
    push Not at hle
    rcases isEmpty_or_nonempty ι with _ | _
    · have hch : (F - V).charpoly = 1 := by
        rw [Matrix.charpoly, Matrix.det_isEmpty]
      rw [Polynomial.IsRoot.def, hch, Polynomial.eval_one] at hroot
      exact one_ne_zero hroot
    · have hsb : spectralBound (F - V) ≤ 0 :=
        (spectralBound_sub_nonpos_iff_nextGenerationNumber_le_one
          h.nonneg h.isNonsingularMMatrix).mpr hle
      have hmem : (r : ℂ) ∈ spectrum ℂ ((F - V).map Complex.ofReal) := by
        rw [mem_spectrum_map_ofReal_iff]
        have h1 : aeval (r : ℂ) (F - V).charpoly =
            (algebraMap ℝ ℂ) ((F - V).charpoly.eval r) := by
          simpa using (Polynomial.aeval_algebraMap_apply ℂ r (F - V).charpoly)
        rw [h1, Polynomial.IsRoot.def.mp hroot, map_zero]
      have hre : r ≤ spectralBound (F - V) := by simpa using re_le_spectralBound hmem
      linarith

/-- If `1 < nextGenerationNumber F V`, then `F - V` is not Hurwitz stable. -/
theorem IsNextGenPair.not_isHurwitzStable_of_one_lt {F V : Matrix ι ι ℝ}
    (h : IsNextGenPair F V) (hgt : 1 < nextGenerationNumber F V) :
    ¬ (F - V).IsHurwitzStable :=
  (exists_pos_real_eigenvalue_sub_of_one_lt_nextGenerationNumber
    h.nonneg h.isNonsingularMMatrix hgt).2.2.1

end NextGenPair

/-! ### 3. Block-triangular and `2 × 2` Perron-root formulas -/

section BlockAndFinTwoFormulas

private lemma spectralRadius_eq_biSup_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    spectralRadius ℂ M = ⨆ z ∈ spectrum ℂ M, (‖z‖₊ : ℝ≥0∞) := by
  rw [spectralRadius, quasispectrum_eq_spectrum_union_zero, iSup_union]
  simp

private lemma perronRoot_eq_max_of_charpoly_eq_mul {ι ι₁ ι₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M : Matrix ι ι ℝ} {A : Matrix ι₁ ι₁ ℝ} {D : Matrix ι₂ ι₂ ℝ}
    (hchar : M.charpoly = A.charpoly * D.charpoly) :
    perronRoot M = max (perronRoot A) (perronRoot D) := by
  have hcharC : (M.map Complex.ofReal).charpoly =
      (A.map Complex.ofReal).charpoly * (D.map Complex.ofReal).charpoly := by
    rw [charpoly_map_ofReal, charpoly_map_ofReal, charpoly_map_ofReal, hchar, Polynomial.map_mul]
  have hspec : spectrum ℂ (M.map Complex.ofReal) =
      spectrum ℂ (A.map Complex.ofReal) ∪ spectrum ℂ (D.map Complex.ofReal) := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcharC, Polynomial.IsRoot.def, eval_mul,
      mul_eq_zero, ← Polynomial.IsRoot.def, ← Polynomial.IsRoot.def,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
      Set.mem_union]
  have hrad : spectralRadius ℂ (M.map Complex.ofReal) =
      max (spectralRadius ℂ (A.map Complex.ofReal))
        (spectralRadius ℂ (D.map Complex.ofReal)) := by
    rw [spectralRadius_eq_biSup_spectrum, spectralRadius_eq_biSup_spectrum,
      spectralRadius_eq_biSup_spectrum, hspec, iSup_union]
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot,
    ← spectralRadius_map_ofReal_eq_ofReal_perronRoot,
    ← spectralRadius_map_ofReal_eq_ofReal_perronRoot, ← ENNReal.ofReal_max] at hrad
  have hnn : 0 ≤ max (perronRoot A) (perronRoot D) :=
    le_max_of_le_left (perronRoot_nonneg A)
  have htoReal := congrArg ENNReal.toReal hrad
  rwa [ENNReal.toReal_ofReal (perronRoot_nonneg M), ENNReal.toReal_ofReal hnn] at htoReal

private lemma charpoly_fin_one_const (c : ℝ) :
    (Matrix.of fun _ _ : Fin 1 ↦ c).charpoly = X - C c := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_one]
  simp

private lemma perronRoot_fin_one_const (c : ℝ) :
    perronRoot (Matrix.of fun _ _ : Fin 1 ↦ c) = |c| := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ : Fin 1 ↦ c
  have hspec : spectrum ℂ (M.map Complex.ofReal) = {(c : ℂ)} := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_map_ofReal, charpoly_fin_one_const]
    simp [Polynomial.IsRoot.def, sub_eq_zero]
  rw [perronRoot_def, spectralRadius_eq_biSup_spectrum]
  change (⨆ z ∈ spectrum ℂ (M.map Complex.ofReal), (‖z‖₊ : ℝ≥0∞)).toReal = |c|
  rw [hspec]
  simp

/-- **Block lower-triangular Perron root**: `perronRoot (fromBlocks A 0 C D)` equals
`max (perronRoot A) (perronRoot D)`. -/
theorem perronRoot_fromBlocks_zero₁₂ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℝ) (C : Matrix ι₂ ι₁ ℝ) (D : Matrix ι₂ ι₂ ℝ) :
    perronRoot (fromBlocks A 0 C D) = max (perronRoot A) (perronRoot D) := by
  classical
  exact perronRoot_eq_max_of_charpoly_eq_mul (Matrix.charpoly_fromBlocks_zero₁₂ A C D)

/-- **Block upper-triangular Perron root**: `perronRoot (fromBlocks A B 0 D)` equals
`max (perronRoot A) (perronRoot D)`. -/
theorem perronRoot_fromBlocks_zero₂₁ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₁ ι₂ ℝ) (D : Matrix ι₂ ι₂ ℝ) :
    perronRoot (fromBlocks A B 0 D) = max (perronRoot A) (perronRoot D) := by
  classical
  exact perronRoot_eq_max_of_charpoly_eq_mul (Matrix.charpoly_fromBlocks_zero₂₁ A B D)

/-- **Explicit `2 × 2` nonnegative Perron-root formula**: for `a, b, c, d ≥ 0`, the Perron root of
`[[a, b], [c, d]]` equals `((a + d) + √((a - d)² + 4bc)) / 2`. -/
theorem perronRoot_fin_two_of_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) :
    perronRoot
        (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)) =
      ((a + d) + Real.sqrt ((a - d) ^ 2 + 4 * b * c)) / 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
  let Δ : ℝ := (a - d) ^ 2 + 4 * b * c
  have hΔ : 0 ≤ Δ := by positivity
  let s : ℝ := Real.sqrt Δ
  have hs : 0 ≤ s := Real.sqrt_nonneg Δ
  have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ
  let r₁ : ℝ := ((a + d) + s) / 2
  let r₂ : ℝ := ((a + d) - s) / 2
  have hsum : r₁ + r₂ = a + d := by dsimp [r₁, r₂]; ring
  have hprod : r₁ * r₂ = a * d - b * c := by
    have h1 : r₁ * r₂ = ((a + d) ^ 2 - s ^ 2) / 4 := by dsimp [r₁, r₂]; ring
    rw [h1, hs_sq]
    dsimp [Δ]
    ring
  have hchar : M.charpoly =
      (Matrix.of fun _ _ : Fin 1 ↦ r₁).charpoly *
        (Matrix.of fun _ _ : Fin 1 ↦ r₂).charpoly := by
    have htr : M.trace = a + d := by simp [M, Matrix.trace_fin_two]
    have hdet : M.det = a * d - b * c := by simp [M, Matrix.det_fin_two]
    rw [charpoly_fin_one_const, charpoly_fin_one_const, Matrix.charpoly_fin_two, htr, hdet,
      ← hsum, ← hprod]
    simp only [map_add, map_mul]
    ring
  rw [perronRoot_eq_max_of_charpoly_eq_mul hchar, perronRoot_fin_one_const,
    perronRoot_fin_one_const]
  have hr₁_nn : 0 ≤ r₁ := by dsimp [r₁]; positivity
  have habs₂ : |r₂| ≤ r₁ := abs_le.mpr ⟨by dsimp [r₁, r₂]; linarith, by dsimp [r₁, r₂]; linarith⟩
  rw [abs_of_nonneg hr₁_nn, max_eq_left habs₂]

/-- **Antidiagonal `2 × 2` Perron-root formula**: for `a, b ≥ 0`, the Perron root of
`[[0, a], [b, 0]]` (such as a two-host vector-borne next-generation matrix) equals `√(a * b)`. -/
theorem perronRoot_fin_two_antidiag {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    perronRoot
        (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then 0 else a) else (if j = 0 then b else 0)) =
      Real.sqrt (a * b) := by
  rw [perronRoot_fin_two_of_nonneg le_rfl ha hb le_rfl]
  have h4 : (0 - 0) ^ 2 + 4 * a * b = 4 * (a * b) := by ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
  ring

end BlockAndFinTwoFormulas

end Matrix
