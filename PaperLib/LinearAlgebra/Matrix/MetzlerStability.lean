module

public import PaperLib.Analysis.Complex.UnitDiskStability
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.SmallGain

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Positive-Vector Characterizations of Metzler Hurwitz and Nonnegative Schur Stability

This module develops positive-vector linear-inequality characterizations of discrete-time Schur
stability for entrywise nonnegative matrices and continuous-time Hurwitz stability for Metzler
matrices, valid on every finite index type `ι` (including empty index types) without assuming
irreducibility:

1. **Nonnegative Schur stability**: for `A : Matrix ι ι ℝ` with `A.IsEntrywiseNonneg`, equivalence
   between `A.IsSchurStable`, `A.perronRoot < 1`
   (`PaperLib.Matrix.IsEntrywiseNonneg.isSchurStable_iff_perronRoot_lt_one`), existence of a
   strictly positive vector `ζ` satisfying `(A *ᵥ ζ) i < ζ i` for all `i`
   (`PaperLib.Matrix.IsEntrywiseNonneg.isSchurStable_iff_exists_pos_mulVec_lt`), the transpose
   dual `∃ ξ > 0, ∀ i, (Aᵀ *ᵥ ξ) i < ξ i`
   (`PaperLib.Matrix.IsEntrywiseNonneg.isSchurStable_iff_exists_pos_transpose_mulVec_lt`), and the
   nonsingular M-matrix characterization `(1 - A).IsNonsingularMMatrix`
   (`PaperLib.Matrix.IsEntrywiseNonneg.isSchurStable_iff_one_sub_isNonsingularMMatrix`).
2. **Metzler Hurwitz stability**: for `A : Matrix ι ι ℝ` with `A.IsMetzler`, equivalence between
   `A.IsHurwitzStable`, existence of a strictly positive vector `ζ` satisfying `(A *ᵥ ζ) i < 0`
   for all `i` (`PaperLib.Matrix.IsMetzler.isHurwitzStable_iff_exists_pos_mulVec_lt_zero`), the
   transpose dual `∃ ξ > 0, ∀ i, (Aᵀ *ᵥ ξ) i < 0`
   (`PaperLib.Matrix.IsMetzler.isHurwitzStable_iff_exists_pos_transpose_mulVec_lt_zero`), and
   `(-A).IsNonsingularMMatrix`
   (`PaperLib.Matrix.IsMetzler.isHurwitzStable_iff_neg_isNonsingularMMatrix`).
3. **Non-vacuity and sharpness witnesses**: concrete coupled `Fin 2` stable witnesses (including a
   Metzler Hurwitz matrix with strictly negative diagonal entries), non-nonnegative Schur and
   non-Metzler Hurwitz counterexamples where no strictly positive subinvariant vector exists,
   non-strict inequality boundary witnesses, and `Fin 0` empty-index verification.

## Main declarations

* `PaperLib.Matrix.IsEntrywiseNonneg.isSchurStable_iff_perronRoot_lt_one`
* `PaperLib.Matrix.IsEntrywiseNonneg.isSchurStable_iff_exists_pos_mulVec_lt`
* `PaperLib.Matrix.IsEntrywiseNonneg.isSchurStable_iff_exists_pos_transpose_mulVec_lt`
* `PaperLib.Matrix.IsEntrywiseNonneg.isSchurStable_iff_one_sub_isNonsingularMMatrix`
* `PaperLib.Matrix.IsMetzler.isHurwitzStable_iff_exists_pos_mulVec_lt_zero`
* `PaperLib.Matrix.IsMetzler.isHurwitzStable_iff_exists_pos_transpose_mulVec_lt_zero`
* `PaperLib.Matrix.IsMetzler.isHurwitzStable_iff_neg_isNonsingularMMatrix`
* `PaperLib.Matrix.exists_not_isEntrywiseNonneg_isSchurStable_no_pos_mulVec_fin_two`
* `PaperLib.Matrix.exists_not_isMetzler_isHurwitzStable_no_pos_mulVec_fin_two`
* `PaperLib.Matrix.exists_nonstrict_pos_mulVec_unstable_sharpness_fin_two`
* `PaperLib.Matrix.isSchurStable_and_isHurwitzStable_fin_zero`

## References

* L. Farina and S. Rinaldi, *Positive Linear Systems: Theory and Applications*, John Wiley & Sons,
  2000 (doi:10.1002/9781118033029).
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994
  (doi:10.1137/1.9781611971262).
* R. S. Varga, *Matrix Iterative Analysis*, Springer-Verlag Berlin Heidelberg, 2000
  (doi:10.1007/978-3-642-05156-2).
* E. Seneta, *Non-negative Matrices and Markov Chains*, Springer New York, 1981
  (doi:10.1007/0-387-32792-4).
-/

public section

open Filter Polynomial
open scoped Matrix

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Positive-vector characterizations of nonnegative Schur stability -/

section NonnegativeSchur

private lemma map_algebraMap_eq_map_ofReal {ι : Type*} (A : Matrix ι ι ℝ) :
    A.map (algebraMap ℝ ℂ) = A.map Complex.ofReal := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An entrywise nonnegative real square matrix `A` is Schur stable if and only if its Perron
root is strictly less than `1` (valid on every finite index type, including empty ones). -/
theorem IsEntrywiseNonneg.isSchurStable_iff_perronRoot_lt_one {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) : A.IsSchurStable ↔ A.perronRoot < 1 := by
  constructor
  · intro hstab
    rcases isEmpty_or_nonempty ι with _ | _
    · rw [perronRoot_eq_zero_of_isEmpty]
      exact zero_lt_one
    · obtain ⟨r, hr0, hspec, v, _, hvne, hAv⟩ :=
        exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hA.apply i j)
      have hr_eq : A.perronRoot = r := by
        rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
      let vC : ι → ℂ := fun i ↦ (v i : ℂ)
      have hvC_ne : vC ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hvne
        exact Function.ne_iff.mpr ⟨i₀, Complex.ofReal_ne_zero.mpr hi₀⟩
      have hAvC : A.map Complex.ofRealHom *ᵥ vC = (r : ℂ) • vC := by
        ext i
        simpa [vC, mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hAv i)
      have hmem : (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofRealHom) :=
        mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨vC, hvC_ne, hAvC⟩
      have hnorm : ‖(r : ℂ)‖ < 1 :=
        isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hstab (r : ℂ) hmem
      rw [Complex.norm_real, Real.norm_of_nonneg hr0] at hnorm
      rwa [hr_eq]
  · intro hρ
    exact isSchurStable_iff.mpr (tendsto_pow_atTop_zero_of_perronRoot_lt_one hρ)

/-- **Positive-vector criterion for nonnegative Schur stability**: an entrywise nonnegative real
square matrix `A` is Schur stable if and only if there exists a strictly positive vector `ζ`
satisfying `(A *ᵥ ζ) i < ζ i` for all `i`. -/
theorem IsEntrywiseNonneg.isSchurStable_iff_exists_pos_mulVec_lt {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) :
    A.IsSchurStable ↔ ∃ ζ : ι → ℝ, (∀ i, 0 < ζ i) ∧ ∀ i, (A *ᵥ ζ) i < ζ i := by
  rw [IsEntrywiseNonneg.isSchurStable_iff_perronRoot_lt_one hA]
  have h := (tfae_perronRoot_lt hA zero_lt_one).out 1 4
  simpa only [one_mul] using h

/-- **Transpose positive-vector criterion for nonnegative Schur stability**: an entrywise
nonnegative real square matrix `A` is Schur stable if and only if there exists a strictly positive
vector `ξ` satisfying `(Aᵀ *ᵥ ξ) i < ξ i` for all `i`. -/
theorem IsEntrywiseNonneg.isSchurStable_iff_exists_pos_transpose_mulVec_lt {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) :
    A.IsSchurStable ↔ ∃ ξ : ι → ℝ, (∀ i, 0 < ξ i) ∧ ∀ i, (Aᵀ *ᵥ ξ) i < ξ i := by
  rw [← isSchurStable_transpose_iff]
  exact IsEntrywiseNonneg.isSchurStable_iff_exists_pos_mulVec_lt hA.transpose

/-- **M-matrix characterization of nonnegative Schur stability**: an entrywise nonnegative real
square matrix `A` is Schur stable if and only if `1 - A` is a nonsingular M-matrix. -/
theorem IsEntrywiseNonneg.isSchurStable_iff_one_sub_isNonsingularMMatrix {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) :
    A.IsSchurStable ↔ ((1 : Matrix ι ι ℝ) - A).IsNonsingularMMatrix := by
  rw [IsEntrywiseNonneg.isSchurStable_iff_perronRoot_lt_one hA]
  have h := (tfae_perronRoot_lt hA zero_lt_one).out 1 2
  simpa only [one_smul] using h

end NonnegativeSchur

/-! ### 2. Positive-vector characterizations of Metzler Hurwitz stability -/

section MetzlerHurwitz

private lemma isEntrywiseNonneg_add_smul_one_of_isMetzler {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsMetzler) {μ : ℝ} (hdiag : ∀ i, 0 ≤ A i i + μ) :
    (A + μ • (1 : Matrix ι ι ℝ)).IsEntrywiseNonneg := by
  rw [isEntrywiseNonneg_iff]
  intro i j
  by_cases hij : i = j
  · subst hij
    simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      using hdiag i
  · simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
      mul_zero, add_zero] using hA.offDiag hij

private lemma map_ofReal_add_smul_one {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (μ : ℝ) :
    (A + μ • (1 : Matrix ι ι ℝ)).map Complex.ofReal =
      A.map Complex.ofReal + (μ : ℂ) • (1 : Matrix ι ι ℂ) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mem_spectrum_map_add_smul_one_sub {A : Matrix ι ι ℝ} {μ : ℝ} {w : ℂ}
    (hw : w ∈ spectrum ℂ ((A + μ • (1 : Matrix ι ι ℝ)).map Complex.ofReal)) :
    w - (μ : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
  rw [map_ofReal_add_smul_one, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hw
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  simpa only [sub_smul, sub_sub_sub_cancel_right] using by
    convert hw using 2
    abel

private lemma norm_add_ofReal_lt_of_re_neg {z : ℂ} {μ : ℝ} (hz : z.re < 0) (hμ : 0 < μ)
    (hbound : ‖z‖ ^ 2 / (-2 * z.re) < μ) : ‖z + (μ : ℂ)‖ < μ := by
  have hden : 0 < -2 * z.re := by linarith
  have hmul : ‖z‖ ^ 2 < μ * (-2 * z.re) := (div_lt_iff₀ hden).mp hbound
  have hsq : ‖z + (μ : ℂ)‖ ^ 2 < μ ^ 2 := by
    have hnorm_z : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hnorm_w : ‖z + (μ : ℂ)‖ ^ 2 = (z.re + μ) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
      ring
    linarith
  exact (sq_lt_sq₀ (norm_nonneg _) hμ.le).mp hsq

/-- **Positive-vector criterion for Metzler Hurwitz stability**: a Metzler matrix `A` is Hurwitz
stable if and only if there exists a strictly positive vector `ζ` satisfying `(A *ᵥ ζ) i < 0` for
all `i` (valid on every finite index type, including empty ones). -/
theorem IsMetzler.isHurwitzStable_iff_exists_pos_mulVec_lt_zero {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) :
    A.IsHurwitzStable ↔ ∃ ζ : ι → ℝ, (∀ i, 0 < ζ i) ∧ ∀ i, (A *ᵥ ζ) i < 0 := by
  constructor
  · intro hH
    rcases isEmpty_or_nonempty ι with _ | _
    · exact ⟨isEmptyElim, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩
    · let S : Finset ℂ := (A.map Complex.ofReal).charpoly.roots.toFinset
      let term : ℂ → ℝ := fun z ↦ if z.re < 0 then ‖z‖ ^ 2 / (-2 * z.re) else 0
      have hterm_nn : ∀ z : ℂ, 0 ≤ term z := fun z ↦ by
        dsimp only [term]
        split_ifs with hz
        · exact div_nonneg (sq_nonneg _) (by linarith)
        · exact le_rfl
      let μ : ℝ := 1 + (∑ i : ι, max (-A i i) 0) + ∑ z ∈ S, term z
      have hdiag_sum_nn : 0 ≤ ∑ i : ι, max (-A i i) 0 :=
        Finset.sum_nonneg fun i _ ↦ le_max_right _ _
      have hspec_sum_nn : 0 ≤ ∑ z ∈ S, term z := Finset.sum_nonneg fun z _ ↦ hterm_nn z
      have hμ_pos : 0 < μ := by linarith
      let B : Matrix ι ι ℝ := A + μ • (1 : Matrix ι ι ℝ)
      have hB : B.IsEntrywiseNonneg := isEntrywiseNonneg_add_smul_one_of_isMetzler hA fun i ↦ by
        have hi : -A i i ≤ ∑ j : ι, max (-A j j) 0 :=
          (le_max_left (-A i i) 0).trans <|
            Finset.single_le_sum (fun j _ ↦ le_max_right (-A j j) 0) (Finset.mem_univ i)
        linarith
      have hspec_lt : ∀ w ∈ spectrum ℂ (B.map Complex.ofReal), ‖w‖ < μ := by
        intro w hw
        set z : ℂ := w - (μ : ℂ)
        have hz_spec : z ∈ spectrum ℂ (A.map Complex.ofReal) :=
          mem_spectrum_map_add_smul_one_sub hw
        have hz_root : (A.map Complex.ofReal).charpoly.IsRoot z :=
          Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz_spec
        have hz_aeval : aeval z A.charpoly = 0 := by
          have hch : (A.map Complex.ofReal).charpoly = A.charpoly.map (algebraMap ℝ ℂ) := by
            rw [← map_algebraMap_eq_map_ofReal, Matrix.charpoly_map]
          rwa [Polynomial.IsRoot.def, hch, Polynomial.eval_map_algebraMap] at hz_root
        have hz_re : z.re < 0 := isHurwitzStable_iff.mp hH z hz_aeval
        have hz_mem : z ∈ S := Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hz_root)
        have hterm_eq : term z = ‖z‖ ^ 2 / (-2 * z.re) := by
          dsimp only [term]
          exact ite_eq_left_iff.mpr fun hnot ↦ absurd hz_re hnot
        have hterm_le : ‖z‖ ^ 2 / (-2 * z.re) ≤ ∑ q ∈ S, term q := by
          rw [← hterm_eq]
          exact Finset.single_le_sum (fun q _ ↦ hterm_nn q) hz_mem
        have hw_eq : w = z + (μ : ℂ) := by dsimp [z]; ring
        rw [hw_eq]
        exact norm_add_ofReal_lt_of_re_neg hz_re hμ_pos (by linarith)
      obtain ⟨r, hr0, hspec, v, _, hvne, hBv⟩ :=
        exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hB.apply i j)
      have hr_eq : B.perronRoot = r := by
        rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
      let vC : ι → ℂ := fun i ↦ (v i : ℂ)
      have hvC_ne : vC ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hvne
        exact Function.ne_iff.mpr ⟨i₀, Complex.ofReal_ne_zero.mpr hi₀⟩
      have hBvC : B.map Complex.ofReal *ᵥ vC = (r : ℂ) • vC := by
        ext i
        simpa [vC, mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hBv i)
      have hr_mem : (r : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal) :=
        mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨vC, hvC_ne, hBvC⟩
      have hr_lt : r < μ := by
        simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hspec_lt (r : ℂ) hr_mem
      obtain ⟨ζ, hζ, hBζ⟩ := (tfae_perronRoot_lt hB hμ_pos).out 1 4 |>.mp (hr_eq ▸ hr_lt)
      refine ⟨ζ, hζ, fun i ↦ ?_⟩
      have hBi : (B *ᵥ ζ) i = (A *ᵥ ζ) i + μ * ζ i := by
        simp [B, add_mulVec, smul_mulVec, one_mulVec]
      linarith [hBζ i]
  · rintro ⟨ζ, hζ, hAζ⟩
    let μ : ℝ := 1 + ∑ i : ι, max (-A i i) 0
    have hdiag_sum_nn : 0 ≤ ∑ i : ι, max (-A i i) 0 :=
      Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    have hμ_pos : 0 < μ := by linarith
    let B : Matrix ι ι ℝ := A + μ • (1 : Matrix ι ι ℝ)
    have hB : B.IsEntrywiseNonneg := isEntrywiseNonneg_add_smul_one_of_isMetzler hA fun i ↦ by
      have hi : -A i i ≤ ∑ j : ι, max (-A j j) 0 :=
        (le_max_left (-A i i) 0).trans <|
          Finset.single_le_sum (fun j _ ↦ le_max_right (-A j j) 0) (Finset.mem_univ i)
      linarith
    have hBρ : B.perronRoot < μ :=
      perronRoot_lt_of_exists_pos_mulVec_lt hB hμ_pos hζ fun i ↦ by
        have hBi : (B *ᵥ ζ) i = (A *ᵥ ζ) i + μ * ζ i := by
          simp [B, add_mulVec, smul_mulVec, one_mulVec]
        linarith [hAζ i]
    rw [isHurwitzStable_iff_forall_eigenvector]
    intro z v hv hAv
    have hBv : B.map Complex.ofReal *ᵥ v = (z + (μ : ℂ)) • v := by
      rw [map_ofReal_add_smul_one, add_mulVec, smul_mulVec, one_mulVec,
        ← map_algebraMap_eq_map_ofReal, hAv, add_smul]
    have hmem : z + (μ : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal) :=
      mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hBv⟩
    have hle : (‖z + (μ : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ (B.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂_of_le (z + (μ : ℂ)) hmem le_rfl
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot B, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg B)] at hle
    have hnorm_eq : (‖z + (μ : ℂ)‖₊ : ℝ) = ‖z + (μ : ℂ)‖ := rfl
    have hre : z.re + μ ≤ ‖z + (μ : ℂ)‖ := by
      simpa only [Complex.add_re, Complex.ofReal_re] using Complex.re_le_norm (z + (μ : ℂ))
    linarith [hnorm_eq ▸ hle]

/-- **Transpose positive-vector criterion for Metzler Hurwitz stability**: a Metzler matrix `A`
is Hurwitz stable if and only if there exists a strictly positive vector `ξ` satisfying
`(Aᵀ *ᵥ ξ) i < 0` for all `i`. -/
theorem IsMetzler.isHurwitzStable_iff_exists_pos_transpose_mulVec_lt_zero {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) :
    A.IsHurwitzStable ↔ ∃ ξ : ι → ℝ, (∀ i, 0 < ξ i) ∧ ∀ i, (Aᵀ *ᵥ ξ) i < 0 := by
  rw [← isHurwitzStable_transpose_iff]
  exact IsMetzler.isHurwitzStable_iff_exists_pos_mulVec_lt_zero hA.transpose

/-- **M-matrix characterization of Metzler Hurwitz stability**: a Metzler matrix `A` is Hurwitz
stable if and only if `-A` is a nonsingular M-matrix. -/
theorem IsMetzler.isHurwitzStable_iff_neg_isNonsingularMMatrix {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) : A.IsHurwitzStable ↔ (-A).IsNonsingularMMatrix := by
  rw [IsMetzler.isHurwitzStable_iff_exists_pos_mulVec_lt_zero hA]
  constructor
  · rintro ⟨ζ, hζ, hAζ⟩
    let μ : ℝ := 1 + ∑ i : ι, max (-A i i) 0
    have hdiag_sum_nn : 0 ≤ ∑ i : ι, max (-A i i) 0 :=
      Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    have hμ_pos : 0 < μ := by linarith
    let N : Matrix ι ι ℝ := A + μ • (1 : Matrix ι ι ℝ)
    have hN : N.IsEntrywiseNonneg := isEntrywiseNonneg_add_smul_one_of_isMetzler hA fun i ↦ by
      have hi : -A i i ≤ ∑ j : ι, max (-A j j) 0 :=
        (le_max_left (-A i i) 0).trans <|
          Finset.single_le_sum (fun j _ ↦ le_max_right (-A j j) 0) (Finset.mem_univ i)
      linarith
    have hNρ : N.perronRoot < μ :=
      perronRoot_lt_of_exists_pos_mulVec_lt hN hμ_pos hζ fun i ↦ by
        have hNi : (N *ᵥ ζ) i = (A *ᵥ ζ) i + μ * ζ i := by
          simp [N, add_mulVec, smul_mulVec, one_mulVec]
        linarith [hAζ i]
    exact ⟨μ, N, hμ_pos.le, hN, hNρ, by simp [N]⟩
  · intro hM
    obtain ⟨α, N, _, hN, hρ, hEq⟩ := isNonsingularMMatrix_iff.mp hM
    have hα : 0 < α := lt_of_le_of_lt (perronRoot_nonneg N) hρ
    obtain ⟨ζ, hζ, hNζ⟩ := (tfae_perronRoot_lt hN hα).out 1 4 |>.mp hρ
    refine ⟨ζ, hζ, fun i ↦ ?_⟩
    have hA_eq : A = N - α • (1 : Matrix ι ι ℝ) := by
      rw [← neg_neg A, hEq]; abel
    have hAi : (A *ᵥ ζ) i = (N *ᵥ ζ) i - α * ζ i := by
      rw [hA_eq, sub_mulVec, smul_mulVec, one_mulVec]; rfl
    linarith [hNζ i]

end MetzlerHurwitz

/-! ### 3. Concrete `Fin 2` and `Fin 0` non-vacuity and sharpness witnesses -/

section Witnesses

/-- Coupled `2 × 2` entrywise nonnegative Schur-stable witness with explicit positive right and
left subinvariant vectors `ζ, ξ > 0` certifying `A *ᵥ ζ < ζ`, `Aᵀ *ᵥ ξ < ξ`, and
`A.perronRoot < 1`. -/
private theorem exists_isEntrywiseNonneg_isSchurStable_fin_two_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsEntrywiseNonneg ∧ A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧
      (∃ ζ : Fin 2 → ℝ, (∀ i, 0 < ζ i) ∧ ∀ i, (A *ᵥ ζ) i < ζ i) ∧
      (∃ ξ : Fin 2 → ℝ, (∀ i, 0 < ξ i) ∧ ∀ i, (Aᵀ *ᵥ ξ) i < ξ i) ∧
      A.IsSchurStable ∧ A.perronRoot < 1 ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - A).IsNonsingularMMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![1 / 3, 1 / 3]]
  have hA : A.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hζ : ∃ ζ : Fin 2 → ℝ, (∀ i, 0 < ζ i) ∧ ∀ i, (A *ᵥ ζ) i < ζ i :=
    ⟨![1, 1], fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by
      fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num⟩
  have hξ : ∃ ξ : Fin 2 → ℝ, (∀ i, 0 < ξ i) ∧ ∀ i, (Aᵀ *ᵥ ξ) i < ξ i :=
    ⟨![1, 1], fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by
      fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num⟩
  have hstab : A.IsSchurStable :=
    (IsEntrywiseNonneg.isSchurStable_iff_exists_pos_mulVec_lt hA).mpr hζ
  exact ⟨A, hA, by norm_num [A], by norm_num [A], hζ, hξ, hstab,
    (IsEntrywiseNonneg.isSchurStable_iff_perronRoot_lt_one hA).mp hstab,
    (IsEntrywiseNonneg.isSchurStable_iff_one_sub_isNonsingularMMatrix hA).mp hstab⟩

/-- Coupled `2 × 2` Metzler Hurwitz-stable witness with strictly negative diagonal entries (hence
not entrywise nonnegative), explicit positive vectors `ζ, ξ > 0` satisfying `A *ᵥ ζ < 0` and
`Aᵀ *ᵥ ξ < 0`, and cross-verification against `isHurwitzStable_fin_two_iff`. -/
private theorem exists_isMetzler_isHurwitzStable_fin_two_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsMetzler ∧ ¬ A.IsEntrywiseNonneg ∧ A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧
      (∃ ζ : Fin 2 → ℝ, (∀ i, 0 < ζ i) ∧ ∀ i, (A *ᵥ ζ) i < 0) ∧
      (∃ ξ : Fin 2 → ℝ, (∀ i, 0 < ξ i) ∧ ∀ i, (Aᵀ *ᵥ ξ) i < 0) ∧
      A.trace < 0 ∧ 0 < A.det ∧ A.IsHurwitzStable ∧ (-A).IsNonsingularMMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-2 : ℝ), 1], ![2, -3]]
  have hA : A.IsMetzler := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  have hnotnn : ¬ A.IsEntrywiseNonneg := fun h ↦ by
    linarith [show (0 : ℝ) ≤ -2 by simpa [A] using h.apply 0 0]
  have hζ : ∃ ζ : Fin 2 → ℝ, (∀ i, 0 < ζ i) ∧ ∀ i, (A *ᵥ ζ) i < 0 :=
    ⟨![1, 1], fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by
      fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hξ : ∃ ξ : Fin 2 → ℝ, (∀ i, 0 < ξ i) ∧ ∀ i, (Aᵀ *ᵥ ξ) i < 0 :=
    ⟨![3, 2], fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by
      fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hH_vec : A.IsHurwitzStable :=
    (IsMetzler.isHurwitzStable_iff_exists_pos_mulVec_lt_zero hA).mpr hζ
  obtain ⟨htr, hdet⟩ := isHurwitzStable_fin_two_iff A |>.mp hH_vec
  exact ⟨A, hA, hnotnn, by norm_num [A], by norm_num [A], hζ, hξ, htr, hdet, hH_vec,
    (IsMetzler.isHurwitzStable_iff_neg_isNonsingularMMatrix hA).mp hH_vec⟩

/-- Sharpness of entrywise nonnegativity in `isSchurStable_iff_exists_pos_mulVec_lt`: the matrix
`![![3 / 2, 1], ![-1, -1 / 2]]` is Schur stable (double eigenvalue `1 / 2`) yet not entrywise
nonnegative, and no strictly positive vector `ζ > 0` satisfies `(A *ᵥ ζ) i < ζ i` for all `i`. -/
theorem exists_not_isEntrywiseNonneg_isSchurStable_no_pos_mulVec_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ A.IsEntrywiseNonneg ∧ A.IsSchurStable ∧
      ¬ ∃ ζ : Fin 2 → ℝ, (∀ i, 0 < ζ i) ∧ ∀ i, (A *ᵥ ζ) i < ζ i := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 2 : ℝ), 1], ![-1, -1 / 2]]
  have hnotnn : ¬ A.IsEntrywiseNonneg := fun h ↦ by
    linarith [show (0 : ℝ) ≤ -1 by simpa [A] using h.apply 1 0]
  have hstab : A.IsSchurStable := by
    rw [isSchurStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num [A]
  refine ⟨A, hnotnn, hstab, ?_⟩
  rintro ⟨ζ, hζ, hAζ⟩
  have h0 : (A *ᵥ ζ) 0 < ζ 0 := hAζ 0
  have h0_eq : (A *ᵥ ζ) 0 = (3 / 2 : ℝ) * ζ 0 + ζ 1 := by
    simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  linarith [hζ 0, hζ 1]

/-- Sharpness of the Metzler hypothesis in `isHurwitzStable_iff_exists_pos_mulVec_lt_zero`:
`![![1, 2], ![-2, -2]]` is Hurwitz stable (`trace = -1 < 0`, `det = 2 > 0`) yet not Metzler, and
no strictly positive vector `ζ > 0` satisfies `(A *ᵥ ζ) i < 0` for all `i`. -/
theorem exists_not_isMetzler_isHurwitzStable_no_pos_mulVec_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ A.IsMetzler ∧ A.IsHurwitzStable ∧
      ¬ ∃ ζ : Fin 2 → ℝ, (∀ i, 0 < ζ i) ∧ ∀ i, (A *ᵥ ζ) i < 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![-2, -2]]
  have hnotM : ¬ A.IsMetzler := fun h ↦ by
    linarith [show (0 : ℝ) ≤ -2 by simpa [A] using h.offDiag (by decide : (1 : Fin 2) ≠ 0)]
  have hH : A.IsHurwitzStable := by
    rw [isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num [A]
  refine ⟨A, hnotM, hH, ?_⟩
  rintro ⟨ζ, hζ, hAζ⟩
  have h0 : (A *ᵥ ζ) 0 < 0 := hAζ 0
  have h0_eq : (A *ᵥ ζ) 0 = ζ 0 + 2 * ζ 1 := by
    simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  linarith [hζ 0, hζ 1]

/-- Strictness sharpness on `Fin 2`: replacing `<` by `≤` breaks both characterizations:
1. `B = ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]` is nonnegative with `B *ᵥ ![1, 1] ≤ ![1, 1]` yet
   `¬ B.IsSchurStable`.
2. `M = ![![-1, 1], ![1, -1]]` is Metzler with `M *ᵥ ![1, 1] ≤ 0` yet `¬ M.IsHurwitzStable`. -/
theorem exists_nonstrict_pos_mulVec_unstable_sharpness_fin_two :
    (∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      B.IsEntrywiseNonneg ∧
      (∃ ζ : Fin 2 → ℝ, (∀ i, 0 < ζ i) ∧ ∀ i, (B *ᵥ ζ) i ≤ ζ i) ∧
      ¬ B.IsSchurStable) ∧
    (∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsMetzler ∧
      (∃ ζ : Fin 2 → ℝ, (∀ i, 0 < ζ i) ∧ ∀ i, (M *ᵥ ζ) i ≤ 0) ∧
      ¬ M.IsHurwitzStable) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 1], ![1, -1]]
  have hBnn : B.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [B]
  have hBnot : ¬ B.IsSchurStable := by
    rw [isSchurStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num [B]
  have hM : M.IsMetzler := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [M] at hij ⊢
  have hMnot : ¬ M.IsHurwitzStable := by
    rw [isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num [M]
  refine ⟨⟨B, hBnn, ⟨![1, 1], fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by
    fin_cases i <;> simp [B, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num⟩, hBnot⟩,
    ⟨M, hM, ⟨![1, 1], fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by
      fin_cases i <;> simp [M, mulVec, dotProduct, Fin.sum_univ_two]⟩, hMnot⟩⟩

/-- Empty-index sanity witness (`Fin 0`): every `0 × 0` real matrix satisfies both nonnegative Schur
and Metzler Hurwitz positive-vector criteria without `[Nonempty ι]`. -/
theorem isSchurStable_and_isHurwitzStable_fin_zero (A : Matrix (Fin 0) (Fin 0) ℝ) :
    A.IsEntrywiseNonneg ∧ A.IsSchurStable ∧ A.perronRoot < 1 ∧
      A.IsMetzler ∧ A.IsHurwitzStable := by
  have hnn : A.IsEntrywiseNonneg := fun i ↦ isEmptyElim i
  have hM : A.IsMetzler := hnn.isMetzler
  have hschur : A.IsSchurStable :=
    (IsEntrywiseNonneg.isSchurStable_iff_exists_pos_mulVec_lt hnn).mpr
      ⟨isEmptyElim, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩
  have hhurw : A.IsHurwitzStable :=
    (IsMetzler.isHurwitzStable_iff_exists_pos_mulVec_lt_zero hM).mpr
      ⟨isEmptyElim, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩
  exact ⟨hnn, hschur, (IsEntrywiseNonneg.isSchurStable_iff_perronRoot_lt_one hnn).mp hschur,
    hM, hhurw⟩

end Witnesses

end PaperLib.Matrix
