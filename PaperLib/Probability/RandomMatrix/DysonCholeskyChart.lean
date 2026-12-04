module

public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import PaperLib.Probability.RandomMatrix.MatrixBessel
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Cholesky Coordinate Chart on Dyson Positive-Definite Hermitian Cones

Lower-triangular coordinate parameterization, Cholesky bijection onto the open positive-definite
cone, and lower-triangular Jacobian determinant for `ProbabilityTheory.DysonHermMatrix β c`
($\beta \in \{1, 2, 4\}$), proved under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.DysonUpperPair`: strictly ordered index pairs $(j, k)$ with $j < k$.
* `PaperLib.ProbabilityTheory.dysonUpperPairEquiv`: equivalence between `DysonUpperPair c` and
  `Σ j : Fin c, Finset.Ioi j`.
* `PaperLib.ProbabilityTheory.DysonCholeskyIndex`: real coordinate index set for lower-triangular
  Cholesky parameters on `DysonHermMatrix β c`.
* `PaperLib.ProbabilityTheory.dysonCholeskyDomain`: positive-diagonal half-space domain for the
  Cholesky parameterization.
* `PaperLib.ProbabilityTheory.dysonLowerCoordEquiv`: measure-preserving linear equivalence between
  `DysonHermMatrix β c` and lower-triangular real coordinates.
* `PaperLib.ProbabilityTheory.dysonCholeskyHerm`: Cholesky product $L(u) L(u)^*$ valued in
  `DysonHermMatrix β c`.
* `PaperLib.ProbabilityTheory.dysonCholeskyMap`: Cholesky map expressed in lower-triangular real
  coordinates.

## Main results

* `PaperLib.ProbabilityTheory.map_dysonLowerCoordEquiv_volume`: the inverse lower-triangular
  coordinate equivalence pushes Lebesgue measure to `dysonHermVolume β c`.
* `PaperLib.ProbabilityTheory.det_re_dysonCholeskyHerm`: real part of the determinant of the
  Cholesky product $L(u) L(u)^*$.
* `PaperLib.ProbabilityTheory.dysonCholeskyMap_inl` and
  `PaperLib.ProbabilityTheory.dysonCholeskyMap_inr_decomp`: explicit triangular coordinate formulas
  for `dysonCholeskyMap β c`.
* `PaperLib.ProbabilityTheory.trace_dysonCholeskyHerm_mul_diagBlock`: trace pairing of $L(u) L(u)^*$
  with a diagonal block matrix `dysonDiagBlock β z`.
* `PaperLib.ProbabilityTheory.dysonCholeskyMap_injOn`: injectivity of `dysonCholeskyMap β c` on
  `dysonCholeskyDomain β c`.
* `PaperLib.ProbabilityTheory.dysonCholeskyMap_image_domain`: surjectivity of the Cholesky chart
  onto the open positive-definite cone of `DysonHermMatrix β c`.
* `PaperLib.ProbabilityTheory.differentiable_dysonCholeskyMap` and
  `PaperLib.ProbabilityTheory.abs_det_fderiv_dysonCholeskyMap`: real differentiability and exact
  absolute Jacobian determinant $2^c \prod_{j=0}^{c-1} u_j^{1 + \beta(c - 1 - j)}$ of
  `dysonCholeskyMap β c` on `dysonCholeskyDomain β c`.

## References

* A. E. Ingham, *An integral which occurs in statistics*, Proc. Cambridge Philos. Soc. **29**
  (1933), 271--276.
* C. L. Siegel, *Über die analytische Theorie der quadratischen Formen*, Ann. of Math. **36**
  (1935), 527--606.
* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Oxford Mathematical Monographs,
  Clarendon Press, Oxford, 1994.
* P. J. Forrester, *Log-Gases and Random Matrices*, London Mathematical Society Monographs **34**,
  Princeton University Press, 2010.
-/

public section

noncomputable section

open Filter MeasureTheory Measure Set Topology Real Complex
open scoped BigOperators ComplexOrder ENNReal Matrix

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory
open DysonIndex
open Matrix (fromBlocks fromBlocks_multiply fromBlocks_conjTranspose fromBlocks_inj
  fromBlocks_map toBlocks₁₁ toBlocks₁₂ toBlocks₂₁ toBlocks₂₂ submatrix_apply
  conjTranspose_apply transpose_apply of_apply det_mul det_conjTranspose det_reindex_self
  reindex_apply reindex diagonal J J_squared J_transpose coe_reindexAlgEquiv
  conjTranspose_reindex transpose_reindex mulVec vecMul nonsing_inv_mul mul_nonsing_inv
  one_mulVec vecMul_one vecMul_vecMul mulVec_mulVec mulVec_neg dotProduct_mulVec star_mulVec
  conjTranspose_conjTranspose)
open Finset (sum_congr prod_congr sum_add_distrib prod_mul_distrib sum_const prod_const
  sum_subset add_sum_erase erase_subset mul_sum prod_div_distrib sum_sub_distrib
  prod_ne_zero_iff prod_pos prod_nonneg sum_const_zero sum_neg_distrib sum_div)

/-! ### Section 1: Lower-Triangular Coordinates and Volume Preservation -/

/-- Strictly ordered index pairs $(j, k) \in \{0, \dots, c - 1\}^2$ with $j < k$. -/
@[ext]
structure DysonUpperPair (c : ℕ) : Type where
  /-- Smaller index in the strictly ordered pair. -/
  fst : Fin c
  /-- Larger index in the strictly ordered pair. -/
  snd : Fin c
  /-- Strict ordering constraint `fst < snd`. -/
  lt : fst < snd

/-- Equivalence between `DysonUpperPair c` and the dependent sigma type of pairs `j < k`. -/
def dysonUpperPairEquiv (c : ℕ) : DysonUpperPair c ≃ Σ j : Fin c, Finset.Ioi j :=
  { toFun := fun p ↦ ⟨p.fst, ⟨p.snd, Finset.mem_Ioi.mpr p.lt⟩⟩
    invFun := fun p ↦ ⟨p.1, p.2.1, Finset.mem_Ioi.mp p.2.2⟩
    left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }

/-- The first projection of `dysonUpperPairEquiv c p` is `p.fst`. -/
@[simp] theorem dysonUpperPairEquiv_apply_fst (c : ℕ) (p : DysonUpperPair c) :
    (dysonUpperPairEquiv c p).1 = p.fst := by rfl

/-- Decidable equality on `DysonUpperPair c`. -/
instance instDecidableEqDysonUpperPair (c : ℕ) : DecidableEq (DysonUpperPair c) :=
  (dysonUpperPairEquiv c).decidableEq

/-- Finite type structure on `DysonUpperPair c`. -/
instance instFintypeDysonUpperPair (c : ℕ) : Fintype (DysonUpperPair c) :=
  Fintype.ofEquiv _ (dysonUpperPairEquiv c).symm

/-- Real coordinate index set for the Cholesky parameterization of `DysonHermMatrix β c`,
combining $c$ diagonal real coordinates with $\beta \binom{c}{2}$ strictly lower-triangular real
components. -/
abbrev DysonCholeskyIndex (β : DysonIndex) (c : ℕ) : Type :=
  Fin c ⊕ (DysonUpperPair c × Fin (β : ℕ))

/-- Open half-space domain of Cholesky parameters with strictly positive diagonal coordinates. -/
def dysonCholeskyDomain (β : DysonIndex) (c : ℕ) : Set (DysonCholeskyIndex β c → ℝ) :=
  Set.univ.pi fun | Sum.inl _ => Set.Ioi (0 : ℝ) | Sum.inr _ => Set.univ

/-- Definitional unfolding of `dysonCholeskyDomain`. -/
theorem dysonCholeskyDomain_eq_pi (β : DysonIndex) (c : ℕ) :
    dysonCholeskyDomain β c =
      Set.univ.pi fun | Sum.inl _ => Set.Ioi (0 : ℝ) | Sum.inr _ => Set.univ := by
  rfl

/-- Measurability of the positive-diagonal Cholesky parameter domain `dysonCholeskyDomain β c`. -/
theorem measurableSet_dysonCholeskyDomain (β : DysonIndex) (c : ℕ) :
    MeasurableSet (dysonCholeskyDomain β c) :=
  MeasurableSet.univ_pi fun idx ↦ by cases idx <;> simp [measurableSet_Ioi]

private lemma card_upperPair (c : ℕ) : Fintype.card (DysonUpperPair c) = c * (c - 1) / 2 := by
  rw [Fintype.card_congr (dysonUpperPairEquiv c), Fintype.card_sigma]; simp_rw [Fintype.card_coe]
  induction c with
  | zero => simp
  | succ c ih =>
    have hcast : ∀ j : Fin c, (Finset.Ioi j.castSucc).card = (Finset.Ioi j).card + 1 := fun j ↦ by
      rw [Fin.card_Ioi, Fin.card_Ioi, Fin.val_castSucc]; have := j.isLt; omega
    rw [Fin.sum_univ_castSucc, show (Finset.Ioi (Fin.last c)).card = 0 by simp, add_zero]
    simp_rw [hcast, sum_add_distrib, ih, sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    rw [← Nat.add_mul_div_left (c * (c - 1)) c two_pos,
      show (c + 1) * (c + 1 - 1) = c * (c - 1) + 2 * c by cases c <;> simp; ring]

private def cIdxEquiv (β : DysonIndex) (c : ℕ) :
    DysonCholeskyIndex β c ≃ Fin (β.realDimHerm c) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, card_upperPair, Fintype.card_fin,
      realDimHerm_def, mul_comm])

private def sympEquiv (c : ℕ) : Fin c ⊕ Fin c ≃ Fin (symplectic.gamma2 * c) :=
  (dysonSplitEquiv c).trans (finCongr (by rw [gamma2_symplectic]))

private def scalEquiv {β : DysonIndex} (hβ : β.gamma2 = 1) (c : ℕ) :
    Fin c ≃ Fin (β.gamma2 * c) :=
  (finCongr (by rw [hβ, one_mul])).symm

private lemma reindex_sympJ (c : ℕ) :
    reindex (sympEquiv c) (sympEquiv c) (J (Fin c) ℂ) = dysonSymplecticForm symplectic c := by
  rw [dysonSymplecticForm_symplectic, dysonSymplecticJ_def]; ext a b
  simp only [reindex_apply, submatrix_apply, sympEquiv, Equiv.symm_trans_apply]; congr 2

private lemma trace_submatrix_mul {m n : Type} [Fintype m] [Fintype n] (e : m ≃ n)
    (A B : Matrix n n ℂ) :
    Matrix.trace (A * B) = Matrix.trace (A.submatrix e e * B.submatrix e e) := by
  rw [Matrix.submatrix_mul_equiv]; exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

private lemma herm_diag_re {ι : Type} {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    ((A i i).re : ℂ) = A i i := Complex.ext rfl (Eq.symm (by
  simpa [conjTranspose_apply, Complex.star_def,
    conj_eq_iff_im] using congrFun (congrFun hA.eq i) i))

private lemma subm_herm {m n : Type} (e : m ≃ n) {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (A.submatrix e e).IsHermitian := by
  change _ᴴ = _; ext i j; simpa using congrFun (congrFun hA.eq (e i)) (e j)

private lemma orth_real {c : ℕ} (H : DysonHermMatrix orthogonal c) :
    let e := scalEquiv gamma2_orthogonal c
    (H.1.submatrix e e).IsHermitian ∧ ∀ i j, (H.1.submatrix e e i j).im = 0 := by
  intro e; have h1 := subm_herm e H.isHermitian; refine ⟨h1, fun i j ↦ ?_⟩
  have h2 : H.1 (e j) (e i) = H.1 (e i) (e j) := by
    simpa [transpose_apply] using
      congrFun (congrFun ((isDysonSelfDual_orthogonal_iff _).mp H.isDysonSelfDual) (e i)) (e j)
  have h3 : star (H.1 (e j) (e i)) = H.1 (e i) (e j) := by
    simpa [conjTranspose_apply] using congrFun (congrFun h1.eq i) j
  rw [h2, Complex.star_def, conj_eq_iff_im] at h3; exact h3

private def qBlk {c : ℕ} (Z W : Matrix (Fin c) (Fin c) ℂ) :
    Matrix (Fin c ⊕ Fin c) (Fin c ⊕ Fin c) ℂ := fromBlocks Z W (-W.map star) (Z.map star)

private lemma quat_mul_J_iff {c : ℕ} (M : Matrix (Fin c ⊕ Fin c) (Fin c ⊕ Fin c) ℂ) :
    M * J (Fin c) ℂ = J (Fin c) ℂ * M.map star ↔ M = qBlk M.toBlocks₁₁ M.toBlocks₁₂ := by
  have h1 : M * J (Fin c) ℂ =
      fromBlocks M.toBlocks₁₂ (-M.toBlocks₁₁) M.toBlocks₂₂ (-M.toBlocks₂₁) := by
    conv_lhs => rw [← M.fromBlocks_toBlocks]; simp [J, fromBlocks_multiply]
  have h2 : J (Fin c) ℂ * M.map star = fromBlocks (-M.toBlocks₂₁.map star) (-M.toBlocks₂₂.map star)
      (M.toBlocks₁₁.map star) (M.toBlocks₁₂.map star) := by
    (conv_lhs => rw [← M.fromBlocks_toBlocks, fromBlocks_map]); simp [J, fromBlocks_multiply]
  rw [h1, h2, fromBlocks_inj]; constructor
  · rintro ⟨h11, h12, _, _⟩; conv_lhs => rw [← M.fromBlocks_toBlocks]
    have h21 : M.toBlocks₂₁ = -M.toBlocks₁₂.map star := by
      have := congrArg (Matrix.map · star) h11; ext i j; exact neg_eq_iff_eq_neg.mp (by
        simpa [Matrix.map_apply] using (congrFun (congrFun this i) j).symm)
    have h22 : M.toBlocks₂₂ = M.toBlocks₁₁.map star := by
      have := congrArg (Matrix.map · star) (neg_inj.mp h12); ext i j
      simpa [Matrix.map_apply] using (congrFun (congrFun this i) j).symm
    rw [h21, h22]; rfl
  · intro hM; rw [hM]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i j; simp [qBlk])

private lemma herm_symp_iff_quat {c : ℕ} {M : Matrix (Fin c ⊕ Fin c) (Fin c ⊕ Fin c) ℂ}
    (hH : M.IsHermitian) : Mᵀ = J (Fin c) ℂ * M * (J (Fin c) ℂ)ᵀ ↔
      M * J (Fin c) ℂ = J (Fin c) ℂ * M.map star := by
  have hmap : M.map star = Mᵀ := by
    ext i j; simpa [Matrix.map_apply, transpose_apply, conjTranspose_apply] using
      congrFun (congrFun hH.eq j) i
  have hJsq := J_squared (Fin c) ℂ; rw [hmap, J_transpose, Matrix.mul_neg]; constructor
  · intro h; rw [h, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJsq]; simp
  · intro h; calc Mᵀ = -((J (Fin c) ℂ * J (Fin c) ℂ) * Mᵀ) := by rw [hJsq]; simp
      _ = -(J (Fin c) ℂ * M * J (Fin c) ℂ) := by rw [Matrix.mul_assoc, ← h, Matrix.mul_assoc]

private lemma qBlk_skew {c : ℕ} {M : Matrix (Fin c ⊕ Fin c) (Fin c ⊕ Fin c) ℂ}
    (hH : M.IsHermitian) (hqb : M = qBlk M.toBlocks₁₁ M.toBlocks₁₂) :
    M.toBlocks₁₂ᵀ = -M.toBlocks₁₂ := by
  ext i j; have h1 : star (M.toBlocks₂₁ i j) = M.toBlocks₁₂ j i := by
    simpa [toBlocks₁₂, toBlocks₂₁, conjTranspose_apply] using
      congrFun (congrFun hH.eq (Sum.inl j)) (Sum.inr i)
  have h2 : M.toBlocks₂₁ i j = -star (M.toBlocks₁₂ i j) := by
    simpa [qBlk, toBlocks₂₁] using congrFun (congrFun hqb (Sum.inr i)) (Sum.inl j)
  rw [transpose_apply, ← h1, h2]; simp

private lemma symp_blks {c : ℕ} (H : DysonHermMatrix symplectic c) :
    let M := H.1.submatrix (sympEquiv c) (sympEquiv c)
    M.IsHermitian ∧ M * J (Fin c) ℂ = J (Fin c) ℂ * M.map star ∧
      M.toBlocks₁₁.IsHermitian ∧ M.toBlocks₁₂ᵀ = -M.toBlocks₁₂ ∧
      M = qBlk M.toBlocks₁₁ M.toBlocks₁₂ := by
  intro M; have hMh := subm_herm (sympEquiv c) H.isHermitian
  have hMsd : Mᵀ = J (Fin c) ℂ * M * (J (Fin c) ℂ)ᵀ := by
    have h1 := congrArg (Matrix.reindexAlgEquiv ℂ ℂ (sympEquiv c).symm)
      ((isDysonSelfDual_symplectic_iff _).mp H.isDysonSelfDual)
    have hJM : reindex (sympEquiv c).symm (sympEquiv c).symm (dysonSymplecticForm symplectic c) =
        J (Fin c) ℂ := by rw [← reindex_sympJ c]; ext a b; simp
    simp only [map_mul, coe_reindexAlgEquiv] at h1
    rw [← transpose_reindex, hJM, show reindex (sympEquiv c).symm (sympEquiv c).symm
      (dysonSymplecticForm symplectic c)ᵀ = (J (Fin c) ℂ)ᵀ by rw [← transpose_reindex, hJM]] at h1
    simpa [M, reindex_apply] using h1
  have hMJ := (herm_symp_iff_quat hMh).mp hMsd; have hqb := (quat_mul_J_iff M).mp hMJ
  have h11 : M.toBlocks₁₁.IsHermitian := by
    change _ᴴ = _; ext i j
    simpa [M, toBlocks₁₁] using congrFun (congrFun hMh.eq (Sum.inl i)) (Sum.inl j)
  exact ⟨hMh, hMJ, h11, qBlk_skew hMh hqb, hqb⟩

private def lowLin1 (c : ℕ) :
    DysonHermMatrix orthogonal c →ₗ[ℝ] (DysonCholeskyIndex orthogonal c → ℝ) where
  toFun H := let e := scalEquiv gamma2_orthogonal c
    fun | Sum.inl i => (H.1 (e i) (e i)).re | Sum.inr (p, _) => (H.1 (e p.snd) (e p.fst)).re
  map_add' _ _ := by ext idx; cases idx <;> simp
  map_smul' _ _ := by ext idx; cases idx <;> simp

private def lowLin2 (c : ℕ) :
    DysonHermMatrix unitary c →ₗ[ℝ] (DysonCholeskyIndex unitary c → ℝ) where
  toFun H idx := let e := scalEquiv gamma2_unitary c; match idx with
    | Sum.inl i => (H.1 (e i) (e i)).re
    | Sum.inr (p, q) =>
      if q.1 = 0 then (H.1 (e p.snd) (e p.fst)).re else (H.1 (e p.snd) (e p.fst)).im
  map_add' _ _ := by ext (i | ⟨p, q⟩) <;> [simp; (dsimp only [Pi.add_apply]; split_ifs <;> simp)]
  map_smul' _ _ := by
    ext (i | ⟨p, q⟩) <;> [simp; (dsimp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp)]

private def lowLin4 (c : ℕ) :
    DysonHermMatrix symplectic c →ₗ[ℝ] (DysonCholeskyIndex symplectic c → ℝ) where
  toFun H := let M := H.1.submatrix (sympEquiv c) (sympEquiv c)
    fun | Sum.inl i => (M.toBlocks₁₁ i i).re | Sum.inr (p, q) => match q.1 with
      | 0 => (M.toBlocks₁₁ p.snd p.fst).re | 1 => (M.toBlocks₁₁ p.snd p.fst).im
      | 2 => (M.toBlocks₁₂ p.snd p.fst).re | _ => (M.toBlocks₁₂ p.snd p.fst).im
  map_add' _ _ := by
    ext (i | ⟨p, ⟨n, hn⟩⟩)
    · simp [toBlocks₁₁]
    · simp only [symplectic_val] at hn
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp [toBlocks₁₁, toBlocks₁₂]
  map_smul' _ _ := by
    ext (i | ⟨p, ⟨n, hn⟩⟩)
    · simp [toBlocks₁₁]
    · simp only [symplectic_val] at hn
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp [toBlocks₁₁, toBlocks₁₂]

private def lowLin (β : DysonIndex) (c : ℕ) :
    DysonHermMatrix β c →ₗ[ℝ] (DysonCholeskyIndex β c → ℝ) :=
  match β with | ⟨1, _⟩ => lowLin1 c | ⟨2, _⟩ => lowLin2 c | ⟨4, _⟩ => lowLin4 c

private lemma lowLin_1 (c : ℕ) : lowLin orthogonal c = lowLin1 c := rfl

private lemma lowLin_2 (c : ℕ) : lowLin unitary c = lowLin2 c := rfl

private lemma lowLin_4 (c : ℕ) : lowLin symplectic c = lowLin4 c := rfl

private lemma herm_eq_zero_of_lower {c : ℕ} {A : Matrix (Fin c) (Fin c) ℂ} (hA : A.IsHermitian)
    (hd : ∀ i, (A i i).re = 0) (hl : ∀ p : DysonUpperPair c, A p.snd p.fst = 0) : A = 0 := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji
  · simpa [conjTranspose_apply, hl ⟨i, j, hij⟩] using (congrFun (congrFun hA.eq i) j).symm
  · rw [← herm_diag_re hA i, hd i, ofReal_zero]; rfl
  · exact hl ⟨j, i, hji⟩

private lemma skew_swap {c : ℕ} {B : Matrix (Fin c) (Fin c) ℂ} (hB : Bᵀ = -B) (i j : Fin c) :
    B j i = -B i j := by simpa [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hB i) j

private lemma skew_diag {c : ℕ} {B : Matrix (Fin c) (Fin c) ℂ} (hB : Bᵀ = -B) (i : Fin c) :
    B i i = 0 := CharZero.eq_neg_self_iff.mp (skew_swap hB i i)

private lemma lowerCoordLin_injective (β : DysonIndex) (c : ℕ) :
    Function.Injective (lowLin β c) := by
  rw [injective_iff_map_eq_zero]; intro H hH; rcases β.eq_cases with rfl | rfl | rfl
  · rw [lowLin_1] at hH; let e := scalEquiv gamma2_orthogonal c; obtain ⟨hAh, hAr⟩ := orth_real H
    have hA0 : H.1.submatrix e e = 0 := herm_eq_zero_of_lower hAh
      (fun i ↦ by simpa [lowLin1, e] using congrFun hH (Sum.inl i)) (fun p ↦ Complex.ext
        (by simpa [lowLin1, e] using congrFun hH (Sum.inr (p, ⟨0, by decide⟩))) (hAr p.snd p.fst))
    ext i j; simpa using congrFun (congrFun hA0 (e.symm i)) (e.symm j)
  · rw [lowLin_2] at hH; let e := scalEquiv gamma2_unitary c
    have hA0 : H.1.submatrix e e = 0 := herm_eq_zero_of_lower (subm_herm e H.isHermitian)
      (fun i ↦ by simpa [lowLin2, e] using congrFun hH (Sum.inl i)) (fun p ↦ Complex.ext
        (by simpa [lowLin2, e] using congrFun hH (Sum.inr (p, ⟨0, by decide⟩)))
        (by simpa [lowLin2, e] using congrFun hH (Sum.inr (p, ⟨1, by decide⟩))))
    ext i j; simpa using congrFun (congrFun hA0 (e.symm i)) (e.symm j)
  · rw [lowLin_4] at hH; let M := H.1.submatrix (sympEquiv c) (sympEquiv c)
    obtain ⟨_, _, hA, hB, hqb⟩ := symp_blks H
    have hA0 : M.toBlocks₁₁ = 0 := herm_eq_zero_of_lower hA
      (fun i ↦ by simpa [lowLin4, M] using congrFun hH (Sum.inl i)) (fun p ↦ Complex.ext
        (by simpa [lowLin4, M] using congrFun hH (Sum.inr (p, ⟨0, by decide⟩)))
        (by simpa [lowLin4, M] using congrFun hH (Sum.inr (p, ⟨1, by decide⟩))))
    have hB0 : M.toBlocks₁₂ = 0 := by
      ext i j; rcases lt_trichotomy i j with hij | rfl | hji
      · have hl : M.toBlocks₁₂ j i = 0 := Complex.ext
          (by simpa [lowLin4, M] using congrFun hH (Sum.inr (⟨i, j, hij⟩, ⟨2, by decide⟩)))
          (by simpa [lowLin4, M] using congrFun hH (Sum.inr (⟨i, j, hij⟩, ⟨3, by decide⟩)))
        exact neg_eq_zero.mp ((skew_swap hB i j).symm.trans hl)
      · exact skew_diag hB i
      · exact Complex.ext
          (by simpa [lowLin4, M] using congrFun hH (Sum.inr (⟨j, i, hji⟩, ⟨2, by decide⟩)))
          (by simpa [lowLin4, M] using congrFun hH (Sum.inr (⟨j, i, hji⟩, ⟨3, by decide⟩)))
    have hM0 : M = 0 := by
      rw [show M = qBlk M.toBlocks₁₁ M.toBlocks₁₂ from hqb, hA0, hB0]
      ext (a | a) (b | b) <;> simp [qBlk]
    ext i j
    simpa [M] using congrFun (congrFun hM0 ((sympEquiv c).symm i)) ((sympEquiv c).symm j)

/-- Real linear equivalence identifying `DysonHermMatrix β c` with its lower-triangular real
coordinate space `DysonCholeskyIndex β c → ℝ`. -/
def dysonLowerCoordEquiv (β : DysonIndex) (c : ℕ) :
    DysonHermMatrix β c ≃ₗ[ℝ] (DysonCholeskyIndex β c → ℝ) :=
  let piE := LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) (cIdxEquiv β c)
  have hFsurj : Function.Surjective (piE.toLinearMap.comp ((lowLin β c).comp
      (DysonHermMatrix.coordEquiv β c).symm.toLinearMap)) :=
    LinearMap.injective_iff_surjective.mp (piE.injective.comp
      ((lowerCoordLin_injective β c).comp (DysonHermMatrix.coordEquiv β c).symm.injective))
  LinearEquiv.ofBijective (lowLin β c) ⟨lowerCoordLin_injective β c, fun y ↦ by
    obtain ⟨x, hx⟩ := hFsurj (piE y)
    exact ⟨(DysonHermMatrix.coordEquiv β c).symm x, piE.injective hx⟩⟩

private def cholWt (β : DysonIndex) (c : ℕ) (idx : DysonCholeskyIndex β c) : ℝ :=
  match idx with | Sum.inl _ => (β.gamma2 : ℝ) | Sum.inr _ => 2 * (β.gamma2 : ℝ)

private lemma sum_fin_mul_split {c : ℕ} (f : Fin c → Fin c → ℂ) :
    (∑ i : Fin c, ∑ j : Fin c, f i j) =
      (∑ i : Fin c, f i i) + ∑ p : DysonUpperPair c, (f p.fst p.snd + f p.snd p.fst) := by
  rw [show (∑ i : Fin c, ∑ j : Fin c, f i j) = ∑ i : Fin c, ∑ j : Fin c,
      ((if i = j then f i j else 0) + (if i < j then f i j else 0) +
        (if j < i then f i j else 0)) from sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
      rcases lt_trichotomy i j with h | h | h <;> simp [h, ne_of_lt, ne_of_gt, not_lt_of_gt]]
  simp only [sum_add_distrib]
  have hd : (∑ i : Fin c, ∑ j : Fin c, if i = j then f i j else 0) = ∑ i : Fin c, f i i :=
    sum_congr rfl fun i _ ↦ by rw [Finset.sum_ite_eq Finset.univ i (f i)]; simp
  have hlt : ∀ g : Fin c → Fin c → ℂ, (∑ i : Fin c, ∑ j : Fin c, if i < j then g i j else 0) =
      ∑ p : DysonUpperPair c, g p.fst p.snd := fun g ↦ by
    rw [Fintype.sum_equiv (dysonUpperPairEquiv c) _ (fun q ↦ g q.1 q.2.1) (fun ⟨_, _, _⟩ ↦ rfl),
      Fintype.sum_sigma]
    exact sum_congr rfl fun i _ ↦ by
      dsimp only; rw [Finset.sum_coe_sort (Finset.Ioi i), ← Finset.sum_filter]; congr 1; ext j; simp
  rw [hd, hlt f, Finset.sum_comm, hlt (fun j i ↦ f i j), add_assoc, ← sum_add_distrib]

private lemma trace_herm_mul_herm {c : ℕ} {A₁ A₂ : Matrix (Fin c) (Fin c) ℂ}
    (h₁ : A₁.IsHermitian) (h₂ : A₂.IsHermitian) : Matrix.trace (A₁ * A₂) =
      ∑ i : Fin c, (((A₁ i i).re * (A₂ i i).re : ℝ) : ℂ) + ∑ p : DysonUpperPair c,
        ((2 * ((A₁ p.snd p.fst).re * (A₂ p.snd p.fst).re +
          (A₁ p.snd p.fst).im * (A₂ p.snd p.fst).im) : ℝ) : ℂ) := by
  rw [Matrix.trace]; simp only [Matrix.diag, Matrix.mul_apply]
  rw [sum_fin_mul_split fun i j ↦ A₁ i j * A₂ j i]; congr 1
  · exact sum_congr rfl fun i _ ↦ by rw [ofReal_mul, herm_diag_re h₁ i, herm_diag_re h₂ i]
  · refine sum_congr rfl fun p _ ↦ ?_
    have ha1 : A₁ p.fst p.snd = star (A₁ p.snd p.fst) := by
      simpa [conjTranspose_apply] using (congrFun (congrFun h₁.eq p.fst) p.snd).symm
    have ha2 : A₂ p.fst p.snd = star (A₂ p.snd p.fst) := by
      simpa [conjTranspose_apply] using (congrFun (congrFun h₂.eq p.fst) p.snd).symm
    rw [ha1, ha2]; apply Complex.ext <;> simp <;> ring

private lemma tr_mul_cholCoord (β : DysonIndex) (c : ℕ) (H₁ H₂ : DysonHermMatrix β c) :
    Matrix.trace (H₁.1 * H₂.1) = ∑ idx : DysonCholeskyIndex β c,
      ((cholWt β c idx * dysonLowerCoordEquiv β c H₁ idx *
        dysonLowerCoordEquiv β c H₂ idx : ℝ) : ℂ) := by
  rcases β.eq_cases with rfl | rfl | rfl
  · let e := scalEquiv gamma2_orthogonal c
    obtain ⟨h1h, h1r⟩ := orth_real H₁; obtain ⟨h2h, h2r⟩ := orth_real H₂
    rw [trace_submatrix_mul e, trace_herm_mul_herm h1h h2h, Fintype.sum_sum_type,
      Fintype.sum_prod_type]; congr 1
    · exact sum_congr rfl fun i _ ↦ by simp [cholWt, dysonLowerCoordEquiv, lowLin_1, lowLin1]
    · refine sum_congr rfl fun p _ ↦ ?_; change _ = ∑ q : Fin 1, _; rw [Fin.sum_univ_one]
      have h1 := h1r p.snd p.fst; have h2 := h2r p.snd p.fst; simp only [submatrix_apply] at h1 h2
      simp [cholWt, dysonLowerCoordEquiv, lowLin_1, lowLin1, h1, h2]; ring
  · let e := scalEquiv gamma2_unitary c
    rw [trace_submatrix_mul e, trace_herm_mul_herm (subm_herm e H₁.isHermitian)
      (subm_herm e H₂.isHermitian), Fintype.sum_sum_type, Fintype.sum_prod_type]; congr 1
    · exact sum_congr rfl fun i _ ↦ by simp [cholWt, dysonLowerCoordEquiv, lowLin_2, lowLin2, e]
    · refine sum_congr rfl fun p _ ↦ ?_; change _ = ∑ q : Fin 2, _; rw [Fin.sum_univ_two]
      simp [cholWt, dysonLowerCoordEquiv, lowLin_2, lowLin2, e]; ring
  · let M₁ := H₁.1.submatrix (sympEquiv c) (sympEquiv c)
    let M₂ := H₂.1.submatrix (sympEquiv c) (sympEquiv c)
    obtain ⟨_, _, hA₁, hB₁, hqb₁⟩ := symp_blks H₁; obtain ⟨_, _, hA₂, hB₂, hqb₂⟩ := symp_blks H₂
    change M₁.toBlocks₁₂ᵀ = -M₁.toBlocks₁₂ at hB₁; change M₂.toBlocks₁₂ᵀ = -M₂.toBlocks₁₂ at hB₂
    have hskew : -(Matrix.trace (M₁.toBlocks₁₂ * M₂.toBlocks₁₂.map star) +
        Matrix.trace (M₁.toBlocks₁₂.map star * M₂.toBlocks₁₂)) = ∑ p : DysonUpperPair c,
        ((4 * ((M₁.toBlocks₁₂ p.snd p.fst).re * (M₂.toBlocks₁₂ p.snd p.fst).re +
          (M₁.toBlocks₁₂ p.snd p.fst).im * (M₂.toBlocks₁₂ p.snd p.fst).im) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
      rw [sum_fin_mul_split fun i j ↦ M₁.toBlocks₁₂ i j * star (M₂.toBlocks₁₂ j i),
        sum_fin_mul_split fun i j ↦ star (M₁.toBlocks₁₂ i j) * M₂.toBlocks₁₂ j i]
      simp only [skew_diag hB₁, skew_diag hB₂, zero_mul, star_zero, sum_const_zero, zero_add,
        ← sum_add_distrib, ← sum_neg_distrib]
      exact sum_congr rfl fun p _ ↦ by
        rw [skew_swap hB₁ p.snd p.fst,
          skew_swap hB₂ p.snd p.fst]; apply Complex.ext <;> simp <;> ring
    have hm4 : Matrix.trace (H₁.1 * H₂.1) = 2 * Matrix.trace (M₁.toBlocks₁₁ * M₂.toBlocks₁₁) -
        (Matrix.trace (M₁.toBlocks₁₂ * M₂.toBlocks₁₂.map star) +
          Matrix.trace (M₁.toBlocks₁₂.map star * M₂.toBlocks₁₂)) := by
      have hAt : ∀ {A : Matrix (Fin c) (Fin c) ℂ}, A.IsHermitian → A.map star = Aᵀ := fun hA ↦ by
        ext i j; simpa [Matrix.map_apply, transpose_apply, conjTranspose_apply] using
          congrFun (congrFun hA.eq j) i
      rw [trace_submatrix_mul (sympEquiv c)]; change Matrix.trace (M₁ * M₂) = _
      conv_lhs => rw [show M₁ = qBlk M₁.toBlocks₁₁ M₁.toBlocks₁₂ from hqb₁,
        show M₂ = qBlk M₂.toBlocks₁₁ M₂.toBlocks₁₂ from hqb₂, qBlk, qBlk,
        fromBlocks_multiply, hAt hA₁, hAt hA₂]
      rw [show ∀ P Q R S : Matrix (Fin c) (Fin c) ℂ,
          Matrix.trace (fromBlocks P Q R S) = Matrix.trace P + Matrix.trace S from
        fun _ _ _ _ ↦ Fintype.sum_sum_type _, Matrix.trace_add, Matrix.trace_add, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_neg, ← Matrix.transpose_mul,
        Matrix.trace_transpose, Matrix.trace_mul_comm M₂.toBlocks₁₁ M₁.toBlocks₁₁]; ring
    rw [hm4, sub_eq_add_neg, trace_herm_mul_herm hA₁ hA₂, hskew, mul_add, mul_sum, mul_sum,
      add_assoc, ← sum_add_distrib, Fintype.sum_sum_type, Fintype.sum_prod_type]; congr 1
    · exact sum_congr rfl fun i _ ↦ by simp [cholWt, dysonLowerCoordEquiv, lowLin_4, lowLin4]; ring
    · refine sum_congr rfl fun p _ ↦ ?_; change _ = ∑ q : Fin 4, _; rw [Fin.sum_univ_four]
      simp [cholWt, dysonLowerCoordEquiv, lowLin_4, lowLin4, M₁, M₂]; ring

/-- Pushing Lebesgue measure on `DysonCholeskyIndex β c → ℝ` forward along the inverse of
`dysonLowerCoordEquiv β c` recovers the canonical Dyson Hermitian volume measure. -/
theorem map_dysonLowerCoordEquiv_volume (β : DysonIndex) (c : ℕ) :
    Measure.map (dysonLowerCoordEquiv β c).symm volume = dysonHermVolume β c := by
  let e := cIdxEquiv β c; let piE := LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) e
  let T := (DysonHermMatrix.coordEquiv β c).symm.trans ((dysonLowerCoordEquiv β c).trans piE)
  let b := Pi.basisFun ℝ (Fin (β.realDimHerm c)); let M := LinearMap.toMatrix b b T.toLinearMap
  let w₁ := dysonHermTraceWeight β c; let w₂ := fun i ↦ cholWt β c (e.symm i)
  have hgram : Mᵀ * diagonal w₂ * M = diagonal w₁ := by
    ext i j; let x : Fin _ → ℝ := Pi.single i 1; let y : Fin _ → ℝ := Pi.single j 1
    let H₁ := (DysonHermMatrix.coordEquiv β c).symm x
    let H₂ := (DysonHermMatrix.coordEquiv β c).symm y
    have hre : (∑ k, w₁ k * x k * y k) = ∑ idx,
        cholWt β c idx * dysonLowerCoordEquiv β c H₁ idx * dysonLowerCoordEquiv β c H₂ idx := by
      simpa [H₁, H₂, w₁, ofReal_re] using congrArg Complex.re
        ((DysonHermMatrix.trace_mul_eq_sum_coordEquiv β c H₁ H₂).symm.trans
          (tr_mul_cholCoord β c H₁ H₂))
    have hlhs : (∑ k, w₁ k * x k * y k) = diagonal w₁ i j := by
      simp only [x, y, Matrix.diagonal_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    have hTcol : ∀ (i₀ k : Fin (β.realDimHerm c)),
        dysonLowerCoordEquiv β c ((DysonHermMatrix.coordEquiv β c).symm (Pi.single i₀ 1))
            (e.symm k) = M k i₀ := fun i₀ k ↦ by
      rw [← show T (Pi.single i₀ 1) k = dysonLowerCoordEquiv β c
          ((DysonHermMatrix.coordEquiv β c).symm (Pi.single i₀ 1)) (e.symm k) by
        simp [T, piE, LinearEquiv.piCongrLeft],
        ← show (M *ᵥ Pi.single i₀ 1) k = T (Pi.single i₀ 1) k by simp [M, b]]
      simp [mulVec, dotProduct, Pi.single_apply]
    have hrhs : (∑ idx, cholWt β c idx * dysonLowerCoordEquiv β c H₁ idx *
        dysonLowerCoordEquiv β c H₂ idx) = (Mᵀ * diagonal w₂ * M) i j := by
      rw [← Equiv.sum_comp e.symm]
      simp_rw [show ∀ k, dysonLowerCoordEquiv β c H₁ (e.symm k) = M k i from fun k ↦ hTcol i k,
        show ∀ k, dysonLowerCoordEquiv β c H₂ (e.symm k) = M k j from fun k ↦ hTcol j k]
      rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, transpose_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact sum_congr rfl fun k _ ↦ by dsimp [w₂]; ring
    exact hrhs.symm.trans (hre.symm.trans hlhs)
  have hdet_T : |LinearMap.det T.toLinearMap| = 1 := by
    have hdet := congrArg Matrix.det hgram
    rw [det_mul, det_mul, Matrix.det_transpose, Matrix.det_diagonal, Matrix.det_diagonal] at hdet
    have hw₁ : ∏ i, w₁ i =
        (β.gamma2 : ℝ) ^ c * (2 * (β.gamma2 : ℝ)) ^ ((β : ℕ) * (c * (c - 1) / 2)) := by
      have hdiv := prod_dysonHermTraceWeight_div_two_pi β c
      have hpi : (2 * Real.pi) ^ (β.realDimHerm c) ≠ 0 := pow_ne_zero _ (by positivity)
      rw [show (∏ i : Fin (β.realDimHerm c), w₁ i / (2 * Real.pi)) =
        (∏ i, w₁ i) / (2 * Real.pi) ^ (β.realDimHerm c) by
        rw [prod_div_distrib, prod_const, Finset.card_univ, Fintype.card_fin],
          div_eq_iff hpi] at hdiv
      rw [hdiv, realDimHerm_def, pow_add, div_pow, div_pow, mul_pow (2 : ℝ) Real.pi]
      field_simp [pi_ne_zero]; rw [mul_pow]; ring
    have hw₂ : ∏ i, w₂ i =
        (β.gamma2 : ℝ) ^ c * (2 * (β.gamma2 : ℝ)) ^ ((β : ℕ) * (c * (c - 1) / 2)) := by
      change ∏ i, cholWt β c (e.symm i) = _
      rw [Equiv.prod_comp e.symm, Fintype.prod_sum_type, Fintype.prod_prod_type]
      simp only [cholWt, prod_const, Finset.card_univ, Fintype.card_fin, card_upperPair, ← pow_mul]
    have hg2 : (0 : ℝ) < β.gamma2 := Nat.cast_pos.mpr β.gamma2_pos
    have hw_pos : 0 < (β.gamma2 : ℝ) ^ c * (2 * (β.gamma2 : ℝ)) ^ ((β : ℕ) * (c * (c - 1) / 2)) :=
      by positivity
    rw [hw₁, hw₂] at hdet; rw [← LinearMap.det_toMatrix b]; change |M.det| = 1
    have hsq : |M.det| ^ 2 = 1 := by rw [sq_abs, sq]; nlinarith
    nlinarith [abs_nonneg M.det]
  have hmapT : Measure.map T volume = volume := by
    have hne : LinearMap.det T.toLinearMap ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at hdet_T; norm_num at hdet_T
    simpa [hdet_T] using Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := T.toLinearMap) hne
  have hmapPiE : Measure.map piE.symm volume = volume := by
    simpa [show (MeasurableEquiv.piCongrLeft (fun _ : DysonCholeskyIndex β c ↦ ℝ) e.symm : _ → _) =
      piE.symm from funext fun f ↦ funext fun idx ↦ by
      simp [piE, MeasurableEquiv.piCongrLeft, LinearEquiv.piCongrLeft, Equiv.piCongrLeft]] using
      (volume_measurePreserving_piCongrLeft (fun _ : DysonCholeskyIndex β c ↦ ℝ) e.symm).map_eq
  rw [dysonHermVolume_def]
  have hm1 : Measurable ((dysonLowerCoordEquiv β c).symm : _ → _) :=
    (dysonLowerCoordEquiv β c).symm.continuous_of_finiteDimensional.measurable
  have hm2 : Measurable (piE.symm : _ → _) := piE.symm.continuous_of_finiteDimensional.measurable
  have hmT : Measurable (T : _ → _) := T.continuous_of_finiteDimensional.measurable
  rw [show ((DysonHermMatrix.coordEquiv β c).symm : _ → _) =
      (((dysonLowerCoordEquiv β c).symm : _ → _) ∘ (piE.symm : _ → _)) ∘ (T : _ → _) by
        ext x; simp [T],
    ← Measure.map_map (hm1.comp hm2) hmT, hmapT, ← Measure.map_map hm1 hm2, hmapPiE]

/-! ### Section 2: Cholesky Lower-Triangular Parameterization, Determinant, and Trace -/

private def mkL {c : ℕ} (d : Fin c → ℝ) (l : DysonUpperPair c → ℂ) : Matrix (Fin c) (Fin c) ℂ :=
  Matrix.of fun i j ↦ if i = j then (d i : ℂ) else if h2 : j < i then l ⟨j, i, h2⟩ else 0

private def mkSL {c : ℕ} (l : DysonUpperPair c → ℂ) : Matrix (Fin c) (Fin c) ℂ :=
  Matrix.of fun i j ↦ if h : j < i then l ⟨j, i, h⟩ else 0

private abbrev uDiag {β : DysonIndex} {c : ℕ} (u : DysonCholeskyIndex β c → ℝ) : Fin c → ℝ :=
  fun i ↦ u (Sum.inl i)

private abbrev uReal {c : ℕ} (u : DysonCholeskyIndex orthogonal c → ℝ)
    (p : DysonUpperPair c) : ℂ :=
  (u (Sum.inr (p, ⟨0, by decide⟩)) : ℂ)

private abbrev uC {β : DysonIndex} {c : ℕ} (q₁ q₂ : Fin (β : ℕ))
    (u : DysonCholeskyIndex β c → ℝ) (p : DysonUpperPair c) : ℂ :=
  ⟨u (Sum.inr (p, q₁)), u (Sum.inr (p, q₂))⟩

private abbrev DepBefore {β : DysonIndex} {c : ℕ} (j : Fin c)
    (u v : DysonCholeskyIndex β c → ℝ) : Prop :=
  ∀ (m r : Fin c) (hmr : m < r) (q' : Fin (β : ℕ)),
    m < j → u (Sum.inr (⟨m, r, hmr⟩, q')) = v (Sum.inr (⟨m, r, hmr⟩, q'))

private lemma det_mkLower {c : ℕ} (d : Fin c → ℝ) (l : DysonUpperPair c → ℂ) :
    (mkL d l).det = ∏ i : Fin c, (d i : ℂ) := by
  have htri : (mkL d l).BlockTriangular OrderDual.toDual := fun i j hij ↦ by
    have hlt : i < j := hij; simp [mkL, ne_of_lt hlt, not_lt_of_gt hlt]
  rw [htri.det_eq_prod_diag OrderDual.toDual.injective]
  exact prod_congr rfl fun i _ ↦ by simp [mkL]

private lemma qBlk_ct {c : ℕ} (Z W : Matrix (Fin c) (Fin c) ℂ) :
    qBlk Z W * (qBlk Z W)ᴴ = qBlk (Z * Zᴴ + W * Wᴴ) (W * Zᵀ - Z * Wᵀ) := by
  have hct : (qBlk Z W)ᴴ = qBlk Zᴴ (-Wᵀ) := by
    simp only [qBlk, fromBlocks_conjTranspose]; congr 1 <;> (ext i j; simp)
  rw [hct]; simp only [qBlk, fromBlocks_multiply]; congr 1
  · rw [show (-Wᵀ).map star = -Wᴴ by ext i j; simp]; ext i j; simp [Matrix.mul_apply]
  · rw [show Zᴴ.map star = Zᵀ by ext i j; simp]
    ext i j; simp [Matrix.mul_apply, sub_eq_add_neg, add_comm]
  · ext i j; simp [Matrix.mul_apply, sub_eq_add_neg, add_comm]
  · ext i j; simp [Matrix.mul_apply, add_comm]

private lemma det_quatBlock_mkLower {c : ℕ} (d : Fin c → ℝ) (z w : DysonUpperPair c → ℂ) :
    (qBlk (mkL d z) (mkSL w)).det = ∏ i : Fin c, (d i : ℂ) ^ 2 := by
  let idx : Fin c ⊕ Fin c → ℕ := fun | Sum.inl i => 2 * i.1 | Sum.inr i => 2 * i.1 + 1
  have hidx_inj : Function.Injective idx := by
    rintro (i | i) (j | j) h <;> simp only [idx] at h <;>
      first | exact congrArg Sum.inl (Fin.ext (by omega))
            | exact congrArg Sum.inr (Fin.ext (by omega)) | omega
  have htri : (qBlk (mkL d z) (mkSL w)).BlockTriangular (fun x ↦ OrderDual.toDual (idx x)) := by
    rintro (i | i) (j | j) hab
    · have hij : i < j := Fin.lt_def.mpr (by change 2 * i.1 < 2 * j.1 at hab; omega)
      simp [qBlk, mkL, ne_of_lt hij, not_lt_of_gt hij]
    · simp [qBlk, mkSL, show ¬j < i from fun h ↦ by
        have := Fin.lt_def.mp h; change 2 * i.1 < 2 * j.1 + 1 at hab; omega]
    · simp [qBlk, mkSL, show ¬j < i from fun h ↦ by
        have := Fin.lt_def.mp h; change 2 * i.1 + 1 < 2 * j.1 at hab; omega]
    · have hij : i < j := Fin.lt_def.mpr (by change 2 * i.1 + 1 < 2 * j.1 + 1 at hab; omega)
      simp [qBlk, mkL, ne_of_lt hij, not_lt_of_gt hij]
  rw [htri.det_eq_prod_diag (OrderDual.toDual.injective.comp hidx_inj), Fintype.prod_sum_type,
    ← prod_mul_distrib]; exact prod_congr rfl fun i _ ↦ by simp [qBlk, mkL, sq]

private def cholMat1 (c : ℕ) (u : DysonCholeskyIndex orthogonal c → ℝ) :
    Matrix (Fin (orthogonal.gamma2 * c)) (Fin (orthogonal.gamma2 * c)) ℂ :=
  reindex (scalEquiv gamma2_orthogonal c) (scalEquiv gamma2_orthogonal c) (mkL (uDiag u) (uReal u))

private def cholMat2 (c : ℕ) (u : DysonCholeskyIndex unitary c → ℝ) :
    Matrix (Fin (unitary.gamma2 * c)) (Fin (unitary.gamma2 * c)) ℂ :=
  reindex (scalEquiv gamma2_unitary c) (scalEquiv gamma2_unitary c)
    (mkL (uDiag u) (uC ⟨0, by decide⟩ ⟨1, by decide⟩ u))

private def cholMat4 (c : ℕ) (u : DysonCholeskyIndex symplectic c → ℝ) :
    Matrix (Fin (symplectic.gamma2 * c)) (Fin (symplectic.gamma2 * c)) ℂ :=
  reindex (sympEquiv c) (sympEquiv c) (qBlk (mkL (uDiag u) (uC ⟨0, by decide⟩ ⟨1, by decide⟩ u))
    (mkSL (uC ⟨2, by decide⟩ ⟨3, by decide⟩ u)))

private def cholMat (β : DysonIndex) (c : ℕ) (u : DysonCholeskyIndex β c → ℝ) :
    Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ :=
  match β with | ⟨1, _⟩ => cholMat1 c u | ⟨2, _⟩ => cholMat2 c u | ⟨4, _⟩ => cholMat4 c u

private lemma cholMat_1 (c : ℕ) (u : DysonCholeskyIndex orthogonal c → ℝ) :
    cholMat orthogonal c u = cholMat1 c u := rfl

private lemma cholMat_2 (c : ℕ) (u : DysonCholeskyIndex unitary c → ℝ) :
    cholMat unitary c u = cholMat2 c u := rfl

private lemma cholMat_4 (c : ℕ) (u : DysonCholeskyIndex symplectic c → ℝ) :
    cholMat symplectic c u = cholMat4 c u := rfl

private lemma det_choleskyMatrix (β : DysonIndex) (c : ℕ) (u : DysonCholeskyIndex β c → ℝ) :
    (cholMat β c u).det = ∏ k : Fin c, (u (Sum.inl k) : ℂ) ^ β.gamma2 := by
  rcases β.eq_cases with rfl | rfl | rfl
  · rw [cholMat_1, cholMat1, det_reindex_self, det_mkLower]; simp
  · rw [cholMat_2, cholMat2, det_reindex_self, det_mkLower]; simp
  · rw [cholMat_4, cholMat4, det_reindex_self, det_quatBlock_mkLower]; simp

private lemma choleskyMatrix_mul_conjTranspose_mem (β : DysonIndex) (c : ℕ)
    (u : DysonCholeskyIndex β c → ℝ) :
    cholMat β c u * (cholMat β c u)ᴴ ∈ dysonHermSubmodule β c := by
  rw [mem_dysonHermSubmodule_iff]; refine ⟨Matrix.isHermitian_mul_conjTranspose_self _, ?_⟩
  rcases β.eq_cases with rfl | rfl | rfl
  · rw [cholMat_1, cholMat1]; let e := scalEquiv gamma2_orthogonal c
    let L := mkL (uDiag u) (uReal u); have hLh : Lᴴ = Lᵀ := by
      ext i j; simp only [L, conjTranspose_apply, transpose_apply, mkL,
        of_apply]; split_ifs <;> simp
    rw [isDysonSelfDual_orthogonal_iff, conjTranspose_reindex, ← coe_reindexAlgEquiv ℂ ℂ e,
      ← map_mul, coe_reindexAlgEquiv, transpose_reindex, hLh, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · exact isDysonSelfDual_unitary _
  · rw [cholMat_4, cholMat4]; let Z := mkL (uDiag u) (uC ⟨0, by decide⟩ ⟨1, by decide⟩ u)
    let W := mkSL (uC ⟨2, by decide⟩ ⟨3, by decide⟩ u); let M := qBlk Z W * (qBlk Z W)ᴴ
    have hMsd : Mᵀ = J (Fin c) ℂ * M * (J (Fin c) ℂ)ᵀ :=
      (herm_symp_iff_quat (Matrix.isHermitian_mul_conjTranspose_self _)).mpr
        ((quat_mul_J_iff M).mpr (by
          rw [show M = qBlk (Z * Zᴴ + W * Wᴴ) (W * Zᵀ - Z * Wᵀ) from qBlk_ct Z W]; rfl))
    rw [isDysonSelfDual_symplectic_iff, conjTranspose_reindex,
      ← coe_reindexAlgEquiv ℂ ℂ (sympEquiv c), ← map_mul, coe_reindexAlgEquiv]
    change (reindex (sympEquiv c) (sympEquiv c) M)ᵀ = _
    rw [transpose_reindex, hMsd, ← reindex_sympJ c, ← coe_reindexAlgEquiv ℂ ℂ (sympEquiv c),
      map_mul, map_mul, coe_reindexAlgEquiv, transpose_reindex]

/-- Cholesky product $L(u) L(u)^*$ valued in `DysonHermMatrix β c` for lower-triangular real
parameters `u : DysonCholeskyIndex β c → ℝ`. -/
def dysonCholeskyHerm (β : DysonIndex) (c : ℕ) (u : DysonCholeskyIndex β c → ℝ) :
    DysonHermMatrix β c :=
  ⟨cholMat β c u * (cholMat β c u)ᴴ, choleskyMatrix_mul_conjTranspose_mem β c u⟩

/-- Cholesky map expressed in lower-triangular real coordinates via `dysonLowerCoordEquiv β c`. -/
def dysonCholeskyMap (β : DysonIndex) (c : ℕ) (u : DysonCholeskyIndex β c → ℝ) :
    DysonCholeskyIndex β c → ℝ :=
  dysonLowerCoordEquiv β c (dysonCholeskyHerm β c u)

/-- Recovering `dysonCholeskyHerm β c u` from `dysonCholeskyMap β c u` via
`(dysonLowerCoordEquiv β c).symm`. -/
@[simp]
theorem dysonLowerCoordEquiv_symm_dysonCholeskyMap (β : DysonIndex) (c : ℕ)
    (u : DysonCholeskyIndex β c → ℝ) :
    (dysonLowerCoordEquiv β c).symm (dysonCholeskyMap β c u) = dysonCholeskyHerm β c u :=
  (dysonLowerCoordEquiv β c).symm_apply_apply _

/-- Real part of the determinant of the Cholesky product `dysonCholeskyHerm β c u`. -/
theorem det_re_dysonCholeskyHerm (β : DysonIndex) (c : ℕ) (u : DysonCholeskyIndex β c → ℝ) :
    ((dysonCholeskyHerm β c u).1.det).re = ∏ k : Fin c, u (Sum.inl k) ^ (2 * β.gamma2) := by
  have hdet : (dysonCholeskyHerm β c u).1.det =
      ∏ k : Fin c, (u (Sum.inl k) : ℂ) ^ (2 * β.gamma2) := by
    change (cholMat β c u * (cholMat β c u)ᴴ).det = _
    rw [det_mul, det_conjTranspose, det_choleskyMatrix, star_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun k _ ↦ by
      rw [star_pow, Complex.star_def, conj_ofReal, ← pow_add, two_mul]
  rw [hdet, show (∏ k : Fin c, (u (Sum.inl k) : ℂ) ^ (2 * β.gamma2)) =
      ((∏ k : Fin c, u (Sum.inl k) ^ (2 * β.gamma2) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]

private lemma mkL_diag {c : ℕ} (d : Fin c → ℝ) (l : DysonUpperPair c → ℂ) (r : Fin c) :
    ((mkL d l * (mkL d l)ᴴ) r r).re = d r ^ 2 +
      ∑ m : Fin c, if h : m < r then ((l ⟨m, r, h⟩).re ^ 2 + (l ⟨m, r, h⟩).im ^ 2) else 0 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, mkL, of_apply, re_sum]
  rw [← add_sum_erase _ _ (Finset.mem_univ r)]; congr 1
  · simp [sq]
  refine (sum_congr rfl fun m hm ↦ ?_).trans (sum_subset (erase_subset r Finset.univ)
    fun m _ hm ↦ by simp [show m = r by simpa using hm])
  have hne : r ≠ m := (Finset.ne_of_mem_erase hm).symm
  by_cases hlt : m < r <;> simp [hne, hlt, mul_re, sq]

private lemma mkSL_diag {c : ℕ} (l : DysonUpperPair c → ℂ) (r : Fin c) :
    ((mkSL l * (mkSL l)ᴴ) r r).re =
      ∑ m : Fin c, if h : m < r then ((l ⟨m, r, h⟩).re ^ 2 + (l ⟨m, r, h⟩).im ^ 2) else 0 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, mkSL, of_apply, re_sum]
  exact sum_congr rfl fun m _ ↦ by by_cases hlt : m < r <;> simp [hlt, mul_re, sq]

private lemma reindex_ct_subm {m n : Type} [Fintype m] [Fintype n]
    (e : m ≃ n) (L : Matrix m m ℂ) : (reindex e e L * (reindex e e L)ᴴ).submatrix e e = L * Lᴴ := by
  classical
  rw [conjTranspose_reindex, ← coe_reindexAlgEquiv ℂ ℂ e, ← map_mul, coe_reindexAlgEquiv]
  ext i j; simp

private lemma choleskyHerm_submatrix_1 {c : ℕ} (u : DysonCholeskyIndex orthogonal c → ℝ) :
    let e := scalEquiv gamma2_orthogonal c
    (dysonCholeskyHerm orthogonal c u).1.submatrix e e =
      mkL (uDiag u) (uReal u) * (mkL (uDiag u) (uReal u))ᴴ := reindex_ct_subm _ _

private lemma choleskyHerm_submatrix_2 {c : ℕ} (u : DysonCholeskyIndex unitary c → ℝ) :
    let e := scalEquiv gamma2_unitary c; let z := uC ⟨0, by decide⟩ ⟨1, by decide⟩ u
    (dysonCholeskyHerm unitary c u).1.submatrix e e = mkL (uDiag u) z * (mkL (uDiag u) z)ᴴ :=
  reindex_ct_subm _ _

private lemma choleskyHerm_submatrix_4 {c : ℕ} (u : DysonCholeskyIndex symplectic c → ℝ) :
    let Z := mkL (uDiag u) (uC ⟨0, by decide⟩ ⟨1, by decide⟩ u)
    let W := mkSL (uC ⟨2, by decide⟩ ⟨3, by decide⟩ u)
    (dysonCholeskyHerm symplectic c u).1.submatrix (sympEquiv c)
      (sympEquiv c) = qBlk (Z * Zᴴ + W * Wᴴ) (W * Zᵀ - Z * Wᵀ) :=
  (reindex_ct_subm (sympEquiv c) _).trans (qBlk_ct _ _)

/-- Diagonal coordinate formula for `dysonCholeskyMap β c`. -/
theorem dysonCholeskyMap_inl (β : DysonIndex) (c : ℕ) (u : DysonCholeskyIndex β c → ℝ)
    (r : Fin c) :
    dysonCholeskyMap β c u (Sum.inl r) = u (Sum.inl r) ^ 2 + ∑ m : Fin c,
      if h : m < r then ∑ q : Fin (β : ℕ), u (Sum.inr (⟨m, r, h⟩, q)) ^ 2 else 0 := by
  rcases β.eq_cases with rfl | rfl | rfl
  · rw [show dysonCholeskyMap orthogonal c u (Sum.inl r) = ((mkL (uDiag u) (uReal u) *
        (mkL (uDiag u) (uReal u))ᴴ) r r).re by rw [← choleskyHerm_submatrix_1 u]; rfl, mkL_diag]
    congr 1; refine sum_congr rfl fun m _ ↦ ?_; split_ifs with h <;>
      [(change _ = ∑ q : Fin 1, _; rw [Fin.sum_univ_one]; simp [uReal]; rfl); simp]
  · rw [show dysonCholeskyMap unitary c u (Sum.inl r) =
        ((mkL (uDiag u) (uC ⟨0, by decide⟩ ⟨1, by decide⟩ u) *
          (mkL (uDiag u) (uC ⟨0, by decide⟩ ⟨1, by decide⟩ u))ᴴ) r r).re by
      rw [← choleskyHerm_submatrix_2 u]; rfl, mkL_diag]
    congr 1; refine sum_congr rfl fun m _ ↦ ?_; split_ifs with h <;>
      [(change _ = ∑ q : Fin 2, _; rw [Fin.sum_univ_two]; rfl); simp]
  · let Z := mkL (uDiag u) (uC ⟨0, by decide⟩ ⟨1, by decide⟩ u)
    let W := mkSL (uC ⟨2, by decide⟩ ⟨3, by decide⟩ u)
    have hval : dysonCholeskyMap symplectic c u (Sum.inl r) = ((Z * Zᴴ + W * Wᴴ) r r).re := by
      simp only [dysonCholeskyMap, dysonLowerCoordEquiv, LinearEquiv.ofBijective_apply,
        lowLin_4, lowLin4]
      change (((dysonCholeskyHerm symplectic c u).1.submatrix (sympEquiv c)
        (sympEquiv c)).toBlocks₁₁ r r).re = _
      rw [choleskyHerm_submatrix_4 u]; rfl
    rw [hval, Matrix.add_apply, add_re, mkL_diag, mkSL_diag, add_assoc, ← sum_add_distrib]
    congr 1; refine sum_congr rfl fun m _ ↦ ?_; split_ifs with h
    · change _ = ∑ q : Fin 4, _; rw [Fin.sum_univ_four]
      change u (Sum.inr (⟨m, r, h⟩, (0 : Fin 4))) ^ 2 +
        u (Sum.inr (⟨m, r, h⟩, (1 : Fin 4))) ^ 2 + (u (Sum.inr (⟨m, r, h⟩, (2 : Fin 4))) ^ 2 +
        u (Sum.inr (⟨m, r, h⟩, (3 : Fin 4))) ^ 2) = _; ring
    · simp

private lemma mkL_off {c : ℕ} (d : Fin c → ℝ) (l : DysonUpperPair c → ℂ)
    {j k : Fin c} (hjk : j < k) :
    (mkL d l * (mkL d l)ᴴ) k j = (d j : ℂ) * l ⟨j, k, hjk⟩ +
      ∑ m : Fin c, if h : m < j then l ⟨m, k, h.trans hjk⟩ * star (l ⟨m, j, h⟩) else 0 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, mkL, of_apply]
  rw [← add_sum_erase _ _ (Finset.mem_univ j)]; congr 1
  · simp [ne_of_gt hjk, hjk, mul_comm]
  refine (sum_congr rfl fun m hm ↦ ?_).trans (sum_subset (erase_subset j Finset.univ)
    fun m _ hm ↦ by simp [show m = j by simpa using hm])
  have hne : j ≠ m := (Finset.ne_of_mem_erase hm).symm
  by_cases hlt : m < j <;> [(have hmk := hlt.trans hjk; simp [hne, hlt, ne_of_gt hmk, hmk]);
    simp [hne, hlt]]

private lemma mkSL_off {c : ℕ} (l : DysonUpperPair c → ℂ) {j k : Fin c} (hjk : j < k) :
    (mkSL l * (mkSL l)ᴴ) k j =
      ∑ m : Fin c, if h : m < j then l ⟨m, k, h.trans hjk⟩ * star (l ⟨m, j, h⟩) else 0 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, mkSL, of_apply]
  exact sum_congr rfl fun m _ ↦ by by_cases hlt : m < j <;> [simp [hlt, hlt.trans hjk]; simp [hlt]]

private lemma mkSL_t_sub {c : ℕ} (d : Fin c → ℝ) (z w : DysonUpperPair c → ℂ)
    {j k : Fin c} (hjk : j < k) :
    (mkSL w * (mkL d z)ᵀ - mkL d z * (mkSL w)ᵀ) k j = (d j : ℂ) * w ⟨j, k, hjk⟩ +
      ∑ m : Fin c, if h : m < j then w ⟨m, k, h.trans hjk⟩ * z ⟨m, j, h⟩ -
        z ⟨m, k, h.trans hjk⟩ * w ⟨m, j, h⟩ else 0 := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, transpose_apply, mkL, mkSL, of_apply]
  rw [← sum_sub_distrib, ← add_sum_erase _ _ (Finset.mem_univ j)]; congr 1
  · simp [hjk, mul_comm]
  refine (sum_congr rfl fun m hm ↦ ?_).trans (sum_subset (erase_subset j Finset.univ)
    fun m _ hm ↦ by simp [show m = j by simpa using hm])
  have hne : j ≠ m := (Finset.ne_of_mem_erase hm).symm
  by_cases hlt : m < j <;> [(have hmk := hlt.trans hjk; simp [hne, hlt, ne_of_gt hmk, hmk]);
    simp [hne, hlt]]

private lemma diff_uC {β : DysonIndex} {c : ℕ} (p : DysonUpperPair c) (q₁ q₂ : Fin (β : ℕ)) :
    Differentiable ℝ (fun u : DysonCholeskyIndex β c → ℝ ↦ uC q₁ q₂ u p) := by
  have hc : ∀ idx : DysonCholeskyIndex β c,
      Differentiable ℝ (fun u : DysonCholeskyIndex β c → ℝ ↦ u idx) :=
    fun idx ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) idx).differentiable
  rw [show (fun u : DysonCholeskyIndex β c → ℝ ↦ uC q₁ q₂ u p) =
        fun u ↦ ofRealCLM (u (Sum.inr (p, q₁))) + Complex.I * ofRealCLM (u (Sum.inr (p, q₂))) from
    funext fun u ↦ Complex.ext (by simp) (by simp)]
  exact (ofRealCLM.differentiable.comp (hc _)).add
    ((differentiable_const _).mul (ofRealCLM.differentiable.comp (hc _)))

private lemma sum_uC_op {β : DysonIndex} {c : ℕ} {j k : Fin c} (hjk : j < k)
    {g : ℂ → ℂ} (hg : Differentiable ℝ g) (q₁ q₂ q₃ q₄ : Fin (β : ℕ)) :
    let F : (DysonCholeskyIndex β c → ℝ) → ℂ := fun u ↦ ∑ m : Fin c, if h : m < j then
      uC q₁ q₂ u ⟨m, k, h.trans hjk⟩ * g (uC q₃ q₄ u ⟨m, j, h⟩) else 0
    Differentiable ℝ F ∧ ∀ u v, DepBefore j u v → F u = F v := by
  refine ⟨Differentiable.fun_sum fun m _ ↦ ?_, fun u v huv ↦ sum_congr rfl fun m _ ↦ ?_⟩
  · split_ifs
    · exact (diff_uC _ _ _).mul (hg.comp (diff_uC _ _ _))
    · exact differentiable_const 0
  · split_ifs with h
    · simp only [uC, huv m _ _ _ h]
    · rfl

private lemma decomp_of_c {β : DysonIndex} {c : ℕ} {j : Fin c} {idx : DysonCholeskyIndex β c}
    {F : (DysonCholeskyIndex β c → ℝ) → ℂ} (hFd : Differentiable ℝ F)
    (hFp : ∀ u v, DepBefore j u v → F u = F v) (L : ℂ →L[ℝ] ℝ)
    (heq : ∀ u, dysonCholeskyMap β c u idx = u (Sum.inl j) * u idx + L (F u)) :
    ∃ R : (DysonCholeskyIndex β c → ℝ) → ℝ, Differentiable ℝ R ∧
      (∀ u v : DysonCholeskyIndex β c → ℝ, DepBefore j u v → R u = R v) ∧
      ∀ u : DysonCholeskyIndex β c → ℝ,
        dysonCholeskyMap β c u idx = u (Sum.inl j) * u idx + R u :=
  ⟨fun u ↦ L (F u), L.differentiable.comp hFd, fun u v huv ↦ congrArg L (hFp u v huv), heq⟩

/-- Triangular decomposition of each strictly lower-triangular coordinate of
`dysonCholeskyMap β c`: it equals the product of the diagonal entry and the corresponding
coordinate plus a differentiable remainder depending only on strictly earlier columns. -/
theorem dysonCholeskyMap_inr_decomp (β : DysonIndex) (c : ℕ) (p : DysonUpperPair c)
    (q : Fin (β : ℕ)) :
    ∃ R : (DysonCholeskyIndex β c → ℝ) → ℝ, Differentiable ℝ R ∧
      (∀ u v : DysonCholeskyIndex β c → ℝ,
        (∀ (m r : Fin c) (hmr : m < r) (q' : Fin (β : ℕ)),
          m < p.fst → u (Sum.inr (⟨m, r, hmr⟩, q')) = v (Sum.inr (⟨m, r, hmr⟩, q'))) →
        R u = R v) ∧
      ∀ u : DysonCholeskyIndex β c → ℝ,
        dysonCholeskyMap β c u (Sum.inr (p, q)) =
          u (Sum.inl p.fst) * u (Sum.inr (p, q)) + R u := by
  rcases p with ⟨j, k, hjk⟩
  have hcoord : ∀ idx : DysonCholeskyIndex β c,
      Differentiable ℝ (fun u : DysonCholeskyIndex β c → ℝ ↦ u idx) :=
    fun idx ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) idx).differentiable
  rcases β.eq_cases with rfl | rfl | rfl
  · have hq : q = ⟨0, by decide⟩ := Fin.ext (by have := q.isLt; simp at this; omega); subst hq
    refine ⟨fun u ↦ ∑ m : Fin c, if h : m < j then
        u (Sum.inr (⟨m, k, h.trans hjk⟩, ⟨0, by decide⟩)) *
          u (Sum.inr (⟨m, j, h⟩, ⟨0, by decide⟩)) else 0, Differentiable.fun_sum fun m _ ↦ by
        split_ifs <;> [exact (hcoord _).mul (hcoord _); exact differentiable_const 0],
      fun u v huv ↦ sum_congr rfl fun m _ ↦ by by_cases h : m < j <;> simp [h, huv m _ _ _],
      fun u ↦ ?_⟩
    rw [show dysonCholeskyMap orthogonal c u (Sum.inr (⟨j, k, hjk⟩, ⟨0, by decide⟩)) =
        ((mkL (uDiag u) (uReal u) * (mkL (uDiag u) (uReal u))ᴴ) k j).re by
      rw [← choleskyHerm_submatrix_1 u]; rfl, mkL_off _ _ hjk, add_re, re_sum]
    congr 1
    · simp [uReal]
    · exact sum_congr rfl fun m _ ↦ by split_ifs with h <;> simp [uReal]
  · let q0 : Fin (unitary : ℕ) := ⟨0, by decide⟩; let q1 : Fin (unitary : ℕ) := ⟨1, by decide⟩
    let zc := uC (β := unitary) (c := c) q0 q1
    obtain ⟨hFd, hFp⟩ := sum_uC_op (β := unitary) hjk conjCLE.differentiable q0 q1 q0 q1
    have hval : ∀ u, (dysonCholeskyHerm unitary c u).1.submatrix (scalEquiv gamma2_unitary c)
        (scalEquiv gamma2_unitary c) k j = (u (Sum.inl j) : ℂ) * zc u ⟨j, k, hjk⟩ +
        ∑ m : Fin c, if h : m < j then zc u ⟨m, k, h.trans hjk⟩ * star (zc u ⟨m, j, h⟩)
        else 0 := fun u ↦ by rw [choleskyHerm_submatrix_2 u]; exact mkL_off _ _ hjk
    rcases q with ⟨n, hn⟩; simp only [unitary_val] at hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact decomp_of_c hFd hFp reCLM fun u ↦ by
        simpa [dysonCholeskyMap, dysonLowerCoordEquiv, lowLin_2, lowLin2, zc, uC] using
          congrArg Complex.re (hval u)
    · exact decomp_of_c hFd hFp imCLM fun u ↦ by
        simpa [dysonCholeskyMap, dysonLowerCoordEquiv, lowLin_2, lowLin2, zc, uC] using
          congrArg Complex.im (hval u)
  · let q0 : Fin (symplectic : ℕ) := ⟨0, by decide⟩
    let q1 : Fin (symplectic : ℕ) := ⟨1, by decide⟩
    let q2 : Fin (symplectic : ℕ) := ⟨2, by decide⟩
    let q3 : Fin (symplectic : ℕ) := ⟨3, by decide⟩
    let zc := uC (β := symplectic) (c := c) q0 q1; let wc := uC (β := symplectic) (c := c) q2 q3
    obtain ⟨h1d, h1p⟩ := sum_uC_op (β := symplectic) hjk conjCLE.differentiable q0 q1 q0 q1
    obtain ⟨h2d, h2p⟩ := sum_uC_op (β := symplectic) hjk conjCLE.differentiable q2 q3 q2 q3
    obtain ⟨h3d, h3p⟩ := sum_uC_op (β := symplectic) hjk differentiable_id q2 q3 q0 q1
    obtain ⟨h4d, h4p⟩ := sum_uC_op (β := symplectic) hjk differentiable_id q0 q1 q2 q3
    have hFA_p : ∀ u v, DepBefore j u v → _ = _ := fun u v h ↦ congrArg₂ (· + ·) (h1p u v h)
      (h2p u v h)
    have hFB_p : ∀ u v, DepBefore j u v → _ = _ := fun u v h ↦ congrArg₂ (· - ·) (h3p u v h)
      (h4p u v h)
    have hbl : ∀ u, ((dysonCholeskyHerm symplectic c u).1.submatrix (sympEquiv c)
          (sympEquiv c)).toBlocks₁₁ k j = (u (Sum.inl j) : ℂ) * zc u ⟨j, k, hjk⟩ +
          ((∑ m : Fin c, if h : m < j then zc u ⟨m, k, h.trans hjk⟩ * star (zc u ⟨m, j, h⟩)
            else 0) + (∑ m : Fin c, if h : m < j then
            wc u ⟨m, k, h.trans hjk⟩ * star (wc u ⟨m, j, h⟩) else 0)) ∧
        ((dysonCholeskyHerm symplectic c u).1.submatrix (sympEquiv c)
            (sympEquiv c)).toBlocks₁₂ k j =
          (u (Sum.inl j) : ℂ) * wc u ⟨j, k, hjk⟩ +
          ((∑ m : Fin c, if h : m < j then wc u ⟨m, k, h.trans hjk⟩ * zc u ⟨m, j, h⟩ else 0) -
          (∑ m : Fin c, if h : m < j then zc u ⟨m, k, h.trans hjk⟩ * wc u ⟨m, j, h⟩ else 0)) :=
      fun u ↦ by
        rw [choleskyHerm_submatrix_4 u]; constructor
        · change (mkL (uDiag u) (zc u) * (mkL (uDiag u) (zc u))ᴴ +
            mkSL (wc u) * (mkSL (wc u))ᴴ) k j = _
          rw [Matrix.add_apply, mkL_off _ _ hjk, mkSL_off _ hjk, add_assoc]
        · change (mkSL (wc u) * (mkL (uDiag u) (zc u))ᵀ -
            mkL (uDiag u) (zc u) * (mkSL (wc u))ᵀ) k j = _
          rw [mkSL_t_sub _ _ _ hjk]; congr 1; rw [← sum_sub_distrib]
          exact sum_congr rfl fun m _ ↦ by split_ifs <;> simp
    rcases q with ⟨n, hn⟩; simp only [symplectic_val] at hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact decomp_of_c (h1d.add h2d) hFA_p reCLM fun u ↦ by
        simpa [dysonCholeskyMap, dysonLowerCoordEquiv, lowLin_4, lowLin4, zc, uC] using
          congrArg Complex.re (hbl u).1
    · exact decomp_of_c (h1d.add h2d) hFA_p imCLM fun u ↦ by
        simpa [dysonCholeskyMap, dysonLowerCoordEquiv, lowLin_4, lowLin4, zc, uC] using
          congrArg Complex.im (hbl u).1
    · exact decomp_of_c (h3d.sub h4d) hFB_p reCLM fun u ↦ by
        simpa [dysonCholeskyMap, dysonLowerCoordEquiv, lowLin_4, lowLin4, wc, uC] using
          congrArg Complex.re (hbl u).2
    · exact decomp_of_c (h3d.sub h4d) hFB_p imCLM fun u ↦ by
        simpa [dysonCholeskyMap, dysonLowerCoordEquiv, lowLin_4, lowLin4, wc, uC] using
          congrArg Complex.im (hbl u).2

/-- Trace of the Cholesky product `dysonCholeskyHerm β c u` paired with `dysonDiagBlock β z`,
expressed as a weighted sum of squares of the Cholesky coordinates. -/
theorem trace_dysonCholeskyHerm_mul_diagBlock (β : DysonIndex) (c : ℕ)
    (u : DysonCholeskyIndex β c → ℝ) (z : Fin c → ℂ) :
    Matrix.trace ((dysonCholeskyHerm β c u).1 * dysonDiagBlock β z) = (β.gamma2 : ℂ) *
      (∑ k : Fin c, z k * (u (Sum.inl k) : ℂ) ^ 2 +
        ∑ p : DysonUpperPair c, ∑ q : Fin (β : ℕ), z p.snd * (u (Sum.inr (p, q)) : ℂ) ^ 2) := by
  have hdiag_tr : Matrix.trace ((dysonCholeskyHerm β c u).1 * dysonDiagBlock β z) =
      (β.gamma2 : ℂ) * ∑ k : Fin c, z k * (dysonCholeskyMap β c u (Sum.inl k) : ℂ) := by
    rw [dysonDiagBlock_def]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    cases c with
    | zero => simp
    | succ m =>
      rcases β.eq_cases with rfl | rfl | rfl
      · simp only [gamma2_orthogonal, Nat.cast_one, one_mul]
        let e := (scalEquiv gamma2_orthogonal (m + 1)).symm
        refine Fintype.sum_equiv e _ _ fun i ↦ ?_
        rw [show (⟨i.1 % (m + 1), Nat.mod_lt i.1 (Nat.succ_pos m)⟩ : Fin (m + 1)) = e i from
          Fin.ext (Nat.mod_eq_of_lt (e i).isLt), mul_comm,
          ← herm_diag_re (dysonCholeskyHerm orthogonal (m + 1) u).isHermitian i]
        simp [dysonCholeskyMap, dysonLowerCoordEquiv, lowLin_1, lowLin1, e]
      · simp only [gamma2_unitary, Nat.cast_one, one_mul]
        let e := (scalEquiv gamma2_unitary (m + 1)).symm
        refine Fintype.sum_equiv e _ _ fun i ↦ ?_
        rw [show (⟨i.1 % (m + 1), Nat.mod_lt i.1 (Nat.succ_pos m)⟩ : Fin (m + 1)) = e i from
          Fin.ext (Nat.mod_eq_of_lt (e i).isLt), mul_comm,
          ← herm_diag_re (dysonCholeskyHerm unitary (m + 1) u).isHermitian i]
        simp [dysonCholeskyMap, dysonLowerCoordEquiv, lowLin_2, lowLin2, e]
      · simp only [gamma2_symplectic, Nat.cast_ofNat]
        rw [← Equiv.sum_comp (sympEquiv (m + 1)), Fintype.sum_sum_type, two_mul]
        obtain ⟨_, _, _, _, hqb⟩ := symp_blks (dysonCholeskyHerm symplectic (m + 1) u); congr 1
        · refine sum_congr rfl fun i _ ↦ ?_
          rw [show (⟨(sympEquiv (m + 1) (Sum.inl i)).1 % (m + 1),
            Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = i from Fin.ext (by
              simp [sympEquiv, Nat.mod_eq_of_lt i.isLt]), mul_comm,
            ← herm_diag_re (dysonCholeskyHerm symplectic (m + 1) u).isHermitian _]
          simp [dysonCholeskyMap, dysonLowerCoordEquiv, lowLin_4, lowLin4, toBlocks₁₁]
        · refine sum_congr rfl fun i _ ↦ ?_
          rw [show (⟨(sympEquiv (m + 1) (Sum.inr i)).1 % (m + 1),
            Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = i from Fin.ext (by
              simp [sympEquiv, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]), mul_comm]; congr 1
          rw [← herm_diag_re (dysonCholeskyHerm symplectic (m + 1) u).isHermitian _]
          simpa [qBlk, toBlocks₁₁, dysonCholeskyMap, dysonLowerCoordEquiv, lowLin_4, lowLin4] using
            congrArg (fun z : ℂ ↦ (z.re : ℂ)) (congrFun (congrFun hqb (Sum.inr i)) (Sum.inr i))
  rw [hdiag_tr]; congr 1
  simp_rw [dysonCholeskyMap_inl, ofReal_add, ofReal_pow, mul_add, sum_add_distrib]; congr 1
  have hsum : (∑ k : Fin c, z k *
      ((∑ m : Fin c, if h : m < k then ∑ q : Fin (β : ℕ), u (Sum.inr (⟨m, k, h⟩, q)) ^ 2
        else 0 : ℝ) : ℂ)) = ∑ k : Fin c, ∑ m : Fin c,
      if h : m < k then ∑ q : Fin (β : ℕ), z k * (u (Sum.inr (⟨m, k, h⟩, q)) : ℂ) ^ 2 else 0 :=
    sum_congr rfl fun k _ ↦ by
      rw [ofReal_sum, mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
      split_ifs with h
      · rw [ofReal_sum, mul_sum]; exact sum_congr rfl fun q _ ↦ by push_cast; rfl
      · simp
  rw [hsum, Finset.sum_comm, Fintype.sum_equiv (dysonUpperPairEquiv c) _ (fun s ↦ ∑ q : Fin (β : ℕ),
      z s.2.1 * (u (Sum.inr (⟨s.1, s.2.1, Finset.mem_Ioi.mp s.2.2⟩, q)) : ℂ) ^ 2)
    (fun ⟨_, _, _⟩ ↦ rfl), Fintype.sum_sigma]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [(sum_subset (Finset.subset_univ (Finset.Ioi m)) fun k _ hk ↦ by
    simp [Finset.mem_Ioi.not.mp hk]).symm, ← Finset.sum_coe_sort (Finset.Ioi m)]
  exact sum_congr rfl fun k _ ↦ by simp [Finset.mem_Ioi.mp k.2]

/-- Injectivity of `dysonCholeskyMap β c` on the positive-diagonal half-space
`dysonCholeskyDomain β c`. -/
theorem dysonCholeskyMap_injOn (β : DysonIndex) (c : ℕ) :
    Set.InjOn (dysonCholeskyMap β c) (dysonCholeskyDomain β c) := by
  intro u hu v hv huv
  have hcol : ∀ j : ℕ, (hj : j < c) → u (Sum.inl ⟨j, hj⟩) = v (Sum.inl ⟨j, hj⟩) ∧
      ∀ (k : Fin c) (hjk : ⟨j, hj⟩ < k) (q : Fin (β : ℕ)),
        u (Sum.inr (⟨⟨j, hj⟩, k, hjk⟩, q)) = v (Sum.inr (⟨⟨j, hj⟩, k, hjk⟩, q)) := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj; let jF : Fin c := ⟨j, hj⟩
      have hprev : DepBefore jF u v := fun m r hmr q hmj ↦ (ih m.1 hmj m.isLt).2 r hmr q
      have hdiag_eq :=
        congrFun huv (Sum.inl jF); rw [dysonCholeskyMap_inl, dysonCholeskyMap_inl] at hdiag_eq
      have hsum_eq : (∑ m : Fin c, if h : m < jF then ∑ q : Fin (β : ℕ),
            u (Sum.inr (⟨m, jF, h⟩, q)) ^ 2 else 0) = ∑ m : Fin c, if h : m < jF then
            ∑ q : Fin (β : ℕ), v (Sum.inr (⟨m, jF, h⟩, q)) ^ 2 else 0 :=
        sum_congr rfl fun m _ ↦ by
          split_ifs with h
          · exact sum_congr rfl fun q _ ↦ by rw [hprev m jF h q h]
          · rfl
      have hdiag : u (Sum.inl jF) = v (Sum.inl jF) := by
        have hu0 : 0 < u (Sum.inl jF) := hu (Sum.inl jF) (Set.mem_univ _)
        have hv0 : 0 < v (Sum.inl jF) := hv (Sum.inl jF) (Set.mem_univ _)
        nlinarith
      refine ⟨hdiag, fun k hjk q ↦ ?_⟩
      obtain ⟨R, _, hRdep, hReq⟩ := dysonCholeskyMap_inr_decomp β c ⟨jF, k, hjk⟩ q
      have hoff_eq := congrFun huv (Sum.inr (⟨jF, k, hjk⟩, q))
      rw [hReq u, hReq v, hRdep u v hprev, hdiag] at hoff_eq
      exact mul_left_cancel₀ (hv (Sum.inl jF) (Set.mem_univ _)).ne' (by linarith)
  ext (i | ⟨⟨j, k, hjk⟩, q⟩)
  · exact (hcol i.1 i.isLt).1
  · exact (hcol j.1 j.isLt).2 k hjk q

/-! ### Section 3: Bijection onto the Positive-Definite Cone -/

private lemma choleskyHerm_posDef (β : DysonIndex) (c : ℕ) {u : DysonCholeskyIndex β c → ℝ}
    (hu : u ∈ dysonCholeskyDomain β c) : (dysonCholeskyHerm β c u).1.PosDef := by
  have hdet : (cholMat β c u).det ≠ 0 := by
    rw [det_choleskyMatrix]; exact prod_ne_zero_iff.mpr fun k _ ↦
      pow_ne_zero _ (ofReal_ne_zero.mpr (hu (Sum.inl k) (Set.mem_univ _)).ne')
  exact Matrix.PosDef.mul_conjTranspose_self _ (Matrix.vecMul_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)))

private lemma schur_quad_step {ι : Type} [Fintype ι] [DecidableEq ι]
    {L₀ H₀ : Matrix ι ι ℂ} (hL₀ : L₀ * L₀ᴴ = H₀) (hdet : IsUnit L₀ᴴ.det) (v : ι → ℂ) :
    (v ᵥ* L₀ᴴ⁻¹) ᵥ* L₀ᴴ = v ∧
      star (-(L₀ᴴ⁻¹ *ᵥ star (v ᵥ* L₀ᴴ⁻¹))) ⬝ᵥ (H₀ *ᵥ (-(L₀ᴴ⁻¹ *ᵥ star (v ᵥ* L₀ᴴ⁻¹)))) +
      star (-(L₀ᴴ⁻¹ *ᵥ star (v ᵥ* L₀ᴴ⁻¹))) ⬝ᵥ star v +
      v ⬝ᵥ (-(L₀ᴴ⁻¹ *ᵥ star (v ᵥ* L₀ᴴ⁻¹))) = -((v ᵥ* L₀ᴴ⁻¹) ⬝ᵥ star (v ᵥ* L₀ᴴ⁻¹)) := by
  set r := v ᵥ* L₀ᴴ⁻¹; set w := -(L₀ᴴ⁻¹ *ᵥ star r)
  have hr : r ᵥ* L₀ᴴ = v := by rw [vecMul_vecMul, nonsing_inv_mul _ hdet, vecMul_one]
  have hw : L₀ᴴ *ᵥ w = -(star r) := by
    rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have h1 : star w ⬝ᵥ (H₀ *ᵥ w) = r ⬝ᵥ star r := by
    rw [← hL₀, ← mulVec_mulVec, dotProduct_mulVec, ← conjTranspose_conjTranspose L₀, ← star_mulVec,
      conjTranspose_conjTranspose, hw]; simp [dotProduct]
  have h2 : v ⬝ᵥ w = -(r ⬝ᵥ star r) := by rw [← hr, ← dotProduct_mulVec, hw, dotProduct_neg]
  have h3 : star w ⬝ᵥ star v = -(r ⬝ᵥ star r) := by
    have := congrArg star h2; simp only [dotProduct, star_sum, star_mul', star_neg] at this
    simpa [dotProduct, mul_comm] using this
  exact ⟨hr, by rw [h1, h2, h3]; ring⟩

private lemma mkL_snoc {c : ℕ} (d₀ : Fin c → ℝ) (α : ℝ) (l₀ : DysonUpperPair c → ℂ)
    (r : Fin c → ℂ) (a b : Fin c) : mkL (Fin.snoc d₀ α) (fun p ↦ if h : p.snd.1 < c then
      l₀ ⟨⟨p.fst.1, lt_trans p.lt h⟩, ⟨p.snd.1, h⟩, p.lt⟩ else r ⟨p.fst.1,
        lt_of_lt_of_le p.lt (Nat.le_of_lt_succ p.snd.isLt)⟩)
      a.castSucc b.castSucc = mkL d₀ l₀ a b := by
  simp only [mkL, of_apply]
  by_cases h1 : a = b
  · subst h1; simp
  · have h1' : a.castSucc ≠ b.castSucc := fun h ↦ h1 (Fin.castSucc_injective _ h)
    by_cases h2 : b < a <;> simp [h1, h1', h2, a.isLt]

private lemma mkSL_snoc {c : ℕ} (w₀ : DysonUpperPair c → ℂ) (r : Fin c → ℂ)
    (a b : Fin c) : mkSL (fun (p : DysonUpperPair (c + 1)) ↦ if h : p.snd.1 < c then
      w₀ ⟨⟨p.fst.1, lt_trans p.lt h⟩, ⟨p.snd.1, h⟩, p.lt⟩ else r ⟨p.fst.1,
        lt_of_lt_of_le p.lt (Nat.le_of_lt_succ p.snd.isLt)⟩)
      a.castSucc b.castSucc = mkSL w₀ a b := by
  simp only [mkSL, of_apply]; by_cases h2 : b < a <;> simp [h2, a.isLt]

private lemma sqrt_mul_star_of_pos {z : ℂ} (hz : (0 : ℂ) < z) :
    (Real.sqrt z.re : ℂ) * star (Real.sqrt z.re : ℂ) = z := by
  rw [Complex.lt_def] at hz
  rw [Complex.star_def, conj_ofReal, ← ofReal_mul,
    mul_self_sqrt hz.1.le]; exact Complex.ext rfl hz.2

private lemma ex_mkL_posDef : ∀ {c : ℕ} {H : Matrix (Fin c) (Fin c) ℂ}, H.PosDef →
    ∃ (d : Fin c → ℝ) (l : DysonUpperPair c → ℂ), (∀ i, 0 < d i) ∧
      ((∀ i j, (H i j).im = 0) → ∀ p, (l p).im = 0) ∧ mkL d l * (mkL d l)ᴴ = H
  | 0, _, _ => ⟨Fin.elim0, fun p ↦ Fin.elim0 p.fst, fun i ↦ Fin.elim0 i,
      fun _ p ↦ Fin.elim0 p.fst, by ext i; exact Fin.elim0 i⟩
  | c + 1, H, hH => by
    let H₀ := H.submatrix Fin.castSucc Fin.castSucc
    obtain ⟨d₀, l₀, hd₀, hreal₀, hL₀_eq⟩ := ex_mkL_posDef (hH.submatrix (Fin.castSucc_injective c))
    let L₀ := mkL d₀ l₀; change L₀ * L₀ᴴ = H₀ at hL₀_eq
    have hL₀h_det : IsUnit L₀ᴴ.det := by
      rw [det_conjTranspose, det_mkLower]; exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr
        (prod_ne_zero_iff.mpr fun i _ ↦ ofReal_ne_zero.mpr (hd₀ i).ne'))
    let v : Fin c → ℂ := fun j ↦ H (Fin.last c) j.castSucc
    let r : Fin c → ℂ := v ᵥ* L₀ᴴ⁻¹; let w : Fin c → ℂ := -(L₀ᴴ⁻¹ *ᵥ star r)
    obtain ⟨hr_mul, hschur⟩ := schur_quad_step hL₀_eq hL₀h_det v; change r ᵥ* L₀ᴴ = v at hr_mul
    let u : Fin (c + 1) → ℂ := Fin.snoc w 1
    have hpos : (0 : ℂ) < H (Fin.last c) (Fin.last c) - r ⬝ᵥ star r := by
      have hH_sym : ∀ j : Fin c, H j.castSucc (Fin.last c) = star (v j) := fun j ↦ by
        simpa [v, conjTranspose_apply] using
          (congrFun (congrFun hH.isHermitian.eq j.castSucc) (Fin.last c)).symm
      have hquad : star u ⬝ᵥ (H *ᵥ u) = H (Fin.last c) (Fin.last c) - r ⬝ᵥ star r := by
        have hsum : star u ⬝ᵥ (H *ᵥ u) =
            (star w ⬝ᵥ (H₀ *ᵥ w) + star w ⬝ᵥ star v + v ⬝ᵥ w) + H (Fin.last c) (Fin.last c) := by
          simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, Pi.star_apply, u, Fin.snoc_castSucc,
            Fin.snoc_last, star_one, one_mul, mul_one, H₀, submatrix_apply, mul_add, mul_sum,
            sum_add_distrib, hH_sym, ← mul_assoc]; ring
        rw [hsum, hschur]; ring
      rw [← hquad]
      exact hH.dotProduct_mulVec_pos (fun h0 ↦ by simpa [u] using congrFun h0 (Fin.last c))
    set α : ℝ := (H (Fin.last c) (Fin.last c) - r ⬝ᵥ star r).re
    have hα : 0 < α := (Complex.lt_def.mp hpos).1
    let d : Fin (c + 1) → ℝ := Fin.snoc d₀ (Real.sqrt α)
    let l : DysonUpperPair (c + 1) → ℂ := fun p ↦ if h : p.snd.1 < c then
      l₀ ⟨⟨p.fst.1, lt_trans p.lt h⟩, ⟨p.snd.1, h⟩, p.lt⟩ else r ⟨p.fst.1, by have := p.lt; omega⟩
    refine ⟨d, l, fun i ↦ Fin.lastCases (by simpa [d] using sqrt_pos.mpr hα)
      (fun j ↦ by simpa [d] using hd₀ j) i, ?_, ?_⟩
    · intro hreal p; have hl₀_real := hreal₀ fun i j ↦ hreal i.castSucc j.castSucc
      have hL₀h_star : L₀ᴴ.map (starRingEnd ℂ) = L₀ᴴ := by
        ext i j; simp only [Matrix.map_apply, conjTranspose_apply, L₀, mkL, of_apply,
          Complex.star_def]; split_ifs <;> simp [conj_eq_iff_im.mpr (hl₀_real _)]
      have hinv_star : L₀ᴴ⁻¹.map (starRingEnd ℂ) = L₀ᴴ⁻¹ := by
        have hm : L₀ᴴ⁻¹.map (starRingEnd ℂ) * L₀ᴴ = 1 := by
          conv_lhs => arg 2; rw [← hL₀h_star]
          rw [← Matrix.map_mul, nonsing_inv_mul _ hL₀h_det]; ext i j; simp [Matrix.one_apply]
        calc L₀ᴴ⁻¹.map (starRingEnd ℂ) = (L₀ᴴ⁻¹.map (starRingEnd ℂ) * L₀ᴴ) * L₀ᴴ⁻¹ := by
              rw [Matrix.mul_assoc, mul_nonsing_inv _ hL₀h_det, Matrix.mul_one]
          _ = L₀ᴴ⁻¹ := by rw [hm, Matrix.one_mul]
      dsimp only [l]; split_ifs
      · exact hl₀_real _
      · exact conj_eq_iff_im.mp (by
          simp only [r, vecMul, dotProduct, _root_.map_sum, _root_.map_mul]
          exact sum_congr rfl fun k _ ↦ by
            rw [conj_eq_iff_im.mpr (hreal _ _), show (starRingEnd ℂ) (L₀ᴴ⁻¹ k _) = L₀ᴴ⁻¹ k _ by
              simpa [Matrix.map_apply] using congrFun (congrFun hinv_star k) _])
    · have hL_cast : ∀ a b : Fin c, mkL d l a.castSucc b.castSucc = L₀ a b :=
        mkL_snoc d₀ (Real.sqrt α) l₀ r
      have hL_lc : ∀ a : Fin c, mkL d l a.castSucc (Fin.last c) = 0 := fun a ↦ by
        have h := Fin.castSucc_lt_last a; simp [mkL, ne_of_lt h, not_lt_of_gt h]
      have hL_lr : ∀ b : Fin c, mkL d l (Fin.last c) b.castSucc = r b := fun b ↦ by
        have h := Fin.castSucc_lt_last b; simp [mkL, ne_of_gt h, h, l]
      have hL_ld : mkL d l (Fin.last c) (Fin.last c) = (Real.sqrt α : ℂ) := by simp [mkL, d]
      ext i j; refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
      · simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_castSucc, hL_lr, hL_ld]
        rw [sqrt_mul_star_of_pos hpos]; change r ⬝ᵥ star r + _ = _; ring
      · simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_castSucc,
          hL_lr, hL_cast, hL_lc, star_zero, mul_zero, add_zero]
        simpa [vecMul, dotProduct, conjTranspose_apply, v] using congrFun hr_mul b
      · simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_castSucc,
          hL_lr, hL_cast, hL_lc, zero_mul, add_zero]
        rw [show (∑ x : Fin c, L₀ a x * star (r x)) = star (v a) by
          simpa [vecMul, dotProduct, conjTranspose_apply, star_sum, mul_comm] using
            congrArg star (congrFun hr_mul a)]
        simpa [v, conjTranspose_apply] using
          congrFun (congrFun hH.isHermitian.eq a.castSucc) (Fin.last c)
      · simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_castSucc,
          hL_cast, hL_lc, zero_mul, add_zero]
        simpa [Matrix.mul_apply, conjTranspose_apply, H₀] using congrFun (congrFun hL₀_eq a) b

private lemma ex_qBlk_posDef : ∀ {c : ℕ} {H : Matrix (Fin c ⊕ Fin c) (Fin c ⊕ Fin c) ℂ},
    H.PosDef → H * J (Fin c) ℂ = J (Fin c) ℂ * H.map star →
    ∃ (d : Fin c → ℝ) (z w : DysonUpperPair c → ℂ), (∀ i, 0 < d i) ∧
      qBlk (mkL d z) (mkSL w) * (qBlk (mkL d z) (mkSL w))ᴴ = H
  | 0, _, _, _ => ⟨Fin.elim0, fun p ↦ Fin.elim0 p.fst, fun p ↦ Fin.elim0 p.fst,
      fun i ↦ Fin.elim0 i, by ext (i | i) <;> exact Fin.elim0 i⟩
  | c + 1, H, hH, hHJ => by
    have hHqb := (quat_mul_J_iff H).mp hHJ
    let ι : Fin c ⊕ Fin c → Fin (c + 1) ⊕ Fin (c + 1) := Sum.map Fin.castSucc Fin.castSucc
    have hι : Function.Injective ι :=
      Sum.map_injective.mpr ⟨Fin.castSucc_injective c, Fin.castSucc_injective c⟩
    let H₀ := H.submatrix ι ι
    have hH₀J : H₀ * J (Fin c) ℂ = J (Fin c) ℂ * H₀.map star := (quat_mul_J_iff H₀).mpr (by
      ext (i | i) (j | j) <;> try rfl
      · simpa [H₀, ι, qBlk, toBlocks₁₂] using
          congrFun (congrFun hHqb (Sum.inr i.castSucc)) (Sum.inl j.castSucc)
      · simpa [H₀, ι, qBlk, toBlocks₁₁] using
          congrFun (congrFun hHqb (Sum.inr i.castSucc)) (Sum.inr j.castSucc))
    obtain ⟨d₀, z₀, w₀, hd₀, hL₀_eq⟩ := ex_qBlk_posDef (hH.submatrix hι) hH₀J
    let L₀ := qBlk (mkL d₀ z₀) (mkSL w₀); change L₀ * L₀ᴴ = H₀ at hL₀_eq
    have hL₀h_det : IsUnit L₀ᴴ.det := by
      rw [det_conjTranspose, det_quatBlock_mkLower]; exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr
        (prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero 2 (ofReal_ne_zero.mpr (hd₀ i).ne')))
    let v : Fin c ⊕ Fin c → ℂ := fun j ↦ H (Sum.inl (Fin.last c)) (ι j)
    let r : Fin c ⊕ Fin c → ℂ := v ᵥ* L₀ᴴ⁻¹; let wv : Fin c ⊕ Fin c → ℂ := -(L₀ᴴ⁻¹ *ᵥ star r)
    obtain ⟨hr_mul, hschur⟩ := schur_quad_step hL₀_eq hL₀h_det v; change r ᵥ* L₀ᴴ = v at hr_mul
    let u : Fin (c + 1) ⊕ Fin (c + 1) → ℂ :=
      Sum.elim (Fin.snoc (fun j ↦ wv (Sum.inl j)) 1) (Fin.snoc (fun j ↦ wv (Sum.inr j)) 0)
    have hpos : (0 : ℂ) < H (Sum.inl (Fin.last c)) (Sum.inl (Fin.last c)) - r ⬝ᵥ star r := by
      have hH_sym : ∀ j : Fin c ⊕ Fin c, H (ι j) (Sum.inl (Fin.last c)) = star (v j) := fun j ↦ by
        simpa [v, conjTranspose_apply] using
          (congrFun (congrFun hH.isHermitian.eq (ι j)) (Sum.inl (Fin.last c))).symm
      have hquad : star u ⬝ᵥ (H *ᵥ u) =
          H (Sum.inl (Fin.last c)) (Sum.inl (Fin.last c)) - r ⬝ᵥ star r := by
        have hsum : star u ⬝ᵥ (H *ᵥ u) = (star wv ⬝ᵥ (H₀ *ᵥ wv) + star wv ⬝ᵥ star v + v ⬝ᵥ wv) +
            H (Sum.inl (Fin.last c)) (Sum.inl (Fin.last c)) := by
          simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_castSucc, Pi.star_apply,
            u, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last, star_one, star_zero,
            one_mul, mul_one, zero_mul, mul_zero, add_zero, sum_const_zero, H₀, submatrix_apply, ι,
            Sum.map_inl, Sum.map_inr, mul_add, mul_sum, sum_add_distrib, ← mul_assoc]
          simp only [show ∀ x : Fin c, H (Sum.inl x.castSucc) (Sum.inl (Fin.last c)) =
              star (v (Sum.inl x)) from fun x ↦ hH_sym (Sum.inl x),
            show ∀ x : Fin c, H (Sum.inr x.castSucc) (Sum.inl (Fin.last c)) =
              star (v (Sum.inr x)) from fun x ↦ hH_sym (Sum.inr x),
            v, ι, Sum.map_inl, Sum.map_inr]; ring
        rw [hsum, hschur]; ring
      rw [← hquad]; exact hH.dotProduct_mulVec_pos fun h0 ↦ by
        simpa [u] using congrFun h0 (Sum.inl (Fin.last c))
    set α : ℝ := (H (Sum.inl (Fin.last c)) (Sum.inl (Fin.last c)) - r ⬝ᵥ star r).re
    have hα : 0 < α := (Complex.lt_def.mp hpos).1
    let d : Fin (c + 1) → ℝ := Fin.snoc d₀ (Real.sqrt α)
    let z : DysonUpperPair (c + 1) → ℂ := fun p ↦ if h : p.snd.1 < c then
      z₀ ⟨⟨p.fst.1, lt_trans p.lt h⟩, ⟨p.snd.1, h⟩, p.lt⟩ else r (Sum.inl ⟨p.fst.1,
        lt_of_lt_of_le p.lt (Nat.le_of_lt_succ p.snd.isLt)⟩)
    let w : DysonUpperPair (c + 1) → ℂ := fun p ↦ if h : p.snd.1 < c then
      w₀ ⟨⟨p.fst.1, lt_trans p.lt h⟩, ⟨p.snd.1, h⟩, p.lt⟩ else r (Sum.inr ⟨p.fst.1,
        lt_of_lt_of_le p.lt (Nat.le_of_lt_succ p.snd.isLt)⟩)
    refine ⟨d, z, w, fun i ↦ Fin.lastCases (by simpa [d] using sqrt_pos.mpr hα)
      (fun j ↦ by simpa [d] using hd₀ j) i, ?_⟩
    let L := qBlk (mkL d z) (mkSL w)
    have hL_cast : ∀ (a : Fin c ⊕ Fin c) (x : Fin c),
        L (ι a) (Sum.inl x.castSucc) = L₀ a (Sum.inl x) ∧
        L (ι a) (Sum.inr x.castSucc) = L₀ a (Sum.inr x) := fun a x ↦ by
      cases a with
      | inl a => exact ⟨mkL_snoc d₀ (Real.sqrt α) z₀ (fun j ↦ r (Sum.inl j)) a x,
          mkSL_snoc w₀ (fun j ↦ r (Sum.inr j)) a x⟩
      | inr a => exact ⟨congrArg (fun t ↦ -star t) (mkSL_snoc w₀ (fun j ↦ r (Sum.inr j)) a x),
          congrArg star (mkL_snoc d₀ (Real.sqrt α) z₀ (fun j ↦ r (Sum.inl j)) a x)⟩
    have hL_c0 : ∀ a : Fin c ⊕ Fin c,
        L (ι a) (Sum.inl (Fin.last c)) = 0 ∧ L (ι a) (Sum.inr (Fin.last c)) = 0 := by
      rintro (a | a) <;> have hlt := Fin.castSucc_lt_last a <;>
        simp [L, ι, qBlk, mkL, mkSL, ne_of_lt hlt, not_lt_of_gt hlt]
    have hL_lr : ∀ x : Fin c, L (Sum.inl (Fin.last c)) (Sum.inl x.castSucc) = r (Sum.inl x) ∧
        L (Sum.inl (Fin.last c)) (Sum.inr x.castSucc) = r (Sum.inr x) := fun x ↦
      have hlt := Fin.castSucc_lt_last x
      ⟨by simp [L, qBlk, mkL, ne_of_gt hlt, hlt, z], by simp [L, qBlk, mkSL, hlt, w]⟩
    have hL_ld : L (Sum.inl (Fin.last c)) (Sum.inl (Fin.last c)) = (Real.sqrt α : ℂ) ∧
        L (Sum.inl (Fin.last c)) (Sum.inr (Fin.last c)) = 0 :=
      ⟨by simp [L, qBlk, mkL, d], by simp [L, qBlk, mkSL]⟩
    have hA_sub : ∀ a b : Fin c ⊕ Fin c, (L * Lᴴ) (ι a) (ι b) = H (ι a) (ι b) := fun a b ↦ by
      simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        (hL_c0 a).1, (hL_c0 a).2, (hL_c0 b).1, (hL_c0 b).2, star_zero, mul_zero, add_zero,
        fun x ↦ (hL_cast a x).1, fun x ↦ (hL_cast a x).2, fun x ↦ (hL_cast b x).1,
        fun x ↦ (hL_cast b x).2]
      simpa [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type, H₀] using
        congrFun (congrFun hL₀_eq a) b
    have hA_row : ∀ b : Fin c ⊕ Fin c,
        (L * Lᴴ) (Sum.inl (Fin.last c)) (ι b) = H (Sum.inl (Fin.last c)) (ι b) := fun b ↦ by
      simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        (hL_c0 b).1, (hL_c0 b).2, star_zero, mul_zero, add_zero, fun x ↦ (hL_lr x).1,
        fun x ↦ (hL_lr x).2, fun x ↦ (hL_cast b x).1, fun x ↦ (hL_cast b x).2]
      simpa [vecMul, dotProduct, conjTranspose_apply, Fintype.sum_sum_type,
        v] using congrFun hr_mul b
    have hA_diag :
        (L * Lᴴ) (Sum.inl (Fin.last c)) (Sum.inl (Fin.last c)) =
          H (Sum.inl (Fin.last c)) (Sum.inl (Fin.last c)) := by
      simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
        hL_ld.1, hL_ld.2, star_zero, mul_zero, add_zero, fun x ↦ (hL_lr x).1, fun x ↦ (hL_lr x).2]
      rw [sqrt_mul_star_of_pos hpos]; simp only [dotProduct, Pi.star_apply,
        Fintype.sum_sum_type]; ring
    have hM1_qb : L * Lᴴ = qBlk (L * Lᴴ).toBlocks₁₁ (L * Lᴴ).toBlocks₁₂ := by
      rw [show L * Lᴴ = qBlk _ _ from qBlk_ct _ _]; rfl
    have hM1_h := Matrix.isHermitian_mul_conjTranspose_self L
    have hM1_sk := qBlk_skew hM1_h hM1_qb; have hM2_sk := qBlk_skew hH.isHermitian hHqb
    have h11 : (L * Lᴴ).toBlocks₁₁ = H.toBlocks₁₁ := by
      ext i j; refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
      · exact hA_diag
      · exact hA_row (Sum.inl b)
      · change (L * Lᴴ) (Sum.inl a.castSucc) (Sum.inl (Fin.last c)) =
          H (Sum.inl a.castSucc) (Sum.inl (Fin.last c))
        rw [← congrFun (congrFun hM1_h.eq (Sum.inl a.castSucc)) (Sum.inl (Fin.last c)),
          ← congrFun (congrFun hH.isHermitian.eq (Sum.inl a.castSucc)) (Sum.inl (Fin.last c))]
        simpa [conjTranspose_apply, ι] using congrArg star (hA_row (Sum.inl a))
      · exact hA_sub (Sum.inl a) (Sum.inl b)
    have h12 : (L * Lᴴ).toBlocks₁₂ = H.toBlocks₁₂ := by
      ext i j; refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
      · rw [skew_diag hM1_sk (Fin.last c), skew_diag hM2_sk (Fin.last c)]
      · exact hA_row (Sum.inr b)
      · rw [skew_swap hM1_sk (Fin.last c) a.castSucc, skew_swap hM2_sk (Fin.last c) a.castSucc]
        exact congrArg Neg.neg (hA_row (Sum.inr a))
      · exact hA_sub (Sum.inl a) (Sum.inr b)
    rw [hM1_qb, h11, h12, ← hHqb]

private lemma reindex_mul_ct_eq {m n : Type} [Fintype m] [Fintype n]
    (e : m ≃ n) {L : Matrix m m ℂ} {M : Matrix n n ℂ} (hL : L * Lᴴ = M.submatrix e e) :
    reindex e e L * (reindex e e L)ᴴ = M := by
  classical
  rw [conjTranspose_reindex, ← coe_reindexAlgEquiv ℂ ℂ e, ← map_mul, coe_reindexAlgEquiv, hL]
  ext i j; simp

/-- The image of `dysonCholeskyDomain β c` under `dysonCholeskyMap β c` is precisely the open
positive-definite cone of `DysonHermMatrix β c` pulled back to lower-triangular coordinates. -/
theorem dysonCholeskyMap_image_domain (β : DysonIndex) (c : ℕ) :
    dysonCholeskyMap β c '' dysonCholeskyDomain β c =
      (dysonLowerCoordEquiv β c).symm ⁻¹' {ρ : DysonHermMatrix β c | ρ.1.PosDef} := by
  ext y; constructor
  · rintro ⟨u, hu, rfl⟩
    change ((dysonLowerCoordEquiv β c).symm (dysonCholeskyMap β c u)).1.PosDef
    rw [dysonLowerCoordEquiv_symm_dysonCholeskyMap]; exact choleskyHerm_posDef β c hu
  · intro hy; let ρ : DysonHermMatrix β c := (dysonLowerCoordEquiv β c).symm y
    suffices ∃ u ∈ dysonCholeskyDomain β c, dysonCholeskyHerm β c u = ρ by
      obtain ⟨u, hu, hEq⟩ := this; exact ⟨u, hu, by simp [dysonCholeskyMap, hEq, ρ]⟩
    rcases β.eq_cases with rfl | rfl | rfl
    · let e := scalEquiv gamma2_orthogonal c
      obtain ⟨d, l, hd, hl_real, hL⟩ := ex_mkL_posDef (hy.submatrix e.injective)
      let u : DysonCholeskyIndex orthogonal c → ℝ :=
        fun | Sum.inl i => d i | Sum.inr (p, _) => (l p).re
      refine ⟨u, fun | Sum.inl i, _ => hd i | Sum.inr _, _ => trivial, Subtype.ext ?_⟩
      dsimp only [dysonCholeskyHerm]; rw [cholMat_1, cholMat1, show uDiag u = d from rfl,
        show uReal u = l from funext fun p ↦ Complex.ext rfl (hl_real (orth_real ρ).2 p).symm]
      exact reindex_mul_ct_eq e hL
    · let e := scalEquiv gamma2_unitary c
      obtain ⟨d, l, hd, _, hL⟩ := ex_mkL_posDef (hy.submatrix e.injective)
      let u : DysonCholeskyIndex unitary c → ℝ := fun
        | Sum.inl i => d i | Sum.inr (p, q) => if q.1 = 0 then (l p).re else (l p).im
      refine ⟨u, fun | Sum.inl i, _ => hd i | Sum.inr _, _ => trivial, Subtype.ext ?_⟩
      dsimp only [dysonCholeskyHerm]; rw [cholMat_2, cholMat2, show uDiag u = d from rfl,
        show uC ⟨0, by decide⟩ ⟨1, by decide⟩ u = l from funext fun p ↦ by simp [u, uC]]
      exact reindex_mul_ct_eq e hL
    · obtain ⟨_, hMJ, _, _, _⟩ := symp_blks ρ
      obtain ⟨d, z, w, hd, hL⟩ := ex_qBlk_posDef (hy.submatrix (sympEquiv c).injective) hMJ
      let u : DysonCholeskyIndex symplectic c → ℝ := fun
        | Sum.inl i => d i | Sum.inr (p, q) => match q.1 with
          | 0 => (z p).re | 1 => (z p).im | 2 => (w p).re | _ => (w p).im
      refine ⟨u, fun | Sum.inl i, _ => hd i | Sum.inr _, _ => trivial, Subtype.ext ?_⟩
      dsimp only [dysonCholeskyHerm]; rw [cholMat_4, cholMat4, show uDiag u = d from rfl,
        show uC ⟨0, by decide⟩ ⟨1, by decide⟩ u = z from funext fun p ↦ by simp [u, uC],
        show uC ⟨2, by decide⟩ ⟨3, by decide⟩ u = w from funext fun p ↦ by simp [u, uC]]
      exact reindex_mul_ct_eq (sympEquiv c) hL

/-! ### Section 4: Lower-Triangular Jacobian Determinant -/

/-- The Dyson Cholesky coordinate map `dysonCholeskyMap β c` is everywhere real differentiable. -/
@[fun_prop]
theorem differentiable_dysonCholeskyMap (β : DysonIndex) (c : ℕ) :
    Differentiable ℝ (dysonCholeskyMap β c) := by
  have hc : ∀ idx : DysonCholeskyIndex β c,
      Differentiable ℝ (fun u : DysonCholeskyIndex β c → ℝ ↦ u idx) :=
    fun idx ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) idx).differentiable
  refine differentiable_pi.mpr fun | Sum.inl r => ?_ | Sum.inr (p, q) => ?_
  · rw [show (fun u ↦ dysonCholeskyMap β c u (Sum.inl r)) = fun u ↦ u (Sum.inl r) ^ 2 +
      ∑ m : Fin c, if h : m < r then ∑ q' : Fin (β : ℕ), u (Sum.inr (⟨m, r, h⟩, q')) ^ 2
        else 0 from funext fun u ↦ dysonCholeskyMap_inl β c u r]
    refine ((hc _).pow 2).add (Differentiable.fun_sum fun m _ ↦ ?_)
    split_ifs <;> [exact Differentiable.fun_sum fun _ _ ↦ (hc _).pow 2;
      exact differentiable_const 0]
  · obtain ⟨R, hR, _, hReq⟩ := dysonCholeskyMap_inr_decomp β c p q
    rw [show (fun u ↦ dysonCholeskyMap β c u (Sum.inr (p, q))) =
      fun u ↦ u (Sum.inl p.fst) * u (Sum.inr (p, q)) + R u from funext hReq]
    exact ((hc _).mul (hc _)).add hR

private def lexKey (β : DysonIndex) (c : ℕ) : DysonCholeskyIndex β c → ℕ ×ₗ ℕ ×ₗ ℕ
  | Sum.inl j => toLex (j.1, toLex (0, 0))
  | Sum.inr (p, q) => toLex (p.fst.1, toLex (p.snd.1 + 1, q.1))

private lemma choleskyLexKey_injective (β : DysonIndex) (c : ℕ) :
    Function.Injective (lexKey β c) := by
  rintro (i | ⟨⟨j₁, k₁, _⟩, q₁⟩) (i' | ⟨⟨j₂, k₂, _⟩, q₂⟩) h <;>
    simp only [lexKey, toLex_inj, Prod.mk.injEq] at h
  · exact congrArg Sum.inl (Fin.ext h.1)
  · omega
  · omega
  · exact congrArg Sum.inr (Prod.ext
      (DysonUpperPair.ext (Fin.ext h.1) (Fin.ext (Nat.succ.inj h.2.1))) (Fin.ext h.2.2))

private lemma fderiv_eq_deriv (β : DysonIndex) (c : ℕ)
    {f : (DysonCholeskyIndex β c → ℝ) → (DysonCholeskyIndex β c → ℝ)}
    {u : DysonCholeskyIndex β c → ℝ}
    (hf : DifferentiableAt ℝ f u) (i j : DysonCholeskyIndex β c) :
    fderiv ℝ f u (Pi.single j 1) i = deriv (fun t : ℝ ↦ f (Function.update u j t) i) (u j) := by
  let γ : ℝ → (DysonCholeskyIndex β c → ℝ) := fun t ↦ u + (t - u j) • Pi.single j 1
  have hγ_eq : ∀ t, γ t = Function.update u j t := fun t ↦ by
    ext k; by_cases hk : k = j <;> [(subst hk; simp [γ]); simp [γ, Function.update, hk]]
  have hγ_deriv : HasDerivAt γ (Pi.single j 1) (u j) := by
    simpa [γ] using (((hasDerivAt_id (u j)).sub_const (u j)).smul_const
      (Pi.single j (1 : ℝ))).const_add u
  have h1 : HasFDerivAt f (fderiv ℝ f u) (γ (u j)) :=
    (by simp [γ] : γ (u j) = u).symm ▸ hf.hasFDerivAt
  have hproj : HasDerivAt (fun t ↦ f (γ t) i) (fderiv ℝ f u (Pi.single j 1) i) (u j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      (u j) (h1.comp_hasDerivAt (u j) hγ_deriv)
  simpa [hγ_eq] using hproj.deriv.symm

/-- Exact absolute Jacobian determinant of `dysonCholeskyMap β c` on `dysonCholeskyDomain β c`:
$|\det D\Phi_\beta(u)| = 2^c \prod_{j=0}^{c-1} u_j^{1 + \beta(c - 1 - j)}$. -/
theorem abs_det_fderiv_dysonCholeskyMap (β : DysonIndex) (c : ℕ)
    {u : DysonCholeskyIndex β c → ℝ} (hu : u ∈ dysonCholeskyDomain β c) :
    |(fderiv ℝ (dysonCholeskyMap β c) u).det| =
      (2 : ℝ) ^ c * ∏ j : Fin c, u (Sum.inl j) ^ (1 + (β : ℕ) * (c - 1 - j.1)) := by
  let b := Pi.basisFun ℝ (DysonCholeskyIndex β c)
  let M := LinearMap.toMatrix b b (fderiv ℝ (dysonCholeskyMap β c) u).toLinearMap
  have hM_entry : ∀ i j, M i j =
      deriv (fun t : ℝ ↦ dysonCholeskyMap β c (Function.update u j t) i) (u j) := fun i j ↦ by
    rw [show M i j = (fderiv ℝ (dysonCholeskyMap β c) u (Pi.single j 1)) i by simp [M, b]]
    exact fderiv_eq_deriv β c (differentiable_dysonCholeskyMap β c u) i j
  have htri : M.BlockTriangular (fun idx ↦ OrderDual.toDual (lexKey β c idx)) := by
    intro i j hij; have hlt : lexKey β c i < lexKey β c j := hij
    have hcol_le : (ofLex (lexKey β c i)).1 ≤ (ofLex (lexKey β c j)).1 := by
      rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, _⟩ <;> omega
    rw [hM_entry i j]
    suffices ∀ t, dysonCholeskyMap β c (Function.update u j t) i = dysonCholeskyMap β c u i by
      simp_rw [this]; exact deriv_const (u j) _
    intro t; rcases i with r | ⟨p, q⟩
    · rw [dysonCholeskyMap_inl, dysonCholeskyMap_inl,
        Function.update_of_ne (fun h ↦ by subst h; exact lt_irrefl _ hlt)]
      congr 1; refine sum_congr rfl fun m _ ↦ ?_; split_ifs with hmr
      · exact sum_congr rfl fun q' _ ↦ by
          rw [Function.update_of_ne (fun h ↦ by
            subst h; simp only [lexKey, ofLex_toLex] at hcol_le
            exact absurd hmr (not_lt_of_ge hcol_le))]
      · rfl
    · obtain ⟨R, _, hRdep, hReq⟩ := dysonCholeskyMap_inr_decomp β c p q; rw [hReq, hReq]
      have hne1 : Sum.inl p.fst ≠ j := fun h ↦ by
        subst h; rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨_, h2⟩
        · simp [lexKey] at h1
        · rcases Prod.Lex.lt_iff.mp h2 with h3 | ⟨h3, _⟩ <;> simp [lexKey] at h3
      rw [Function.update_of_ne hne1,
        Function.update_of_ne (fun h ↦ by subst h; exact lt_irrefl _ hlt)]
      congr 1; refine hRdep _ _ fun m r hmr q' hmj ↦ Function.update_of_ne (fun h ↦ by
        subst h; simp only [lexKey, ofLex_toLex] at hcol_le
        exact absurd hmj (not_lt_of_ge hcol_le)) _ _
  have hdiag_inl : ∀ r : Fin c, M (Sum.inl r) (Sum.inl r) = 2 * u (Sum.inl r) := fun r ↦ by
    rw [hM_entry,
      show (fun t : ℝ ↦ dysonCholeskyMap β c (Function.update u (Sum.inl r) t) (Sum.inl r)) =
        fun t ↦ t ^ 2 + ∑ m : Fin c, if h : m < r then
          ∑ q' : Fin (β : ℕ), u (Sum.inr (⟨m, r, h⟩, q')) ^ 2 else 0 from
      funext fun t ↦ by rw [dysonCholeskyMap_inl, Function.update_self]; rfl,
      ((hasDerivAt_pow 2 (u (Sum.inl r))).add_const _).deriv]; norm_num
  have hdiag_inr : ∀ (p : DysonUpperPair c) (q : Fin (β : ℕ)),
      M (Sum.inr (p, q)) (Sum.inr (p, q)) = u (Sum.inl p.fst) := fun p q ↦ by
    rw [hM_entry]; obtain ⟨R, _, hRdep, hReq⟩ := dysonCholeskyMap_inr_decomp β c p q
    rw [show (fun t : ℝ ↦
        dysonCholeskyMap β c (Function.update u (Sum.inr (p, q)) t) (Sum.inr (p, q))) =
        fun t ↦ u (Sum.inl p.fst) * t + R u from funext fun t ↦ by
      rw [hReq, Function.update_of_ne (by simp), Function.update_self]; congr 1
      refine hRdep _ _ fun m r hmr q' hmj ↦ Function.update_of_ne (fun h ↦
        ne_of_lt hmj (congrArg (fun x : DysonUpperPair c × Fin (β : ℕ) ↦ x.1.fst)
          (Sum.inr.inj h))) _ _,
      (((hasDerivAt_id' (u (Sum.inr (p, q)))).const_mul (u (Sum.inl p.fst))).add_const _).deriv,
      mul_one]
  have hdet_eq : (fderiv ℝ (dysonCholeskyMap β c) u).det =
      (2 : ℝ) ^ c * ∏ j : Fin c, u (Sum.inl j) ^ (1 + (β : ℕ) * (c - 1 - j.1)) := by
    change LinearMap.det (fderiv ℝ (dysonCholeskyMap β c) u).toLinearMap = _
    rw [← LinearMap.det_toMatrix b]; change M.det = _
    rw [htri.det_eq_prod_diag (OrderDual.toDual.injective.comp (choleskyLexKey_injective β c)),
      Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp_rw [hdiag_inl, hdiag_inr, prod_mul_distrib, prod_const, Finset.card_univ, Fintype.card_fin]
    have hoff : (∏ p : DysonUpperPair c, u (Sum.inl p.fst) ^ (β : ℕ)) =
        ∏ j : Fin c, u (Sum.inl j) ^ ((β : ℕ) * (c - 1 - j.1)) := by
      rw [Fintype.prod_equiv (dysonUpperPairEquiv c) _ (fun s ↦ u (Sum.inl s.1) ^ (β : ℕ))
        (fun p ↦ by rw [dysonUpperPairEquiv_apply_fst]), Fintype.prod_sigma]
      exact prod_congr rfl fun j _ ↦ by
        dsimp only; rw [prod_const, Finset.card_univ, Fintype.card_coe, Fin.card_Ioi, ← pow_mul]
    rw [hoff, mul_assoc, ← prod_mul_distrib]
    congr 1; exact prod_congr rfl fun j _ ↦ by rw [pow_add, pow_one]
  have hpos : ∀ j : Fin c, 0 < u (Sum.inl j) := fun j ↦ by
    rw [dysonCholeskyDomain_eq_pi] at hu; exact hu (Sum.inl j) (Set.mem_univ _)
  rw [hdet_eq, abs_of_pos (mul_pos (by positivity) (prod_pos fun j _ ↦ pow_pos (hpos j) _))]

end PaperLib.ProbabilityTheory

