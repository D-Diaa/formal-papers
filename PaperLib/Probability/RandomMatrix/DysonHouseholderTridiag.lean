module

public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import PaperLib.Probability.RandomMatrix.DysonHouseholderStep
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Chi.Basic

import PaperLib.Probability.RandomMatrix.DysonSpectral
import PaperLib.Probability.RandomMatrix.MatrixBessel
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Topology.Instances.Matrix
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Dyson Householder Tridiagonalization and Dumitriu--Edelman Law

Unified Householder tridiagonalization and Dumitriu--Edelman eigenvalue law for Gaussian Dyson
ensembles across all classical symmetry indices $\beta \in \{1, 2, 4\}$ (GOE, GUE, GSE), built
upon the spectral, Gaussian-measure, and single-column Householder reflection foundations in
`PaperLib.Probability.RandomMatrix.DysonHouseholderStep`. All results rely only on standard
Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.dysonRealSymmTridiag`: the $(m + 1) \times (m + 1)$ real symmetric
  tridiagonal matrix with diagonal entries `a : Fin (m + 1) → ℝ` and sub/superdiagonal entries
  `b : Fin m → ℝ`.

## Main results

* `PaperLib.ProbabilityTheory.dysonRealSymmTridiag_diag` and
  `PaperLib.ProbabilityTheory.isHermitian_dysonRealSymmTridiag`: diagonal evaluation and
  Hermitian (real symmetric) structure of `dysonRealSymmTridiag`.
* `PaperLib.ProbabilityTheory.map_dysonHermEigenvalues_dysonGaussianMeasure`: the
  Dumitriu--Edelman tridiagonal eigenvalue law for all classical Gaussian Dyson ensembles
  $\beta \in \{1, 2, 4\}$ (GOE, GUE, GSE).

## References

* I. Dumitriu and A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830--5847.
* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier/Academic
  Press, Amsterdam, 2004.
* P. J. Forrester, *Log-Gases and Random Matrices*, London Mathematical Society Monographs
  Series 34, Princeton University Press, Princeton, NJ, 2010.
-/

public section

noncomputable section

open Filter MeasureTheory Measure Set TauCeti.Probability Topology
open Matrix (fromBlocks reindex diagonal vecMulVec)
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory
open DysonIndex (orthogonal unitary symplectic)

private abbrev DysonMat (β : DysonIndex) (N : ℕ) :=
  Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ

/-! ### Section 1: Real Symmetric Tridiagonal Matrices and Block-Lifting -/

/-- The $(m + 1) \times (m + 1)$ real symmetric tridiagonal matrix with diagonal entries `a` and
sub/superdiagonal entries `b`. -/
def dysonRealSymmTridiag (m : ℕ) (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j then a i else if h : i.1 + 1 = j.1 then b ⟨i.1, by omega⟩
    else if h' : j.1 + 1 = i.1 then b ⟨j.1, by omega⟩ else 0

/-- Definitional expansion of `dysonRealSymmTridiag`. -/
theorem dysonRealSymmTridiag_def (m : ℕ) (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) :
    dysonRealSymmTridiag m a b = Matrix.of fun i j ↦
      if i = j then a i else if h : i.1 + 1 = j.1 then b ⟨i.1, by omega⟩
      else if h' : j.1 + 1 = i.1 then b ⟨j.1, by omega⟩ else 0 := by
  rfl

/-- Diagonal entries of `dysonRealSymmTridiag m a b` equal `a i`. -/
@[simp] theorem dysonRealSymmTridiag_diag (m : ℕ) (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ)
    (i : Fin (m + 1)) : dysonRealSymmTridiag m a b i i = a i := by
  simp [dysonRealSymmTridiag_def]

/-- Every real symmetric tridiagonal matrix `dysonRealSymmTridiag m a b` is Hermitian. -/
theorem isHermitian_dysonRealSymmTridiag (m : ℕ) (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) :
    (dysonRealSymmTridiag m a b).IsHermitian := by
  change (dysonRealSymmTridiag m a b)ᴴ = dysonRealSymmTridiag m a b; ext i j
  simp only [dysonRealSymmTridiag_def, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte]
    by_cases h1 : i.1 + 1 = j.1
    · simp [h1, show ¬ (j.1 + 1 = i.1) by omega]
    · by_cases h2 : j.1 + 1 = i.1 <;> simp [h1, h2]

private def liftSymm (β : DysonIndex) (n : ℕ) (T : Matrix (Fin n) (Fin n) ℝ)
    (hT : T.IsHermitian) : DysonHermMatrix β n :=
  let TC : Matrix (Fin n) (Fin n) ℂ := T.map Complex.ofRealHom
  have hTt : Tᵀ = T := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hT.eq
  have hTCt : TCᵀ = TC := Matrix.ext fun i j ↦ congrArg Complex.ofReal (congrFun (congrFun hTt i) j)
  have hTCh : TCᴴ = TC := Matrix.ext fun i j ↦ by
    simpa [TC, Matrix.conjTranspose_apply] using
      congrArg Complex.ofReal (congrFun (congrFun hTt i) j)
  match β with
  | ⟨1, _⟩ =>
    let e : Fin n ≃ Fin (orthogonal.gamma2 * n) :=
      (finCongr (by rw [DysonIndex.gamma2_orthogonal, one_mul])).symm
    ⟨reindex e e TC, mem_dysonHermSubmodule_iff.mpr
      ⟨by change (reindex e e TC)ᴴ = _; rw [Matrix.conjTranspose_reindex, hTCh],
       (isDysonSelfDual_orthogonal_iff _).mpr (by rw [Matrix.transpose_reindex, hTCt])⟩⟩
  | ⟨2, _⟩ =>
    let e : Fin n ≃ Fin (unitary.gamma2 * n) :=
      (finCongr (by rw [DysonIndex.gamma2_unitary, one_mul])).symm
    ⟨reindex e e TC, mem_dysonHermSubmodule_iff.mpr
      ⟨by change (reindex e e TC)ᴴ = _; rw [Matrix.conjTranspose_reindex, hTCh],
       isDysonSelfDual_unitary _⟩⟩
  | ⟨4, _⟩ =>
    let e4 : Fin n ⊕ Fin n ≃ Fin (symplectic.gamma2 * n) :=
      (dysonSplitEquiv n).trans (finCongr (by rw [DysonIndex.gamma2_symplectic]))
    let B := fromBlocks TC 0 0 TC
    ⟨reindex e4 e4 B, mem_dysonHermSubmodule_iff.mpr ⟨by
      change (reindex e4 e4 B)ᴴ = _
      rw [Matrix.conjTranspose_reindex]; simp [B, Matrix.fromBlocks_conjTranspose, hTCh], by
      change IsDysonSelfDual symplectic n _; rw [isDysonSelfDual_symplectic_iff,
        Matrix.transpose_reindex, show Bᵀ = Matrix.J (Fin n) ℂ * B * (Matrix.J (Fin n) ℂ)ᵀ by
          simp [B, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hTCt],
        ← (show reindex e4 e4 (Matrix.J (Fin n) ℂ) = dysonSymplecticForm symplectic n by
          rw [dysonSymplecticForm_symplectic, dysonSymplecticJ_def]; ext _ _; rfl),
        ← Matrix.coe_reindexAlgEquiv ℂ ℂ e4, map_mul, map_mul, Matrix.coe_reindexAlgEquiv,
        Matrix.transpose_reindex]⟩⟩

private lemma dysonHermEigenvalues_liftSymm (β : DysonIndex) (n : ℕ)
    (T : Matrix (Fin n) (Fin n) ℝ) (hT : T.IsHermitian) :
    dysonHermEigenvalues β n (liftSymm β n T hT) =
      fun i ↦ hT.eigenvalues₀ (finCongr (Fintype.card_fin n).symm i) := by
  let r : Fin n → ℝ := fun i ↦ hT.eigenvalues₀ (finCongr (Fintype.card_fin n).symm i)
  have hT_cp : (T.map Complex.ofRealHom).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i : ℂ)) := by
    have h1 : T.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (hT.eigenvalues i)) := by
      simpa [RCLike.ofReal_real_eq_id] using hT.charpoly_eq
    have hperm : (List.ofFn hT.eigenvalues).Perm (List.ofFn r) := Multiset.coe_eq_coe.mp (by
      simpa [List.ofFn_eq_map] using (show (Finset.univ.val.map hT.eigenvalues : Multiset ℝ) =
        Finset.univ.val.map r by
        let e := finCongr (Fintype.card_fin n).symm
        rw [← Polynomial.roots_prod_X_sub_C_map, ← h1, hT.roots_charpoly_eq_eigenvalues₀,
          show (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).val =
            (Finset.univ : Finset (Fin n)).val.map e by simp, Multiset.map_map]; rfl))
    rw [Matrix.charpoly_map, show T.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i)) by
        rw [h1]; simp_rw [← Fin.prod_ofFn]
        simpa only [List.map_ofFn, Function.comp_def] using
          (hperm.map (fun x : ℝ ↦ Polynomial.X - Polynomial.C x)).prod_eq, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  refine dysonHermEigenvalues_eq_of_charpoly_dysonDiagBlock β n
    (fun _ _ hij ↦ hT.eigenvalues₀_antitone hij) _ ?_
  rw [charpoly_dysonDiagBlock_eq_pow, ← hT_cp]
  rcases β.eq_cases with rfl | rfl | rfl
  · exact (Matrix.charpoly_reindex _ _).trans (by rw [DysonIndex.gamma2_orthogonal, pow_one])
  · exact (Matrix.charpoly_reindex _ _).trans (by rw [DysonIndex.gamma2_unitary, pow_one])
  · exact (Matrix.charpoly_reindex _ _).trans (by
      rw [Matrix.charpoly_fromBlocks_zero₁₂, DysonIndex.gamma2_symplectic, sq])

/-! ### Section 2: Block Building, Gaussian Pushforward, and Column Householder Reduction -/

private def finSuccEquiv (n : ℕ) : Fin (n + 1) ≃ Fin 1 ⊕ Fin n where
  toFun := Fin.cases (Sum.inl 0) Sum.inr
  invFun := Sum.elim (fun _ ↦ 0) Fin.succ
  left_inv i := Fin.cases rfl (fun _ ↦ rfl) i
  right_inv
    | Sum.inl a => by rw [Fin.eq_zero a]; rfl
    | Sum.inr b => by simp [Fin.cases_succ]

private def spSplit (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (symplectic.gamma2 * k) :=
  (dysonSplitEquiv k).trans (finCongr (by rw [DysonIndex.gamma2_symplectic]))

private def sumSumSwap (n : ℕ) :
    (Fin 1 ⊕ Fin n) ⊕ (Fin 1 ⊕ Fin n) ≃ (Fin 1 ⊕ Fin 1) ⊕ (Fin n ⊕ Fin n) :=
  { toFun := fun | .inl (.inl a) => .inl (.inl a) | .inl (.inr b) => .inr (.inl b)
                 | .inr (.inl a) => .inl (.inr a) | .inr (.inr b) => .inr (.inr b)
    invFun := fun | .inl (.inl a) => .inl (.inl a) | .inl (.inr a) => .inr (.inl a)
                  | .inr (.inl b) => .inl (.inr b) | .inr (.inr b) => .inr (.inr b)
    left_inv := fun x ↦ by rcases x with (_ | _) | (_ | _) <;> rfl
    right_inv := fun x ↦ by rcases x with (_ | _) | (_ | _) <;> rfl }

local notation "Jsp" => dysonSymplecticForm symplectic

private def blkEquiv (β : DysonIndex) (n : ℕ) :
    Fin (β.gamma2 * (n + 1)) ≃ Fin (β.gamma2 * 1) ⊕ Fin (β.gamma2 * n) :=
  match β with
  | ⟨1, _⟩ | ⟨2, _⟩ => (finCongr (one_mul (n + 1))).trans ((finSuccEquiv n).trans
      (Equiv.sumCongr (finCongr (one_mul 1).symm) (finCongr (one_mul n).symm)))
  | ⟨4, _⟩ => (spSplit (n + 1)).symm.trans ((Equiv.sumCongr (finSuccEquiv n) (finSuccEquiv n)).trans
      ((sumSumSwap n).trans (Equiv.sumCongr (spSplit 1) (spSplit n))))

private lemma blkEquiv_1 (n : ℕ) : blkEquiv orthogonal n =
    (finCongr (by rw [DysonIndex.gamma2_orthogonal, one_mul])).trans ((finSuccEquiv n).trans
      (Equiv.sumCongr (finCongr (by rw [DysonIndex.gamma2_orthogonal, one_mul]))
        (finCongr (by rw [DysonIndex.gamma2_orthogonal, one_mul])))) := rfl

private lemma blkEquiv_2 (n : ℕ) : blkEquiv unitary n =
    (finCongr (by rw [DysonIndex.gamma2_unitary, one_mul])).trans ((finSuccEquiv n).trans
      (Equiv.sumCongr (finCongr (by rw [DysonIndex.gamma2_unitary, one_mul]))
        (finCongr (by rw [DysonIndex.gamma2_unitary, one_mul])))) := rfl

private lemma blkEquiv_4 (n : ℕ) : blkEquiv symplectic n = (spSplit (n + 1)).symm.trans
    ((Equiv.sumCongr (finSuccEquiv n) (finSuccEquiv n)).trans
      ((sumSumSwap n).trans (Equiv.sumCongr (spSplit 1) (spSplit n)))) := rfl

private lemma reindex_mul_self {α β' : Type*} [Fintype α] [Fintype β'] (e : α ≃ β')
    (A B : Matrix α α ℂ) : reindex e e A * reindex e e B = reindex e e (A * B) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun k ↦ A (e.symm i) k * B k (e.symm j))

private lemma reindex_sympSplitEquiv_J (k : ℕ) :
    reindex (spSplit k) (spSplit k) (Matrix.J (Fin k) ℂ) = Jsp k := by
  rw [dysonSymplecticForm_symplectic, dysonSymplecticJ_def]; ext _ _; rfl

private lemma dysonSymplecticForm_conjTranspose (k : ℕ) : (Jsp k)ᴴ = (Jsp k)ᵀ := by
  rw [← reindex_sympSplitEquiv_J k, Matrix.conjTranspose_reindex, Matrix.transpose_reindex]
  congr 1; ext a b; rcases a with _ | _ <;> rcases b with _ | _ <;> simp [Matrix.J,
    Matrix.one_apply]

private lemma dysonSymplecticForm_succ_eq_reindex (n : ℕ) :
    Jsp (n + 1) = reindex (blkEquiv symplectic n).symm (blkEquiv symplectic n).symm
      (fromBlocks (Jsp 1) 0 0 (Jsp n)) := by
  rw [← reindex_sympSplitEquiv_J (n + 1), ← reindex_sympSplitEquiv_J 1,
    ← reindex_sympSplitEquiv_J n, blkEquiv_4]
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.trans_apply]
  rcases (spSplit (n + 1)).symm i with a | a <;> rcases (spSplit (n + 1)).symm j with b | b <;>
    (refine Fin.cases ?_ (fun _ ↦ ?_) a <;> refine Fin.cases ?_ (fun _ ↦ ?_) b <;>
      simp [sumSumSwap, finSuccEquiv, Matrix.J, Matrix.one_apply, (Fin.succ_ne_zero _).symm])

private def blkDiag1 (β : DysonIndex) (n : ℕ) (U : DysonUnitaryGroup β n) :
    DysonUnitaryGroup β (n + 1) :=
  let e := blkEquiv β n
  let B : Matrix (Fin (β.gamma2 * 1) ⊕ Fin (β.gamma2 * n)) _ ℂ :=
    fromBlocks 1 0 0 (U : DysonMat β n)
  ⟨reindex e.symm e.symm B, DysonUnitaryGroup.mem_carrier_iff.mpr <|
    dysonUnitaryCarrier_def β (n + 1) ▸ ⟨by
      rw [Matrix.mem_unitaryGroup_iff, show star (reindex e.symm e.symm B) =
            reindex e.symm e.symm (star B) from Matrix.ext fun _ _ ↦ rfl, reindex_mul_self,
          show star B = fromBlocks 1 0 0 (star (U : DysonMat β n)) by
            simp [B, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose],
          show B * fromBlocks 1 0 0 (star (U : DysonMat β n)) = 1 by
            simp [B, Matrix.fromBlocks_multiply, DysonUnitaryGroup.mul_star_self U]]
      ext i j; simp [Matrix.reindex_apply, Matrix.one_apply], by
      rcases β.eq_cases with rfl | rfl | rfl
      · have hU := (dysonUnitaryCarrier_def orthogonal n ▸
          DysonUnitaryGroup.mem_carrier_iff.mp U.2).2
        simp only [DysonIndex.orthogonal_val, ↓reduceIte] at hU ⊢; ext i j
        simp only [B, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm]
        rcases e i with a | b <;> rcases e j with c | d
        · by_cases hac : a = c <;> simp [hac]
        · simp
        · simp
        · simpa [Matrix.map_apply] using congrFun (congrFun hU b) d
      · simp [DysonIndex.unitary_val]
      · have hU := (dysonUnitaryCarrier_def symplectic n ▸
          DysonUnitaryGroup.mem_carrier_iff.mp U.2).2
        simp only [DysonIndex.symplectic_val, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] at hU ⊢
        rw [dysonSymplecticForm_succ_eq_reindex n, Matrix.transpose_reindex, reindex_mul_self,
          reindex_mul_self]; congr 1
        simp only [B, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_one,
          Matrix.transpose_zero, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
          add_zero, zero_add, hU]⟩⟩

private def firstCol (β : DysonIndex) (m : ℕ) :
    Matrix (Fin (β.gamma2 * (m + 1))) (Fin (β.gamma2 * 1)) ℂ :=
  Matrix.of fun i j ↦ if blkEquiv β m i = Sum.inl j then 1 else 0

private lemma blkDiag1_mul_firstCol (β : DysonIndex) (m : ℕ) (W : DysonUnitaryGroup β m) :
    (blkDiag1 β m W : DysonMat β (m + 1)) * firstCol β m = firstCol β m := by
  let e := blkEquiv β m; ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm (Sum.inl j))]
  · simp only [firstCol, Matrix.of_apply, e, Equiv.apply_symm_apply, ↓reduceIte, mul_one]
    change fromBlocks (1 : Matrix (Fin (β.gamma2 * 1)) _ ℂ) 0 0 (W : DysonMat β m) (e i)
      (e (e.symm (Sum.inl j))) = _
    rw [Equiv.apply_symm_apply]; rcases e i with _ | _ <;> simp [Matrix.one_apply]
  · intro k _ hk; simp [firstCol, e,
      show e k ≠ Sum.inl j from fun h ↦ hk (by rw [← h, Equiv.symm_apply_apply])]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private def colBlk (β : DysonIndex) (n : ℕ) (v : Fin n × Fin β → ℝ) :
    Matrix (Fin (β.gamma2 * n)) (Fin (β.gamma2 * 1)) ℂ :=
  match β with
  | ⟨1, _⟩ => Matrix.of fun i _ ↦ (v (finCongr (one_mul n) i, ⟨0, Nat.zero_lt_one⟩) : ℂ)
  | ⟨2, _⟩ => Matrix.of fun i _ ↦
      ⟨v (finCongr (one_mul n) i, ⟨0, Nat.zero_lt_two⟩),
       v (finCongr (one_mul n) i, ⟨1, Nat.one_lt_two⟩)⟩
  | ⟨4, _⟩ => Matrix.of fun i j ↦ match (spSplit n).symm i, (spSplit 1).symm j with
      | Sum.inl k, Sum.inl _ => ⟨v (k, ⟨0, show 0 < 4 by decide⟩), v (k, ⟨1, show 1 < 4 by decide⟩)⟩
      | Sum.inr k, Sum.inl _ =>
          -star (⟨v (k, ⟨2, show 2 < 4 by decide⟩), v (k, ⟨3, show 3 < 4 by decide⟩)⟩ : ℂ)
      | Sum.inl k, Sum.inr _ => ⟨v (k, ⟨2, show 2 < 4 by decide⟩), v (k, ⟨3, show 3 < 4 by decide⟩)⟩
      | Sum.inr k, Sum.inr _ =>
          star (⟨v (k, ⟨0, show 0 < 4 by decide⟩), v (k, ⟨1, show 1 < 4 by decide⟩)⟩ : ℂ)

private lemma colBlk_1 (n : ℕ) (v : Fin n × Fin orthogonal → ℝ) (i j) :
    colBlk orthogonal n v i j =
      (v (finCongr (by rw [DysonIndex.gamma2_orthogonal, one_mul]) i, ⟨0, by simp⟩) : ℂ) := rfl

private lemma colBlk_2 (n : ℕ) (v : Fin n × Fin unitary → ℝ) (i j) :
    colBlk unitary n v i j =
      ⟨v (finCongr (by rw [DysonIndex.gamma2_unitary, one_mul]) i, ⟨0, by simp⟩),
       v (finCongr (by rw [DysonIndex.gamma2_unitary, one_mul]) i, ⟨1, by simp⟩)⟩ := rfl

private lemma colBlk_4 (n : ℕ) (v : Fin n × Fin symplectic → ℝ) (i j) :
    colBlk symplectic n v i j = match (spSplit n).symm i, (spSplit 1).symm j with
      | Sum.inl k, Sum.inl _ => ⟨v (k, ⟨0, by simp⟩), v (k, ⟨1, by simp⟩)⟩
      | Sum.inr k, Sum.inl _ => -star (⟨v (k, ⟨2, by simp⟩), v (k, ⟨3, by simp⟩)⟩ : ℂ)
      | Sum.inl k, Sum.inr _ => ⟨v (k, ⟨2, by simp⟩), v (k, ⟨3, by simp⟩)⟩
      | Sum.inr k, Sum.inr _ => star (⟨v (k, ⟨0, by simp⟩), v (k, ⟨1, by simp⟩)⟩ : ℂ) := rfl

private lemma trace_colBlk_g1 {β : DysonIndex} (hγ : β.gamma2 = 1) (n : ℕ) (z : Fin n → ℂ)
    (X : Matrix (Fin (β.gamma2 * n)) (Fin (β.gamma2 * 1)) ℂ)
    (hX : ∀ i j, X i j = z (finCongr (by rw [hγ, one_mul]) i)) :
    (Matrix.trace (Xᴴ * X)).re = ∑ k : Fin n, Complex.normSq (z k) := by
  let e : Fin (β.gamma2 * n) ≃ Fin n := finCongr (by rw [hγ, one_mul])
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_eq_single ⟨0, by rw [hγ]; omega⟩ (fun b _ hb ↦ absurd (Fin.ext (by
    have : b.1 < 1 := by simpa [hγ] using b.isLt
    omega)) hb) (fun h ↦ absurd (Finset.mem_univ _) h), ← Equiv.sum_comp e.symm]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [hX, e, Complex.normSq_apply]

private lemma trace_colBlk_conj_mul (β : DysonIndex) (n : ℕ) (v : Fin n × Fin β → ℝ) :
    (Matrix.trace ((colBlk β n v)ᴴ * colBlk β n v)).re =
      (β.gamma2 : ℝ) * ∑ p : Fin n × Fin β, v p ^ 2 := by
  rw [Fintype.sum_prod_type]
  rcases β.eq_cases with rfl | rfl | rfl
  · rw [trace_colBlk_g1 DysonIndex.gamma2_orthogonal n (fun k ↦ (v (k, ⟨0, by simp⟩) : ℂ))
      (colBlk orthogonal n v) (fun _ _ ↦ rfl), DysonIndex.gamma2_orthogonal, Nat.cast_one, one_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [show (Finset.univ : Finset (Fin orthogonal)) = {⟨0, by simp⟩} by decide]; simp [sq]
  · rw [trace_colBlk_g1 DysonIndex.gamma2_unitary n
      (fun k ↦ ⟨v (k, ⟨0, by simp⟩), v (k, ⟨1, by simp⟩)⟩) (colBlk unitary n v) (fun _ _ ↦ rfl),
      DysonIndex.gamma2_unitary, Nat.cast_one, one_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [show (Finset.univ : Finset (Fin unitary)) = {⟨0, by simp⟩, ⟨1, by simp⟩} by decide]
      simp [Complex.normSq_apply, sq]
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      DysonIndex.gamma2_symplectic, Nat.cast_ofNat]
    rw [← Equiv.sum_comp (spSplit 1), Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one,
      Complex.add_re, Complex.re_sum, Complex.re_sum, ← Equiv.sum_comp (spSplit n),
      ← Equiv.sum_comp (spSplit n), Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [show (Finset.univ : Finset (Fin symplectic)) =
      {⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩} by decide]
    simp only [colBlk_4, Equiv.symm_apply_apply, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Fin.mk.injEq, OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_singleton, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.neg_re, Complex.neg_im, sq]; ring

private lemma colBlk_sp_selfDual (n : ℕ) (v : Fin n × Fin symplectic → ℝ) :
    (colBlk symplectic n v).map star = Jsp n * colBlk symplectic n v * (Jsp 1)ᵀ := by
  let X := colBlk symplectic n v; change X.map star = Jsp n * X * (Jsp 1)ᵀ
  ext i j; rw [Matrix.map_apply, Matrix.mul_apply]
  have hinner : ∀ k, (Jsp n * X) i k = match (spSplit n).symm i, (spSplit 1).symm k with
      | Sum.inl r, Sum.inl _ => star (⟨v (r, ⟨2, by simp⟩), v (r, ⟨3, by simp⟩)⟩ : ℂ)
      | Sum.inr r, Sum.inl _ => (⟨v (r, ⟨0, by simp⟩), v (r, ⟨1, by simp⟩)⟩ : ℂ)
      | Sum.inl r, Sum.inr _ => -star (⟨v (r, ⟨0, by simp⟩), v (r, ⟨1, by simp⟩)⟩ : ℂ)
      | Sum.inr r, Sum.inr _ => (⟨v (r, ⟨2, by simp⟩), v (r, ⟨3, by simp⟩)⟩ : ℂ) := fun k ↦ by
    rw [Matrix.mul_apply, ← Equiv.sum_comp (spSplit n), Fintype.sum_sum_type,
      ← reindex_sympSplitEquiv_J n]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases (spSplit n).symm i with _ | _ <;> rcases hk : (spSplit 1).symm k with _ | _ <;>
      simp [X, colBlk_4, hk, Matrix.J, Matrix.one_apply]
  simp_rw [hinner]
  rw [← Equiv.sum_comp (spSplit 1), Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one,
    ← reindex_sympSplitEquiv_J 1, Matrix.transpose_reindex]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases hi : (spSplit n).symm i with _ | _ <;> rcases hj : (spSplit 1).symm j with a | a <;>
    (rw [Fin.eq_zero a]; simp [X, colBlk_4, hi, hj, Matrix.J])

private lemma blkEquiv_g1_eq_inl_iff {β : DysonIndex} (hγ : β.gamma2 = 1) (m : ℕ)
    (i : Fin (β.gamma2 * (m + 1))) (j : Fin (β.gamma2 * 1)) :
    blkEquiv β m i = Sum.inl j ↔ finCongr (by rw [hγ, one_mul]) i = (0 : Fin (m + 1)) := by
  obtain rfl : j = ⟨0, by rw [hγ]; omega⟩ := Fin.ext (by
    have : j.1 < 1 := by simpa [hγ] using j.isLt
    omega)
  rcases β.eq_cases with rfl | rfl | rfl
  · rw [blkEquiv_1]; simp only [Equiv.trans_apply, Equiv.sumCongr_apply]
    exact Fin.cases (by simp [finSuccEquiv]; rfl) (fun _ ↦ by simp [finSuccEquiv])
      (finCongr (by rw [DysonIndex.gamma2_orthogonal, one_mul]) i)
  · rw [blkEquiv_2]; simp only [Equiv.trans_apply, Equiv.sumCongr_apply]
    exact Fin.cases (by simp [finSuccEquiv]; rfl) (fun _ ↦ by simp [finSuccEquiv])
      (finCongr (by rw [DysonIndex.gamma2_unitary, one_mul]) i)
  · simp [DysonIndex.gamma2_symplectic] at hγ

private lemma colBlk_unit_eq (β : DysonIndex) (m : ℕ) (r : ℝ) :
    colBlk β (m + 1) (fun p ↦ if p = (0, ⟨0, β.pos⟩) then r else 0) = (r : ℂ) • firstCol β m := by
  ext i j; rcases β.eq_cases with rfl | rfl | rfl
  · simp only [colBlk_1, firstCol, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, blkEquiv_g1_eq_inl_iff DysonIndex.gamma2_orthogonal]
    by_cases h0 : (finCongr (by rw [DysonIndex.gamma2_orthogonal, one_mul]) i : Fin (m + 1)) = 0
    · simp [h0]
    · simp only [finCongr_apply] at h0; split_ifs <;> simp_all
  · simp only [colBlk_2, firstCol, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, blkEquiv_g1_eq_inl_iff DysonIndex.gamma2_unitary]
    by_cases h0 : (finCongr (by rw [DysonIndex.gamma2_unitary, one_mul]) i : Fin (m + 1)) = 0
    · apply Complex.ext <;> simp [h0]
    · simp only [finCongr_apply] at h0; apply Complex.ext <;> (split_ifs <;> simp_all)
  · simp only [colBlk_4, firstCol, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    have he : blkEquiv symplectic m i = Sum.inl j ↔
        match (spSplit (m + 1)).symm i, (spSplit 1).symm j with
        | Sum.inl k, Sum.inl _ | Sum.inr k, Sum.inr _ => k = 0 | _, _ => False := by
      rw [blkEquiv_4]; simp only [Equiv.trans_apply]
      rcases (spSplit (m + 1)).symm i with k | k <;> rcases hj : (spSplit 1).symm j with a | a <;>
        (rw [Fin.eq_zero a, ← (spSplit 1).apply_symm_apply j, hj, Fin.eq_zero a]
         exact Fin.cases (by simp [finSuccEquiv, sumSumSwap])
           (fun _ ↦ by simp [finSuccEquiv, sumSumSwap, Fin.succ_ne_zero]) k)
    rcases hi : (spSplit (m + 1)).symm i with k | k <;>
      rcases hj : (spSplit 1).symm j with _ | _ <;>
      (simp only [hi, hj] at he; by_cases hk : k = 0 <;> (apply Complex.ext <;> simp [hk, he]))

private def blkBuild (β : DysonIndex) (n : ℕ)
    (p : ℝ × (Fin n × Fin β → ℝ) × DysonHermMatrix β n) : DysonHermMatrix β (n + 1) :=
  let e := blkEquiv β n; let X := colBlk β n p.2.1
  let B := fromBlocks ((p.1 : ℂ) • (1 : Matrix (Fin (β.gamma2 * 1)) _ ℂ)) Xᴴ X
    (p.2.2 : DysonMat β n)
  ⟨reindex e.symm e.symm B, mem_dysonHermSubmodule_iff.mpr ⟨by
    change (reindex e.symm e.symm B)ᴴ = _; rw [Matrix.conjTranspose_reindex]; congr 1
    simp [B, Matrix.fromBlocks_conjTranspose, p.2.2.isHermitian.eq], by
    rcases β.eq_cases with rfl | rfl | rfl
    · rw [isDysonSelfDual_orthogonal_iff, Matrix.transpose_reindex]; congr 1
      simp [B, Matrix.fromBlocks_transpose, show Xᴴ = Xᵀ from Matrix.ext fun _ _ ↦ by
          simp [X, colBlk_1, Matrix.conjTranspose_apply, Matrix.transpose_apply],
        (isDysonSelfDual_orthogonal_iff _).mp p.2.2.isDysonSelfDual]
    · exact isDysonSelfDual_unitary _
    · rw [isDysonSelfDual_symplectic_iff]
      have hX12 : (Xᴴ)ᵀ = Jsp n * X * (Jsp 1)ᵀ := by
        simpa [Matrix.conjTranspose_transpose] using colBlk_sp_selfDual n p.2.1
      have hX21 : Xᵀ = Jsp 1 * Xᴴ * (Jsp n)ᵀ := by
        have h1 := congrArg Matrix.conjTranspose hX12
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, show ((Xᴴ)ᵀ)ᴴ = Xᵀ from
            Matrix.ext fun _ _ ↦ by simp [Matrix.conjTranspose_apply, Matrix.transpose_apply],
          ← dysonSymplecticForm_conjTranspose 1, Matrix.conjTranspose_conjTranspose,
          dysonSymplecticForm_conjTranspose n, ← Matrix.mul_assoc] at h1; exact h1
      change (reindex e.symm e.symm B)ᵀ = _
      rw [Matrix.transpose_reindex, dysonSymplecticForm_succ_eq_reindex n,
        Matrix.transpose_reindex, reindex_mul_self, reindex_mul_self]; congr 1
      simp only [B, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, smul_zero,
        add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hX12, hX21,
        (show Jsp 1 * (Jsp 1)ᵀ = 1 by
          rw [dysonSymplecticForm_transpose, DysonIndex.symplectic_val]
          simp only [↓reduceIte, Matrix.mul_neg, dysonSymplecticForm_sq, DysonIndex.symplectic_val,
            neg_neg]), (isDysonSelfDual_symplectic_iff _).mp p.2.2.isDysonSelfDual]⟩⟩

private def blkBuildLin (β : DysonIndex) (n : ℕ) :
    ℝ × (Fin n × Fin β → ℝ) × DysonHermMatrix β n →ₗ[ℝ] DysonHermMatrix β (n + 1) where
  toFun := blkBuild β n
  map_add' p₁ p₂ := by
    have hX : colBlk β n (p₁.2.1 + p₂.2.1) = colBlk β n p₁.2.1 + colBlk β n p₂.2.1 := by
      ext i j; rcases β.eq_cases with rfl | rfl | rfl
      · simp [colBlk_1]
      · apply Complex.ext <;> simp [colBlk_2]
      · simp only [colBlk_4, Matrix.add_apply]
        rcases (spSplit n).symm i with _ | _ <;> rcases (spSplit 1).symm j with _ | _ <;>
          (apply Complex.ext <;> simp only [Pi.add_apply, Complex.add_re, Complex.add_im,
            Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
            neg_add])
    ext i j; simp only [blkBuild, Submodule.coe_add, Matrix.add_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Prod.fst_add, Prod.snd_add, hX,
      Matrix.conjTranspose_add, Complex.ofReal_add, add_smul]
    rcases blkEquiv β n i with _ | _ <;> rcases blkEquiv β n j with _ | _ <;> simp
  map_smul' c p := by
    have hX : colBlk β n (c • p.2.1) = (c : ℂ) • colBlk β n p.2.1 := by
      ext i j; rcases β.eq_cases with rfl | rfl | rfl
      · simp [colBlk_1]
      · apply Complex.ext <;> simp [colBlk_2]
      · simp only [colBlk_4, Matrix.smul_apply, smul_eq_mul]
        rcases (spSplit n).symm i with _ | _ <;> rcases (spSplit 1).symm j with _ | _ <;>
          (apply Complex.ext <;> simp [Pi.smul_apply])
    ext i j; simp only [blkBuild, RingHom.id_apply, SetLike.val_smul, Matrix.smul_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Prod.smul_fst, Prod.smul_snd,
      hX, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_eq_mul,
      Complex.ofReal_mul, mul_smul, Complex.real_smul]
    rcases blkEquiv β n i with _ | _ <;> rcases blkEquiv β n j with _ | _ <;>
      simp [Complex.real_smul]

private lemma blkBuild_conj_blkDiag1 (β : DysonIndex) (n : ℕ)
    (U : DysonUnitaryGroup β n) (a₀ : ℝ) (v v' : Fin n × Fin β → ℝ) (Hsub : DysonHermMatrix β n)
    (hv : (U : DysonMat β n) * colBlk β n v = colBlk β n v') :
    dysonConjLinearEquiv β (n + 1) (blkDiag1 β n U) (blkBuild β n (a₀, v, Hsub)) =
      blkBuild β n (a₀, v', dysonConjLinearEquiv β n U Hsub) := by
  let e := blkEquiv β n
  apply Subtype.ext; rw [dysonConjLinearEquiv_coe,
    show star (blkDiag1 β n U : DysonMat β (n + 1)) =
        reindex e.symm e.symm (fromBlocks 1 0 0 (star (U : DysonMat β n))) by
      rw [Matrix.star_eq_conjTranspose]; change (reindex e.symm e.symm _)ᴴ = _
      rw [Matrix.conjTranspose_reindex]
      simp [Matrix.fromBlocks_conjTranspose, Matrix.star_eq_conjTranspose]]
  change Matrix.reindexAlgEquiv ℂ ℂ e.symm _ * Matrix.reindexAlgEquiv ℂ ℂ e.symm _ *
      Matrix.reindexAlgEquiv ℂ ℂ e.symm _ = Matrix.reindexAlgEquiv ℂ ℂ e.symm _
  rw [← map_mul, ← map_mul]; congr 1
  simp [Matrix.fromBlocks_multiply, hv, dysonConjLinearEquiv_coe,
    show (colBlk β n v)ᴴ * star (U : DysonMat β n) = (colBlk β n v')ᴴ by
      rw [← hv, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose]]

private lemma trace_sq_blkBuild (β : DysonIndex) (n : ℕ)
    (a₀ : ℝ) (v : Fin n × Fin β → ℝ) (Hsub : DysonHermMatrix β n) :
    (Matrix.trace ((blkBuild β n (a₀, v, Hsub) : DysonMat β (n + 1)) *
      (blkBuild β n (a₀, v, Hsub) : DysonMat β (n + 1)))).re =
      (β.gamma2 : ℝ) * a₀ ^ 2 + 2 * (β.gamma2 : ℝ) * ∑ p : Fin n × Fin β, v p ^ 2 +
        (Matrix.trace ((Hsub : DysonMat β n) * (Hsub : DysonMat β n))).re := by
  let e := blkEquiv β n; let X := colBlk β n v
  let B := fromBlocks ((a₀ : ℂ) • (1 : Matrix (Fin (β.gamma2 * 1)) _ ℂ)) Xᴴ X (Hsub : DysonMat β n)
  rw [show Matrix.trace ((blkBuild β n (a₀, v, Hsub) : DysonMat β (n + 1)) *
        (blkBuild β n (a₀, v, Hsub) : DysonMat β (n + 1))) = Matrix.trace (B * B) by
      change Matrix.trace (Matrix.reindexAlgEquiv ℂ ℂ e.symm B *
        Matrix.reindexAlgEquiv ℂ ℂ e.symm B) = Matrix.trace (B * B)
      rw [← map_mul, Matrix.coe_reindexAlgEquiv]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl,
    show Matrix.trace (B * B) = (β.gamma2 : ℂ) * (a₀ : ℂ) ^ 2 + 2 * Matrix.trace (Xᴴ * X) +
        Matrix.trace ((Hsub : DysonMat β n) * (Hsub : DysonMat β n)) by
      rw [show Matrix.trace (B * B) = Matrix.trace (((a₀ : ℂ) • 1) * ((a₀ : ℂ) • 1) + Xᴴ * X) +
          Matrix.trace (X * Xᴴ + (Hsub : DysonMat β n) * (Hsub : DysonMat β n)) by
          simp only [B, Matrix.fromBlocks_multiply, Matrix.trace, Matrix.diag]
          rw [Fintype.sum_sum_type]; rfl,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm X Xᴴ,
        show Matrix.trace (((a₀ : ℂ) • (1 : Matrix (Fin (β.gamma2 * 1)) _ ℂ)) * ((a₀ : ℂ) • 1)) =
          (β.gamma2 : ℂ) * (a₀ : ℂ) ^ 2 by simp [Matrix.trace, Matrix.diag, sq]]; ring,
    Complex.add_re, Complex.add_re,
    show ((β.gamma2 : ℂ) * (a₀ : ℂ) ^ 2).re = (β.gamma2 : ℝ) * a₀ ^ 2 by rw [sq, sq]; simp,
    show (2 * Matrix.trace (Xᴴ * X)).re = 2 * (Matrix.trace (Xᴴ * X)).re by simp,
    trace_colBlk_conj_mul]; ring

private lemma realDimHerm_succ (β : DysonIndex) (n : ℕ) :
    1 + Fintype.card (Fin n × Fin β) + β.realDimHerm n = β.realDimHerm (n + 1) := by
  simp only [Fintype.card_prod, Fintype.card_fin, DysonIndex.realDimHerm_def, Nat.add_sub_cancel]
  have hmul : (n + 1) * n / 2 = n + n * (n - 1) / 2 := by
    cases n with
    | zero => simp
    | succ k =>
      rw [show (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
        Nat.add_mul_div_left _ _ two_pos, Nat.add_sub_cancel]; omega
  rw [hmul, mul_add]; ring

private def coordVar (β : DysonIndex) (N : ℕ) (i : Fin (β.realDimHerm N)) : ℝ≥0 :=
  ⟨(dysonHermTraceWeight β N i)⁻¹, inv_nonneg.mpr (dysonHermTraceWeight_pos β N i).le⟩

private def diagVar (β : DysonIndex) : ℝ≥0 := ⟨(β.gamma2 : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩

private def offVar (β : DysonIndex) : ℝ≥0 :=
  ⟨(2 * (β.gamma2 : ℝ))⁻¹, inv_nonneg.mpr (by positivity)⟩

private lemma map_dysonBlockBuild_prod_eq_dysonHermGaussianMeasure (β : DysonIndex) (n : ℕ) :
    ((gaussianReal 0 (diagVar β)).prod
      ((Measure.pi fun _ : Fin n × Fin β ↦ gaussianReal 0 (offVar β)).prod
        (dysonHermGaussianMeasure β n))).map (blkBuild β n) =
      dysonHermGaussianMeasure β (n + 1) := by
  let d := β.realDimHerm (n + 1); let I := (Fin 1 ⊕ (Fin n × Fin β)) ⊕ Fin (β.realDimHerm n)
  let eIdx : I ≃ Fin d := Fintype.equivFinOfCardEq (by
    simp only [I, Fintype.card_sum, Fintype.card_fin, d]; exact realDimHerm_succ β n)
  let unpack : (Fin d → ℝ) ≃ₗ[ℝ] ℝ × (Fin n × Fin β → ℝ) × (Fin (β.realDimHerm n) → ℝ) :=
    { toFun := fun x ↦ (x (eIdx (Sum.inl (Sum.inl 0))), fun q ↦ x (eIdx (Sum.inl (Sum.inr q))),
        fun j ↦ x (eIdx (Sum.inr j)))
      invFun := fun p i ↦ match eIdx.symm i with
        | Sum.inl (Sum.inl _) => p.1 | Sum.inl (Sum.inr q) => p.2.1 q | Sum.inr j => p.2.2 j
      left_inv := fun _ ↦ funext fun i ↦ by
        rcases h : eIdx.symm i with (a | _) | _ <;> [rw [Fin.eq_zero a] at h; skip; skip] <;>
          simp [eIdx.symm_apply_eq.mp h]
      right_inv := fun ⟨_, _, _⟩ ↦ by ext <;> simp
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := (DysonHermMatrix.coordEquiv β (n + 1)).toLinearMap ∘ₗ
    (blkBuildLin β n) ∘ₗ ((LinearEquiv.refl ℝ ℝ).prodCongr ((LinearEquiv.refl ℝ _).prodCongr
      (DysonHermMatrix.coordEquiv β n).symm)).toLinearMap ∘ₗ unpack.toLinearMap
  let w₁ : Fin d → ℝ := dysonHermTraceWeight β (n + 1)
  let w₂ : Fin d → ℝ := fun i ↦ match eIdx.symm i with
    | Sum.inl (Sum.inl _) => (β.gamma2 : ℝ) | Sum.inl (Sum.inr _) => 2 * (β.gamma2 : ℝ)
    | Sum.inr j => dysonHermTraceWeight β n j
  have hw₁ : ∀ i, 0 < w₁ i := dysonHermTraceWeight_pos β (n + 1)
  have hw₂ : ∀ i, 0 < w₂ i := fun i ↦ by
    have hg : (0 : ℝ) < β.gamma2 := Nat.cast_pos.mpr β.gamma2_pos
    dsimp only [w₂]; rcases eIdx.symm i with (_ | _) | j
    exacts [hg, by positivity, dysonHermTraceWeight_pos β n j]
  have hL_quad : ∀ x : Fin d → ℝ, ∑ i, w₁ i * (L x i) ^ 2 = ∑ i, w₂ i * (x i) ^ 2 := fun x ↦ by
    let p := unpack x
    let H := blkBuild β n (p.1, p.2.1, (DysonHermMatrix.coordEquiv β n).symm p.2.2)
    rw [show ∑ i : Fin d, w₁ i * (L x i) ^ 2 =
        (Matrix.trace ((H : DysonMat β (n + 1)) * (H : DysonMat β (n + 1)))).re by
      rw [DysonHermMatrix.trace_mul_eq_sum_coordEquiv, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change w₁ i * (DysonHermMatrix.coordEquiv β (n + 1) H i) ^ 2 = _
        simp only [Complex.ofReal_re, w₁]; ring,
      trace_sq_blkBuild, DysonHermMatrix.trace_mul_eq_sum_coordEquiv, Complex.re_sum,
      ← Equiv.sum_comp eIdx, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one]
    simp only [w₂, Equiv.symm_apply_apply, Complex.ofReal_re, p, unpack, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, ← Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let scaleE (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ Real.sqrt (w i) * x i
      invFun := fun y i ↦ (Real.sqrt (w i))⁻¹ * y.ofLp i
      map_add' := fun _ _ ↦ by ext _; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext _; simp [mul_left_comm]
      left_inv := fun _ ↦ funext fun i ↦ by simp [(Real.sqrt_pos.mpr (hw i)).ne']
      right_inv := fun _ ↦ by ext i; simp [(Real.sqrt_pos.mpr (hw i)).ne'] }
  let S₁ := scaleE w₁ hw₁; let S₂ := scaleE w₂ hw₂
  let Tlin := S₁.toLinearMap ∘ₗ L ∘ₗ S₂.symm.toLinearMap
  have hTnorm : ∀ x : EuclideanSpace ℝ (Fin d), ‖Tlin x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖Tlin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        show (∑ i : Fin d, ‖Tlin x i‖ ^ 2) = ∑ i : Fin d, w₁ i * (L (S₂.symm x) i) ^ 2 from
          Finset.sum_congr rfl fun i _ ↦ by
            change ‖Real.sqrt (w₁ i) * L (S₂.symm x) i‖ ^ 2 = _
            rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hw₁ i).le], hL_quad]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change w₂ i * ((Real.sqrt (w₂ i))⁻¹ * x.ofLp i) ^ 2 = _
        rw [Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt (hw₂ i).le,
          ← mul_assoc, mul_inv_cancel₀ (hw₂ i).ne', one_mul]
    nlinarith [norm_nonneg (Tlin x), norm_nonneg x]
  have hTinj : Function.Injective Tlin := (injective_iff_map_eq_zero _).mpr fun x hx ↦
    norm_eq_zero.mp (by rw [← hTnorm x, hx, norm_zero])
  let Tiso : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { LinearEquiv.ofBijective Tlin ⟨hTinj, LinearMap.injective_iff_surjective.mp hTinj⟩ with
      norm_map' := hTnorm }
  have hmap_sqrt : ∀ (w : Fin d → ℝ) (hw : ∀ i, 0 < w i),
      (Measure.pi fun i ↦ gaussianReal 0 (NNReal.mk (w i)⁻¹ (inv_nonneg.mpr (hw i).le))).map
        (scaleE w hw) = stdGaussian (EuclideanSpace ℝ (Fin d)) := fun w hw ↦ by
    have htoLp : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
      (WithLp.linearEquiv 2 ℝ _).symm.continuous_of_finiteDimensional.measurable
    have hmul_m : Measurable (fun (x : Fin d → ℝ) i ↦ Real.sqrt (w i) * x i) :=
      measurable_pi_iff.mpr fun i ↦ (continuous_const.mul (continuous_apply i)).measurable
    rw [show ⇑(scaleE w hw) = WithLp.toLp 2 ∘ (fun x i ↦ Real.sqrt (w i) * x i) from rfl,
      ← Measure.map_map htoLp hmul_m, Measure.pi_map_pi (f := fun i (t : ℝ) ↦ Real.sqrt (w i) * t)
        (fun _ ↦ (continuous_const.mul continuous_id).measurable.aemeasurable),
      show (fun i ↦ (gaussianReal 0 (NNReal.mk (w i)⁻¹ (inv_nonneg.mpr (hw i).le))).map
          (fun t : ℝ ↦ Real.sqrt (w i) * t)) = fun _ ↦ gaussianReal 0 1 from funext fun i ↦ by
        rw [gaussianReal_map_const_mul, mul_zero]; congr 1; apply Subtype.ext
        change (Real.sqrt (w i)) ^ 2 * (w i)⁻¹ = 1
        rw [Real.sq_sqrt (hw i).le, mul_inv_cancel₀ (hw i).ne'], map_pi_eq_stdGaussian]
  let v₂ : Fin d → ℝ≥0 := fun i ↦ ⟨(w₂ i)⁻¹, inv_nonneg.mpr (hw₂ i).le⟩
  let μ₂ := Measure.pi fun i ↦ gaussianReal 0 (v₂ i)
  have hL_map : μ₂.map L = Measure.pi fun i ↦ gaussianReal 0 (coordVar β (n + 1) i) := by
    have hS₁m : Measurable (⇑S₁ : (Fin d → ℝ) → _) := S₁.continuous_of_finiteDimensional.measurable
    have hS₁sm : Measurable (⇑S₁.symm : EuclideanSpace ℝ (Fin d) → _) :=
      S₁.symm.continuous_of_finiteDimensional.measurable
    have hcan := congrArg (Measure.map S₁.symm) (show (μ₂.map L).map S₁ =
        (Measure.pi fun i ↦ gaussianReal 0 (coordVar β (n + 1) i)).map S₁ by
      rw [Measure.map_map hS₁m L.continuous_of_finiteDimensional.measurable,
        show ⇑S₁ ∘ ⇑L = ⇑Tiso ∘ ⇑S₂ from funext fun x ↦ by
          change S₁ (L x) = Tlin (S₂ x); simp [Tlin],
        ← Measure.map_map (f := ⇑S₂) Tiso.continuous.measurable
          S₂.continuous_of_finiteDimensional.measurable]
      exact (congrArg (Measure.map Tiso) (hmap_sqrt w₂ hw₂)).trans
        ((stdGaussian_map Tiso).trans (hmap_sqrt w₁ hw₁).symm))
    rw [Measure.map_map hS₁sm hS₁m, Measure.map_map hS₁sm hS₁m,
      show (⇑S₁.symm ∘ ⇑S₁ : (Fin d → ℝ) → _) = id from funext S₁.symm_apply_apply,
      Measure.map_id, Measure.map_id] at hcan; exact hcan
  have hunpack_map : μ₂.map unpack = (gaussianReal 0 (diagVar β)).prod
      ((Measure.pi fun _ : Fin n × Fin β ↦ gaussianReal 0 (offVar β)).prod
        (Measure.pi fun j : Fin (β.realDimHerm n) ↦ gaussianReal 0 (coordVar β n j))) := by
    let νI : I → Measure ℝ := fun k ↦ gaussianReal 0 (v₂ (eIdx k))
    have h3 := measurePreserving_sumPiEquivProdPi (fun k : Fin 1 ⊕ Fin n × Fin β ↦ νI (Sum.inl k))
    rw [show (fun a : Fin 1 ↦ νI (Sum.inl (Sum.inl a))) = fun _ ↦ gaussianReal 0 (diagVar β) from
      funext fun _ ↦ by simp [νI, v₂, w₂, diagVar]] at h3
    have hcomp := (measurePreserving_prodAssoc (gaussianReal 0 (diagVar β))
      (Measure.pi fun q : Fin n × Fin β ↦ νI (Sum.inl (Sum.inr q)))
      (Measure.pi fun j : Fin (β.realDimHerm n) ↦ νI (Sum.inr j))).comp
      ((((measurePreserving_funUnique (gaussianReal 0 (diagVar β)) (Fin 1)).prod
        (MeasurePreserving.id _)).prod (MeasurePreserving.id _)).comp
        ((h3.prod (MeasurePreserving.id _)).comp ((measurePreserving_sumPiEquivProdPi νI).comp
          (measurePreserving_piCongrLeft (fun i : Fin d ↦ gaussianReal 0 (v₂ i)) eIdx).symm)))
    rw [show (fun q : Fin n × Fin β ↦ νI (Sum.inl (Sum.inr q))) = fun _ ↦ gaussianReal 0 (offVar β)
        from funext fun _ ↦ by simp [νI, v₂, w₂, offVar],
      show (fun j : Fin (β.realDimHerm n) ↦ νI (Sum.inr j)) =
        fun j ↦ gaussianReal 0 (coordVar β n j) from funext fun _ ↦ by
          simp [νI, v₂, w₂, coordVar]] at hcomp
    convert hcomp.map_eq using 1; ext x; rfl
  have hcm := (DysonHermMatrix.continuous_coordEquiv_symm β n).measurable
  have hbm : Measurable (blkBuild β n) :=
    (blkBuildLin β n).continuous_of_finiteDimensional.measurable
  rw [dysonHermGaussianMeasure_eq_map_pi β n, dysonHermGaussianMeasure_eq_map_pi β (n + 1)]
  change ((gaussianReal 0 (diagVar β)).prod
      ((Measure.pi fun _ : Fin n × Fin β ↦ gaussianReal 0 (offVar β)).prod
        ((Measure.pi fun j ↦ gaussianReal 0 (coordVar β n j)).map
          (DysonHermMatrix.coordEquiv β n).symm))).map (blkBuild β n) =
    (Measure.pi fun i ↦ gaussianReal 0 (coordVar β (n + 1) i)).map
      (DysonHermMatrix.coordEquiv β (n + 1)).symm
  rw [← hL_map, show (gaussianReal 0 (diagVar β)).prod
        ((Measure.pi fun _ : Fin n × Fin β ↦ gaussianReal 0 (offVar β)).prod
          ((Measure.pi fun j ↦ gaussianReal 0 (coordVar β n j)).map
            (DysonHermMatrix.coordEquiv β n).symm)) =
      (μ₂.map unpack).map (Prod.map id (Prod.map id (DysonHermMatrix.coordEquiv β n).symm)) by
      rw [hunpack_map, ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hcm),
        Measure.map_id, ← Measure.map_prod_map _ _ measurable_id hcm, Measure.map_id],
    Measure.map_map hbm (measurable_id.prodMap (measurable_id.prodMap hcm)),
    Measure.map_map (f := ⇑unpack) (hbm.comp (measurable_id.prodMap (measurable_id.prodMap hcm)))
      unpack.toLinearMap.continuous_of_finiteDimensional.measurable,
    Measure.map_map (DysonHermMatrix.continuous_coordEquiv_symm β (n + 1)).measurable
      L.continuous_of_finiteDimensional.measurable]
  congr 1; funext x; change blkBuild β n _ = (DysonHermMatrix.coordEquiv β (n + 1)).symm (L x)
  simp only [L, blkBuildLin, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]; rfl

private lemma reindex_mem_unitaryGroup {α β' : Type*} [Fintype α] [Fintype β'] [DecidableEq α]
    [DecidableEq β'] (e : α ≃ β') {U₀ : Matrix α α ℂ} (hU₀ : U₀ * star U₀ = 1) :
    reindex e e U₀ ∈ Matrix.unitaryGroup β' ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, show star (reindex e e U₀) = reindex e e (star U₀)
    from Matrix.ext fun _ _ ↦ rfl, reindex_mul_self, hU₀]
  ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]

private lemma exists_dysonUnitaryGroup_g1 {β : DysonIndex} (hγ : β.gamma2 = 1) (m : ℕ)
    (v : Fin (m + 1) × Fin β → ℝ) (z : Fin (m + 1) → ℂ)
    (hcol : ∀ i j, colBlk β (m + 1) v i j = z (finCongr (by rw [hγ, one_mul]) i))
    (hsum : ∑ p : Fin (m + 1) × Fin β, v p ^ 2 = ∑ i, Complex.normSq (z i))
    (hre : (β : ℕ) = 1 → ∀ i, star (z i) = z i) :
    ∃ U : DysonUnitaryGroup β (m + 1), (U : DysonMat β (m + 1)) * colBlk β (m + 1) v =
        (Real.sqrt (∑ p : Fin (m + 1) × Fin β, v p ^ 2) : ℂ) • firstCol β m := by
  let e : Fin (β.gamma2 * (m + 1)) ≃ Fin (m + 1) := finCongr (by rw [hγ, one_mul])
  obtain ⟨U₀, hU₀_u, hU₀_re, hU₀_z⟩ := exists_unitary_householder m z
  refine ⟨⟨reindex e.symm e.symm U₀, DysonUnitaryGroup.mem_carrier_iff.mpr
      (dysonUnitaryCarrier_def _ _ ▸ ⟨reindex_mem_unitaryGroup e.symm hU₀_u, by
        rcases β.eq_cases with rfl | rfl | rfl
        · simp only [DysonIndex.orthogonal_val, ↓reduceIte]
          exact Matrix.ext fun i j ↦ congrFun (congrFun (hU₀_re (hre rfl)) (e i)) (e j)
        · simp [DysonIndex.unitary_val]
        · simp [DysonIndex.gamma2_symplectic] at hγ⟩)⟩, ?_⟩
  ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, firstCol, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, blkEquiv_g1_eq_inl_iff hγ, hsum]
  rw [← Equiv.sum_comp e.symm, show ∑ x, (reindex e.symm e.symm U₀) i (e.symm x) *
      colBlk β (m + 1) v (e.symm x) j = (U₀ *ᵥ z) (e i) from Finset.sum_congr rfl fun _ _ ↦ by
        simp [Matrix.reindex_apply, hcol, e], hU₀_z]

private lemma exists_dysonUnitaryGroup_mul_vecToColBlock (β : DysonIndex) (m : ℕ)
    (v : Fin (m + 1) × Fin β → ℝ) :
    ∃ U : DysonUnitaryGroup β (m + 1), (U : DysonMat β (m + 1)) * colBlk β (m + 1) v =
        (‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (m + 1) × Fin β))‖ : ℂ) • firstCol β m := by
  rw [show ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (m + 1) × Fin β))‖ =
      Real.sqrt (∑ p : Fin (m + 1) × Fin β, v p ^ 2) by
    rw [EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]]
  rcases β.eq_cases with rfl | rfl | rfl
  · exact exists_dysonUnitaryGroup_g1 DysonIndex.gamma2_orthogonal m v
      (fun i ↦ (v (i, ⟨0, by simp⟩) : ℂ)) (fun _ _ ↦ rfl) (by
        rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [show (Finset.univ : Finset (Fin orthogonal)) = {⟨0, by simp⟩} by decide]; simp [sq])
      (fun _ _ ↦ by simp)
  · exact exists_dysonUnitaryGroup_g1 DysonIndex.gamma2_unitary m v
      (fun i ↦ ⟨v (i, ⟨0, by simp⟩), v (i, ⟨1, by simp⟩)⟩) (fun _ _ ↦ rfl) (by
        rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [show (Finset.univ : Finset (Fin unitary)) = {⟨0, by simp⟩, ⟨1, by simp⟩} by decide]
          simp [Complex.normSq_apply, sq]) (by simp)
  · let e := spSplit (m + 1)
    let z : Fin (m + 1) → ℂ := fun i ↦ ⟨v (i, ⟨0, by simp⟩), v (i, ⟨1, by simp⟩)⟩
    let w : Fin (m + 1) → ℂ := fun i ↦ ⟨v (i, ⟨2, by simp⟩), v (i, ⟨3, by simp⟩)⟩
    obtain ⟨U₀, hU₀_u, hU₀_J, hU₀_ξ⟩ := exists_symplectic_householder m z w
    refine ⟨⟨reindex e e U₀, DysonUnitaryGroup.mem_carrier_iff.mpr
        (dysonUnitaryCarrier_def _ _ ▸ ⟨reindex_mem_unitaryGroup e hU₀_u, by
          simp only [DysonIndex.symplectic_val, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]
          rw [← reindex_sympSplitEquiv_J (m + 1), Matrix.transpose_reindex, reindex_mul_self,
            reindex_mul_self, hU₀_J, Matrix.mul_assoc, show U₀.map star * U₀ᵀ =
              (U₀ * star U₀).map star from Matrix.ext fun _ _ ↦ by
                simp [Matrix.mul_apply, _root_.map_sum], hU₀_u]
          congr 1; ext _ _; simp [Matrix.mul_apply, Matrix.one_apply]⟩)⟩, ?_⟩
    rw [← colBlk_unit_eq, show ∑ p : Fin (m + 1) × Fin symplectic, v p ^ 2 =
          ∑ i, (Complex.normSq (z i) + Complex.normSq (w i)) by
        rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [show (Finset.univ : Finset (Fin symplectic)) =
            {⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩} by decide]
          simp [z, w, Complex.normSq_apply, sq, add_assoc]]
    ext i j; rw [Matrix.mul_apply, ← Equiv.sum_comp e]; rcases hj : (spSplit 1).symm j with _ | _
    · rw [show (∑ x, reindex e e U₀ i (e x) * colBlk symplectic (m + 1) v (e x) j) =
          (U₀ *ᵥ Sum.elim z (fun k ↦ -star (w k))) (e.symm i) from Finset.sum_congr rfl fun x _ ↦
            by rcases x with _ | _ <;> simp [e, Matrix.reindex_apply, colBlk_4, hj, z, w],
        hU₀_ξ, colBlk_4, hj]
      rcases e.symm i with k | _
      · by_cases hk : k = 0 <;> (apply Complex.ext <;> simp [hk])
      · apply Complex.ext <;> simp
    · have hJξ : ∀ x, (Matrix.J (Fin (m + 1)) ℂ *ᵥ star (Sum.elim z (fun k ↦ -star (w k)))) x =
          match x with | Sum.inl k => w k | Sum.inr k => star (z k) := fun x ↦ by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        rcases x with _ | _ <;> simp [Matrix.J, Matrix.one_apply]
      rw [show (∑ x, reindex e e U₀ i (e x) * colBlk symplectic (m + 1) v (e x) j) =
          (U₀ *ᵥ (Matrix.J (Fin (m + 1)) ℂ *ᵥ star (Sum.elim z (fun k ↦ -star (w k)))))
            (e.symm i) from Finset.sum_congr rfl fun x _ ↦ by
          rw [hJξ x]; rcases x with _ | _ <;> simp [e, Matrix.reindex_apply, colBlk_4, hj, z, w],
        Matrix.mulVec_mulVec, hU₀_J, ← Matrix.mulVec_mulVec,
        show U₀.map star *ᵥ star (Sum.elim z (fun k ↦ -star (w k))) =
          star (U₀ *ᵥ Sum.elim z (fun k ↦ -star (w k))) from funext fun _ ↦ by
            simp [Matrix.mulVec, dotProduct], hU₀_ξ, colBlk_4, hj, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type]
      rcases e.symm i with _ | k
      · apply Complex.ext <;> simp [Matrix.J]
      · by_cases hk : k = 0 <;> (apply Complex.ext <;> simp [Matrix.J, Matrix.one_apply, hk])

/-! ### Section 3: Tridiagonal Induction and Dumitriu--Edelman Eigenvalue Law -/

private lemma blkBuild_liftSymm_tridiag (β : DysonIndex) (m : ℕ)
    (a₀ r : ℝ) (a' : Fin (m + 1) → ℝ) (b' : Fin m → ℝ) :
    blkBuild β (m + 1) (a₀, fun p ↦ if p = (0, ⟨0, β.pos⟩) then r else 0,
          liftSymm β (m + 1) (dysonRealSymmTridiag m a' b')
            (isHermitian_dysonRealSymmTridiag m a' b')) =
      liftSymm β (m + 2) (dysonRealSymmTridiag (m + 1) (Fin.cons a₀ a') (Fin.cons r b'))
        (isHermitian_dysonRealSymmTridiag (m + 1) (Fin.cons a₀ a') (Fin.cons r b')) := by
  have hT : ∀ i j : Fin (m + 2),
      dysonRealSymmTridiag (m + 1) (Fin.cons a₀ a') (Fin.cons r b') i j =
        match finSuccEquiv (m + 1) i, finSuccEquiv (m + 1) j with
        | Sum.inl _, Sum.inl _ => a₀
        | Sum.inl _, Sum.inr k | Sum.inr k, Sum.inl _ => if k = 0 then r else 0
        | Sum.inr k, Sum.inr l => dysonRealSymmTridiag m a' b' k l := fun i j ↦ by
    refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
    · simp [finSuccEquiv]
    · simp only [dysonRealSymmTridiag_def, Matrix.of_apply, finSuccEquiv, Equiv.coe_fn_mk,
        Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero l).symm, ↓reduceIte, Fin.val_zero,
        Fin.val_succ, zero_add]; by_cases hl : l = 0 <;> simp [hl]
    · simp only [dysonRealSymmTridiag_def, Matrix.of_apply, finSuccEquiv, Equiv.coe_fn_mk,
        Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte, Fin.val_zero, Fin.val_succ,
        zero_add]; by_cases hk : k = 0 <;> simp [hk]
    · simp only [dysonRealSymmTridiag_def, Matrix.of_apply, finSuccEquiv, Equiv.coe_fn_mk,
        Fin.cases_succ, Fin.succ_inj, Fin.val_succ, Nat.add_right_cancel_iff]
      by_cases hkl : k = l
      · subst hkl; simp
      · simp only [hkl, ↓reduceIte]; by_cases h1 : k.1 + 1 = l.1
        · simp only [h1, ↓reduceDIte]
          rw [show (⟨l.1, by omega⟩ : Fin (m + 1)) = Fin.succ ⟨k.1, by omega⟩ from
            Fin.ext h1.symm, Fin.cons_succ]
        · by_cases h2 : l.1 + 1 = k.1
          · simp only [h1, h2, ↓reduceDIte]
            rw [show (⟨k.1, by omega⟩ : Fin (m + 1)) = Fin.succ ⟨l.1, by omega⟩ from
              Fin.ext h2.symm, Fin.cons_succ]
          · simp [h1, h2]
  apply Subtype.ext; ext i j; rcases β.eq_cases with rfl | rfl | rfl
  · let e2 : Fin (orthogonal.gamma2 * (m + 2)) ≃ Fin (m + 2) :=
      finCongr (by rw [DysonIndex.gamma2_orthogonal, one_mul])
    change (fromBlocks ((a₀ : ℂ) • 1) _ _ _) (blkEquiv orthogonal (m + 1) i)
      (blkEquiv orthogonal (m + 1) j) =
      (dysonRealSymmTridiag (m + 1) (Fin.cons a₀ a') (Fin.cons r b') (e2 i) (e2 j) : ℂ)
    rw [hT (e2 i) (e2 j), blkEquiv_1]; simp only [Equiv.trans_apply, Equiv.sumCongr_apply]
    rcases finSuccEquiv (m + 1) (e2 i) with a | k <;> rcases finSuccEquiv (m + 1) (e2 j) with c | l
    · rw [Fin.eq_zero a, Fin.eq_zero c]; simp
    · by_cases hl : l = 0 <;> simp [colBlk_1, hl]
    · by_cases hk : k = 0 <;> simp [colBlk_1, hk]
    · rfl
  · let e2 : Fin (unitary.gamma2 * (m + 2)) ≃ Fin (m + 2) :=
      finCongr (by rw [DysonIndex.gamma2_unitary, one_mul])
    change (fromBlocks ((a₀ : ℂ) • 1) _ _ _) (blkEquiv unitary (m + 1) i)
      (blkEquiv unitary (m + 1) j) =
      (dysonRealSymmTridiag (m + 1) (Fin.cons a₀ a') (Fin.cons r b') (e2 i) (e2 j) : ℂ)
    rw [hT (e2 i) (e2 j), blkEquiv_2]; simp only [Equiv.trans_apply, Equiv.sumCongr_apply]
    rcases finSuccEquiv (m + 1) (e2 i) with a | k <;> rcases finSuccEquiv (m + 1) (e2 j) with c | l
    · rw [Fin.eq_zero a, Fin.eq_zero c]; simp
    · by_cases hl : l = 0 <;> (apply Complex.ext <;> simp [colBlk_2, hl])
    · by_cases hk : k = 0 <;> (apply Complex.ext <;> simp [colBlk_2, hk])
    · rfl
  · change (fromBlocks ((a₀ : ℂ) • 1) _ _ _) (blkEquiv symplectic (m + 1) i)
      (blkEquiv symplectic (m + 1) j) =
      (fromBlocks _ 0 0 _) ((spSplit (m + 2)).symm i) ((spSplit (m + 2)).symm j)
    rw [blkEquiv_4]; simp only [Equiv.trans_apply]
    rcases (spSplit (m + 2)).symm i with ii | ii <;>
      rcases (spSplit (m + 2)).symm j with jj | jj <;>
      (simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.map_apply, Complex.ofRealHom_eq_coe, hT ii jj];
       rcases finSuccEquiv (m + 1) ii with a | k <;> rcases finSuccEquiv (m + 1) jj with c | l <;>
         simp only [sumSumSwap, Equiv.coe_fn_mk, Sum.map_inl, Sum.map_inr,
           Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
           Matrix.fromBlocks_apply₂₂, Matrix.conjTranspose_apply, colBlk_4, Equiv.symm_apply_apply])
    all_goals try { rw [Fin.eq_zero a, Fin.eq_zero c]; simp }
    all_goals try {
      change (fromBlocks _ 0 0 _) ((spSplit (m + 1)).symm _) ((spSplit (m + 1)).symm _) = _
      simp [Equiv.symm_apply_apply] }
    all_goals try { by_cases hl : l = 0 <;> (apply Complex.ext <;> simp [hl]) }
    all_goals (by_cases hk : k = 0 <;> (apply Complex.ext <;> simp [hk]))

private lemma chiMeasure_dysonOff_eq_map_norm (β : DysonIndex) (k : ℕ) :
    (Measure.pi fun _ : Fin k × Fin β ↦ gaussianReal 0 (offVar β)).map
        (fun v ↦ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k × Fin β))‖) =
      chiMeasure (((β : ℕ) : ℝ) * (k : ℝ)) (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹ := by
  rw [TauCeti.Probability.map_norm_pi_gaussianReal (fun h ↦ inv_ne_zero
    (by have : (0 : ℝ) < β.gamma2 := Nat.cast_pos.mpr β.gamma2_pos; positivity)
    (congrArg NNReal.toReal h))]
  congr 1
  · simp [Fintype.card_prod, Fintype.card_fin, mul_comm]
  · change Real.sqrt (2 * (β.gamma2 : ℝ))⁻¹ = _; rw [Real.sqrt_inv]

private lemma measurable_liftSymm_tridiag (β : DysonIndex) (m : ℕ) :
    Measurable fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
      liftSymm β (m + 1) (dysonRealSymmTridiag m p.1 p.2)
        (isHermitian_dysonRealSymmTridiag m p.1 p.2) := by
  refine (Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _).measurable
  have hT : ∀ k l, Continuous fun p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) ↦
      (dysonRealSymmTridiag m p.1 p.2 k l : ℂ) := fun k l ↦ by
    simp only [dysonRealSymmTridiag_def, Matrix.of_apply]; split_ifs <;> fun_prop
  rcases β.eq_cases with rfl | rfl | rfl
  · exact hT _ _
  · exact hT _ _
  · change Continuous fun p ↦
      fromBlocks _ 0 0 _ ((spSplit (m + 1)).symm i) ((spSplit (m + 1)).symm j)
    rcases (spSplit (m + 1)).symm i with k | k <;> rcases (spSplit (m + 1)).symm j with l | l <;>
      [exact hT k l; exact continuous_const; exact continuous_const; exact hT k l]

private lemma map_dysonHermGaussianMeasure_eq_tridiag_zero (β : DysonIndex) {α : Type*}
    [MeasurableSpace α] (f : DysonHermMatrix β 1 → α) (hf : Measurable f) :
    (dysonHermGaussianMeasure β 1).map f =
      ((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 (diagVar β)).prod (Measure.pi fun j : Fin 0 ↦
          chiMeasure (((β : ℕ) : ℝ) * ((0 - j.1 : ℕ) : ℝ))
            (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹)).map
        (fun p ↦ f (liftSymm β 1 (dysonRealSymmTridiag 0 p.1 p.2)
          (isHermitian_dysonRealSymmTridiag 0 p.1 p.2))) := by
  let μa := gaussianReal 0 (diagVar β)
  have : ∀ j : Fin 0, IsProbabilityMeasure (chiMeasure (((β : ℕ) : ℝ) * ((0 - j.1 : ℕ) : ℝ))
      (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹) := fun j ↦ j.elim0
  let T0 : (Fin 1 → ℝ) × (Fin 0 → ℝ) → DysonHermMatrix β 1 := fun p ↦
    liftSymm β 1 (dysonRealSymmTridiag 0 p.1 p.2) (isHermitian_dysonRealSymmTridiag 0 p.1 p.2)
  let emb : ℝ → (Fin 1 → ℝ) × (Fin 0 → ℝ) := fun a₀ ↦ (fun _ ↦ a₀, Fin.elim0)
  have hg0 : Measurable (f ∘ T0 ∘ emb) := hf.comp ((measurable_liftSymm_tridiag β 0).comp
    ((measurable_pi_iff.mpr fun _ ↦ measurable_id).prodMk measurable_const))
  have hbuild0 : ∀ a₀ v H₀, blkBuild β 0 (a₀, v, H₀) = T0 (emb a₀) := fun a₀ v H₀ ↦ by
    apply Subtype.ext; ext i j
    change fromBlocks ((a₀ : ℂ) • 1) _ _ _ (blkEquiv β 0 i) (blkEquiv β 0 j) = _
    rcases β.eq_cases with rfl | rfl | rfl
    · obtain rfl : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at this; omega)
      obtain rfl : j = ⟨0, by simp⟩ := Fin.ext (by have := j.isLt; simp at this; omega)
      change fromBlocks ((a₀ : ℂ) • 1) _ _ _ _ _ =
        (dysonRealSymmTridiag 0 (fun _ ↦ a₀) Fin.elim0 0 0 : ℂ); simp [blkEquiv_1, finSuccEquiv]
    · obtain rfl : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at this; omega)
      obtain rfl : j = ⟨0, by simp⟩ := Fin.ext (by have := j.isLt; simp at this; omega)
      change fromBlocks ((a₀ : ℂ) • 1) _ _ _ _ _ =
        (dysonRealSymmTridiag 0 (fun _ ↦ a₀) Fin.elim0 0 0 : ℂ); simp [blkEquiv_2, finSuccEquiv]
    · change _ = (fromBlocks _ 0 0 _) ((spSplit 1).symm i) ((spSplit 1).symm j)
      rw [blkEquiv_4]; simp only [Equiv.trans_apply]
      rcases (spSplit 1).symm i with a1 | a1 <;> rcases (spSplit 1).symm j with a2 | a2 <;>
        (rw [Fin.eq_zero a1, Fin.eq_zero a2]
         simp [emb, finSuccEquiv, sumSumSwap, dysonRealSymmTridiag_def])
  rw [← map_dysonBlockBuild_prod_eq_dysonHermGaussianMeasure β 0,
    Measure.map_map (f := blkBuild β 0) hf
      (blkBuildLin β 0).continuous_of_finiteDimensional.measurable,
    show f ∘ blkBuild β 0 = (f ∘ T0 ∘ emb) ∘ Prod.fst from funext fun ⟨a₀, v, H₀⟩ ↦
      congrArg f (hbuild0 a₀ v H₀), ← Measure.map_map hg0 measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]
  change μa.map (f ∘ T0 ∘ emb) = ((Measure.pi fun _ : Fin 1 ↦ μa).prod _).map (f ∘ T0)
  rw [show f ∘ T0 = (f ∘ T0 ∘ emb) ∘ (fun p : (Fin 1 → ℝ) × (Fin 0 → ℝ) ↦ p.1 0) from
      funext fun ⟨a, b⟩ ↦ congrArg (f ∘ T0)
        (Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]) (funext fun j ↦ j.elim0)),
    ← Measure.map_map hg0 ((measurable_pi_apply 0).comp measurable_fst)]
  congr 1; change μa = Measure.map ((fun x : Fin 1 → ℝ ↦ x 0) ∘ Prod.fst) _
  rw [← Measure.map_map (measurable_pi_apply 0) measurable_fst, Measure.map_fst_prod, measure_univ,
    one_smul]; exact (measurePreserving_funUnique μa (Fin 1)).map_eq.symm

private lemma measurable_cons_tridiag (m : ℕ) (a₀ : ℝ) :
    Measurable fun p : ℝ × ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) ↦
      (Fin.cons (α := fun _ ↦ ℝ) a₀ p.2.1, Fin.cons (α := fun _ ↦ ℝ) p.1 p.2.2) :=
  (measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_const
    (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)) i).prodMk
    (measurable_pi_iff.mpr fun j ↦ Fin.cases measurable_fst
      (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)) j)

private lemma map_dysonHermGaussianMeasure_eq_tridiag (β : DysonIndex) :
    ∀ (m : ℕ) {α : Type*} [MeasurableSpace α] (f : DysonHermMatrix β (m + 1) → α)
      (_hf : Measurable f)
      (_hinv : ∀ (V : DysonUnitaryGroup β (m + 1)) (H : DysonHermMatrix β (m + 1)),
        (V : DysonMat β (m + 1)) * firstCol β m = firstCol β m →
        f (dysonConjLinearEquiv β (m + 1) V H) = f H),
      (dysonHermGaussianMeasure β (m + 1)).map f =
        ((Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 (diagVar β)).prod
          (Measure.pi fun j : Fin m ↦ chiMeasure (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ))
              (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹)).map
          (fun p ↦ f (liftSymm β (m + 1) (dysonRealSymmTridiag m p.1 p.2)
            (isHermitian_dysonRealSymmTridiag m p.1 p.2)))
  | 0, _, _, f, hf, _ => map_dysonHermGaussianMeasure_eq_tridiag_zero β f hf
  | m + 1, α, _, f, hf, hinv => by
    let μa := gaussianReal 0 (diagVar β); let μA (n : ℕ) := Measure.pi fun _ : Fin (n + 1) ↦ μa
    let μv := Measure.pi fun _ : Fin (m + 1) × Fin β ↦ gaussianReal 0 (offVar β)
    let μχ (k : ℕ) := chiMeasure (((β : ℕ) : ℝ) * (k : ℝ)) (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹
    let μB (n : ℕ) := Measure.pi fun j : Fin n ↦ μχ (n - j.1)
    have hnm : ∀ k, Measurable (fun v : Fin k × Fin β → ℝ ↦
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k × Fin β))‖) := fun _ ↦
      (continuous_norm.comp
        ((WithLp.linearEquiv 2 ℝ _).symm.continuous_of_finiteDimensional)).measurable
    have : ∀ k : ℕ, IsProbabilityMeasure (μχ k) := fun k ↦ by
      dsimp only [μχ]; rw [← chiMeasure_dysonOff_eq_map_norm β k]
      exact ⟨by rw [Measure.map_apply (hnm k) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    let Tmap (n : ℕ) (p : (Fin (n + 1) → ℝ) × (Fin n → ℝ)) : DysonHermMatrix β (n + 1) :=
      liftSymm β (n + 1) (dysonRealSymmTridiag n p.1 p.2)
        (isHermitian_dysonRealSymmTridiag n p.1 p.2)
    have hbm : Measurable (blkBuild β (m + 1)) :=
      (blkBuildLin β (m + 1)).continuous_of_finiteDimensional.measurable
    let e0 (r : ℝ) : Fin (m + 1) × Fin β → ℝ := fun p ↦ if p = (0, ⟨0, β.pos⟩) then r else 0
    have hstep : ∀ (a₀ : ℝ) (v : Fin (m + 1) × Fin β → ℝ) (s : Set α), MeasurableSet s →
        (dysonHermGaussianMeasure β (m + 1)) {Hsub | f (blkBuild β (m + 1) (a₀, v, Hsub)) ∈ s} =
        ((μA m).prod (μB m)) {q | f (Tmap (m + 1) (Fin.cons a₀ q.1,
            Fin.cons ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (m + 1) × Fin β))‖ q.2)) ∈ s} :=
      fun a₀ v s hs ↦ by
      let r : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (m + 1) × Fin β))‖
      obtain ⟨U, hU⟩ := exists_dysonUnitaryGroup_mul_vecToColBlock β m v
      let g : DysonHermMatrix β (m + 1) → α := fun H' ↦ f (blkBuild β (m + 1) (a₀, e0 r, H'))
      have hg_m : Measurable g :=
        hf.comp (hbm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      rw [show {Hsub | f (blkBuild β (m + 1) (a₀, v, Hsub)) ∈ s} =
            (dysonConjLinearEquiv β (m + 1) U) ⁻¹' (g ⁻¹' s) by
          ext Hsub; simp only [Set.mem_ofPred_eq, Set.mem_preimage, g]
          rw [← hinv (blkDiag1 β (m + 1) U) (blkBuild β (m + 1) (a₀, v, Hsub))
            (blkDiag1_mul_firstCol β (m + 1) U),
            blkBuild_conj_blkDiag1 β (m + 1) U a₀ v (e0 r) Hsub (by rw [hU, colBlk_unit_eq])],
        ← Measure.map_apply (f := ⇑(dysonConjLinearEquiv β (m + 1) U))
          (dysonConjLinearEquiv β (m + 1) U).toLinearMap.continuous_of_finiteDimensional.measurable
          (hg_m hs), map_dysonConj_dysonGaussianMeasure, ← Measure.map_apply hg_m hs,
        map_dysonHermGaussianMeasure_eq_tridiag β m g hg_m (fun W H' hW ↦ by
          change f (blkBuild β (m + 1) (a₀, e0 r, dysonConjLinearEquiv β (m + 1) W H')) = _
          rw [← blkBuild_conj_blkDiag1 β (m + 1) W a₀ (e0 r) (e0 r) H'
            (by rw [colBlk_unit_eq, Matrix.mul_smul, hW])]
          exact hinv (blkDiag1 β (m + 1) W) _ (blkDiag1_mul_firstCol β (m + 1) W))]
      change ((μA m).prod (μB m)).map (g ∘ Tmap m) s = _
      rw [Measure.map_apply (hg_m.comp (measurable_liftSymm_tridiag β m)) hs]; congr 1; ext ⟨a', b'⟩
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, g, Tmap, e0, r]
      rw [blkBuild_liftSymm_tridiag β m a₀ _ a' b']
    ext s hs
    rw [← map_dysonBlockBuild_prod_eq_dysonHermGaussianMeasure β (m + 1), Measure.map_apply hf hs,
      Measure.map_apply hbm (hf hs), Measure.prod_apply (hbm (hf hs))]
    change _ = Measure.map (f ∘ Tmap (m + 1)) ((μA (m + 1)).prod (μB (m + 1))) s
    rw [Measure.map_apply (hf.comp (measurable_liftSymm_tridiag β (m + 1))) hs,
      show ∫⁻ a₀, (μv.prod (dysonHermGaussianMeasure β (m + 1)))
          (Prod.mk a₀ ⁻¹' (blkBuild β (m + 1) ⁻¹' (f ⁻¹' s))) ∂μa =
        ∫⁻ a₀, ∫⁻ r, ((μA m).prod (μB m))
          {q | f (Tmap (m + 1) (Fin.cons a₀ q.1, Fin.cons r q.2)) ∈ s} ∂(μχ (m + 1)) ∂μa by
        refine lintegral_congr fun a₀ ↦ ?_
        rw [Measure.prod_apply (measurable_prodMk_left (hbm (hf hs)))]
        simp_rw [show ∀ v, (dysonHermGaussianMeasure β (m + 1))
            (Prod.mk v ⁻¹' (Prod.mk a₀ ⁻¹' (blkBuild β (m + 1) ⁻¹' (f ⁻¹' s)))) =
            ((μA m).prod (μB m)) {q | f (Tmap (m + 1) (Fin.cons a₀ q.1,
              Fin.cons ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (m + 1) × Fin β))‖ q.2)) ∈ s} from
          fun v ↦ hstep a₀ v s hs]
        have hfn_m : Measurable (fun r : ℝ ↦ ((μA m).prod (μB m))
            {q | f (Tmap (m + 1) (Fin.cons a₀ q.1, Fin.cons r q.2)) ∈ s}) :=
          measurable_measure_prodMk_left (((hf.comp (measurable_liftSymm_tridiag β (m + 1))).comp
            (measurable_cons_tridiag m a₀)) hs)
        dsimp only [μχ]; rw [← chiMeasure_dysonOff_eq_map_norm β (m + 1),
          lintegral_map hfn_m (hnm (m + 1))]]
    have hmp := (((by simpa [μA] using (measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 2) ↦ μa) 0).symm :
          MeasurePreserving (Fin.consEquiv fun _ : Fin (m + 2) ↦ ℝ) (μa.prod (μA m)) (μA (m + 1)))
      ).prod (by simpa [μB, Nat.sub_zero, Fin.succAbove_zero] using
          (measurePreserving_piFinSuccAbove (fun j : Fin (m + 1) ↦ μχ ((m + 1) - j.1)) 0).symm :
          MeasurePreserving (Fin.consEquiv fun _ : Fin (m + 1) ↦ ℝ) ((μχ (m + 1)).prod (μB m))
            (μB (m + 1)))).comp ((measurePreserving_prodAssoc μa (μA m) _).symm.comp
      (((MeasurePreserving.id μa).prod (measurePreserving_prodAssoc (μA m) (μχ (m + 1)) _)).comp
        (((MeasurePreserving.id μa).prod ((Measure.measurePreserving_swap (μ := μχ (m + 1))
          (ν := μA m)).prod (MeasurePreserving.id (μB m)))).comp
          ((MeasurePreserving.id μa).prod (measurePreserving_prodAssoc (μχ (m + 1)) _ _).symm))))
    have ht := (hf.comp (measurable_liftSymm_tridiag β (m + 1))) hs
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable ht, Measure.prod_apply (hmp.measurable ht)]
    exact lintegral_congr fun _ ↦ by
      rw [Measure.prod_apply (measurable_prodMk_left (hmp.measurable ht))]
      exact lintegral_congr fun _ ↦ rfl

/-- **Dumitriu--Edelman tridiagonal eigenvalue law** for all classical Gaussian Dyson ensembles
$\beta \in \{1, 2, 4\}$ (GOE, GUE, GSE): the ordered eigenvalues of a random matrix sampled from
`dysonHermGaussianMeasure β (m + 1)` have the same law as the ordered eigenvalues of the real
symmetric tridiagonal matrix `dysonRealSymmTridiag m a b` with independent entries
$a_i \sim \mathcal{N}(0, 1/\gamma_2(\beta))$ and
$b_j \sim \chi_{\beta (m - j)} / \sqrt{2 \gamma_2(\beta)}$. -/
theorem map_dysonHermEigenvalues_dysonGaussianMeasure (β : DysonIndex) (m : ℕ) :
    (dysonHermGaussianMeasure β (m + 1)).map (dysonHermEigenvalues β (m + 1)) =
      ((Measure.pi fun _ : Fin (m + 1) ↦
          gaussianReal 0 ⟨(β.gamma2 : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩).prod
        (Measure.pi fun j : Fin m ↦ chiMeasure (((β : ℕ) : ℝ) * ((m - j.1 : ℕ) : ℝ))
          (Real.sqrt (2 * (β.gamma2 : ℝ)))⁻¹)).map (fun p i ↦
            (isHermitian_dysonRealSymmTridiag m p.1 p.2).eigenvalues₀
              (finCongr (Fintype.card_fin (m + 1)).symm i)) := by
  have h := map_dysonHermGaussianMeasure_eq_tridiag β m (dysonHermEigenvalues β (m + 1))
    (continuous_dysonHermEigenvalues β (m + 1)).measurable
    (fun V H _ ↦ dysonHermEigenvalues_conj β (m + 1) V H)
  rw [h]; congr 1; funext p
  exact dysonHermEigenvalues_liftSymm β (m + 1) (dysonRealSymmTridiag m p.1 p.2)
    (isHermitian_dysonRealSymmTridiag m p.1 p.2)

end PaperLib.ProbabilityTheory

end
