module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.Tactic.NormNum

/-!
# Kaplansky Hermite Rings, Elementary-Divisor Rings, and Free Modules over Bézout Domains

Kaplansky's theory of Hermite and elementary-divisor rings together with the Kaplansky–Bourbaki
freeness theorem for finitely generated torsion-free modules over Bézout domains, developed in
`namespace PaperLib.Bezout` under standard Lean axioms.

Main results (`PaperLib.Bezout.*`):
- `PaperLib.Bezout.IsKaplanskyHermiteRing`,
  `PaperLib.Bezout.isKaplanskyHermiteRing_iff_factor_unimodular`,
  `PaperLib.Bezout.isKaplanskyHermiteRing_iff_col2_gl2`,
  `PaperLib.Bezout.IsKaplanskyHermiteRing.of_isBezout_isDomain`,
  `PaperLib.Bezout.exists_gl_mul_lowerTriangular_of_isKaplanskyHermiteRing`,
  `PaperLib.Bezout.exists_gl_mul_upperTriangular_of_isKaplanskyHermiteRing`
- `PaperLib.Bezout.bezoutDomain_fgTorsionFree_isFreeModule`
  (Kaplansky–Bourbaki freeness over Bézout domains)
- `PaperLib.Bezout.IsSmithDiagonal`, `PaperLib.Bezout.IsDiagonalReducible`,
  `PaperLib.Bezout.IsElementaryDivisorRing`, `PaperLib.Bezout.HasKaplanskyTriangular2x2`,
  `PaperLib.Bezout.isElementaryDivisorRing_kaplansky2x2_iff`
- `PaperLib.Bezout.isElementaryDivisorRing_of_isPrincipalIdealRing`,
  `PaperLib.Bezout.isElementaryDivisorRing_of_field`, `PaperLib.Bezout.isElementaryDivisorRing_int`,
  `PaperLib.Bezout.not_isKaplanskyHermiteRing_polynomial_int`,
  `PaperLib.Bezout.not_isElementaryDivisorRing_polynomial_int`
-/

public section

namespace PaperLib.Bezout

open scoped Matrix

universe u v

/-! ### Private block-matrix helpers in $\mathrm{GL}_n(R)$ -/

section BlockHelpers

private noncomputable def fromBlocksGL {m k : Type*} [DecidableEq m] [Fintype m]
    [DecidableEq k] [Fintype k] {R : Type u} [CommRing R]
    (A : GL m R) (B : GL k R) : GL (m ⊕ k) R :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.fromBlocks A.val 0 0 B.val)
    (by rw [Matrix.det_fromBlocks_zero₂₁]
        exact (Matrix.isUnits_det_units A).mul (Matrix.isUnits_det_units B))

private def finOneSumEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv := Sum.rec (fun i ↦ by fin_cases i; rfl) Fin.cases_succ
  right_inv := Fin.cases rfl (fun _ ↦ rfl)

private def finSumOneEquiv (n : ℕ) : Fin n ⊕ Fin 1 ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  invFun := Fin.lastCases (.inr 0) .inl
  left_inv := Sum.rec (fun i ↦ by simp) (fun j ↦ by fin_cases j; simp)
  right_inv := Fin.lastCases (by simp) (fun i ↦ by simp)

private def finTwoSumEquiv (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) where
  toFun := Sum.elim (Fin.cases 0 (fun _ ↦ Fin.succ 0)) (fun j ↦ j.succ.succ)
  invFun := Fin.cases (.inl 0) (Fin.cases (.inl 1) .inr)
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · change Fin.cases (Sum.inl 0) (Fin.cases (Sum.inl 1) Sum.inr) j.succ.succ = Sum.inr j
      simp [Fin.cases_succ]
  right_inv := Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl))

private lemma finTwoSumEquiv_symm_zero (n : ℕ) : (finTwoSumEquiv n).symm 0 = Sum.inl 0 := rfl

private lemma finTwoSumEquiv_symm_one (n : ℕ) : (finTwoSumEquiv n).symm 1 = Sum.inl 1 := by
  rw [← Fin.succ_zero_eq_one]; rfl

private lemma finTwoSumEquiv_symm_succ_succ (n : ℕ) (j : Fin n) :
    (finTwoSumEquiv n).symm j.succ.succ = Sum.inr j := by
  change Fin.cases (Sum.inl 0) (Fin.cases (Sum.inl 1) Sum.inr) j.succ.succ = Sum.inr j
  simp [Fin.cases_succ]

private noncomputable def blockOneGL {R : Type u} [CommRing R] {n : ℕ} (Q : GL (Fin n) R) :
    GL (Fin (n + 1)) R :=
  Matrix.GeneralLinearGroup.reindex R (finOneSumEquiv n) (fromBlocksGL 1 Q)

private lemma blockOneGL_val {R : Type u} [CommRing R] {n : ℕ} (Q : GL (Fin n) R)
    (i j : Fin (n + 1)) :
    (blockOneGL Q).val i j = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 Q.val
      ((finOneSumEquiv n).symm i) ((finOneSumEquiv n).symm j) := rfl

private lemma blockOneGL_zero_succ {R : Type u} [CommRing R] {n : ℕ} (Q : GL (Fin n) R)
    (j : Fin n) : (blockOneGL Q).val 0 j.succ = 0 := by
  simp [blockOneGL_val, finOneSumEquiv, Fin.cases_succ]

private lemma blockOneGL_succ_succ {R : Type u} [CommRing R] {n : ℕ} (Q : GL (Fin n) R)
    (i j : Fin n) : (blockOneGL Q).val i.succ j.succ = Q.val i j := by
  simp [blockOneGL_val, finOneSumEquiv, Fin.cases_succ]

private lemma mul_blockOneGL_zero {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) R) (Q : GL (Fin n) R) (i : Fin m) :
    (A * (blockOneGL Q).val) i 0 = A i 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, blockOneGL_val, finOneSumEquiv, Fin.cases_succ]

private lemma mul_blockOneGL_succ {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) R) (Q : GL (Fin n) R) (i : Fin m) (j : Fin n) :
    (A * (blockOneGL Q).val) i j.succ = ∑ l : Fin n, A i l.succ * Q.val l j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, blockOneGL_zero_succ, blockOneGL_succ_succ]

private lemma blockOneGL_mul_zero {R : Type u} [CommRing R] {m n : ℕ}
    (P : GL (Fin m) R) (A : Matrix (Fin (m + 1)) (Fin n) R) (j : Fin n) :
    ((blockOneGL P).val * A) 0 j = A 0 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, blockOneGL_val, finOneSumEquiv, Fin.cases_succ]

private lemma blockOneGL_mul_succ {R : Type u} [CommRing R] {m n : ℕ}
    (P : GL (Fin m) R) (A : Matrix (Fin (m + 1)) (Fin n) R) (i : Fin m) (j : Fin n) :
    ((blockOneGL P).val * A) i.succ j = ∑ l : Fin m, P.val i l * A l.succ j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, blockOneGL_val, finOneSumEquiv, Fin.cases_succ]

private noncomputable def blockInitGL {R : Type u} [CommRing R] {n : ℕ} (P : GL (Fin n) R) :
    GL (Fin (n + 1)) R :=
  Matrix.GeneralLinearGroup.reindex R (finSumOneEquiv n) (fromBlocksGL P 1)

private lemma blockInitGL_castSucc_castSucc {R : Type u} [CommRing R] {n : ℕ} (P : GL (Fin n) R)
    (i j : Fin n) : (blockInitGL P).val i.castSucc j.castSucc = P.val i j := by
  change Matrix.fromBlocks P.val 0 0 (1 : Matrix (Fin 1) (Fin 1) R)
    ((finSumOneEquiv n).symm i.castSucc) ((finSumOneEquiv n).symm j.castSucc) = P.val i j
  simp [finSumOneEquiv]

private lemma blockInitGL_castSucc_last {R : Type u} [CommRing R] {n : ℕ} (P : GL (Fin n) R)
    (i : Fin n) : (blockInitGL P).val i.castSucc (Fin.last n) = 0 := by
  change Matrix.fromBlocks P.val 0 0 (1 : Matrix (Fin 1) (Fin 1) R)
    ((finSumOneEquiv n).symm i.castSucc) ((finSumOneEquiv n).symm (Fin.last n)) = 0
  simp [finSumOneEquiv]

private noncomputable def blockTopTwoGL {R : Type u} [CommRing R] {n : ℕ} (P : GL (Fin 2) R) :
    GL (Fin (n + 2)) R :=
  Matrix.GeneralLinearGroup.reindex R (finTwoSumEquiv n) (fromBlocksGL P 1)

private lemma blockTopTwoGL_val {R : Type u} [CommRing R] {n : ℕ} (P : GL (Fin 2) R)
    (i j : Fin (n + 2)) :
    (blockTopTwoGL P).val i j = Matrix.fromBlocks P.val 0 0 (1 : Matrix (Fin n) (Fin n) R)
      ((finTwoSumEquiv n).symm i) ((finTwoSumEquiv n).symm j) := rfl

private lemma vecMul_blockTopTwoGL_of_tail_zero {R : Type u} [CommRing R] {n : ℕ}
    {v : Fin (n + 2) → R} (htail : ∀ j : Fin n, v j.succ.succ = 0)
    {U : GL (Fin 2) R} {d : R} (hU : Matrix.vecMul ![v 0, v 1] U.val = ![d, 0]) :
    Matrix.vecMul v (blockTopTwoGL U).val = Pi.single 0 d := by
  ext k; refine Fin.cases ?_ (fun k' ↦ Fin.cases ?_ (fun j ↦ ?_) k') k
  · have h0 := congrFun hU 0
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.succ_zero_eq_one, blockTopTwoGL_val,
      finTwoSumEquiv_symm_zero, finTwoSumEquiv_symm_one, finTwoSumEquiv_symm_succ_succ, htail, h0]
  · have h1 := congrFun hU 1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.succ_zero_eq_one,
      blockTopTwoGL_val, finTwoSumEquiv_symm_zero, finTwoSumEquiv_symm_one,
      finTwoSumEquiv_symm_succ_succ, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, htail, zero_mul, Finset.sum_const_zero, add_zero]
    rw [h1, ← Fin.succ_zero_eq_one, Pi.single_eq_of_ne (Fin.succ_ne_zero 0)]
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.succ_zero_eq_one, blockTopTwoGL_val,
      finTwoSumEquiv_symm_zero, finTwoSumEquiv_symm_one, finTwoSumEquiv_symm_succ_succ, htail]

private noncomputable def lowerColClearGL {R : Type u} [CommRing R] {m : ℕ} (v : Fin m → R) :
    GL (Fin (m + 1)) R :=
  Matrix.GeneralLinearGroup.reindex R (finOneSumEquiv m)
    (Matrix.GeneralLinearGroup.mk''
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 (Matrix.of fun i _ ↦ v i) 1)
      (by rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
          exact isUnit_one))

private lemma lowerColClearGL_mul_eq {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) R) (hrow0 : A 0 = Pi.single 0 1) :
    let E := lowerColClearGL (fun i : Fin m ↦ -A i.succ 0)
    (E.val * A) 0 = Pi.single 0 1 ∧ ∀ i : Fin m, (E.val * A) i.succ 0 = 0 := by
  intro E
  have hval : ∀ i j : Fin (m + 1), E.val i j =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 (Matrix.of fun k _ ↦ -A k.succ 0)
        (1 : Matrix (Fin m) (Fin m) R) ((finOneSumEquiv m).symm i) ((finOneSumEquiv m).symm j) :=
    fun _ _ ↦ rfl
  refine ⟨by ext j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
             simp [hval, finOneSumEquiv, Fin.cases_succ, hrow0],
    fun i ↦ by rw [Matrix.mul_apply, Fin.sum_univ_succ]
               have h00 : A 0 0 = 1 := by simpa using congrFun hrow0 0
               simp [hval, finOneSumEquiv, Fin.cases_succ, Matrix.one_apply, h00]⟩

end BlockHelpers

/-! ### Kaplansky Hermite rings: $\mathrm{GL}_2$, finite factorization, and row reduction -/

section KaplanskyHermite

/-- A commutative ring $R$ is a **Kaplansky Hermite ring** if every row vector $[a, b] \in R^2$
can be right-multiplied by some $U \in \mathrm{GL}_2(R)$ into $[d, 0]$. -/
def IsKaplanskyHermiteRing (R : Type u) [CommRing R] : Prop :=
  ∀ a b : R, ∃ (d : R) (U : GL (Fin 2) R), Matrix.vecMul ![a, b] U.val = ![d, 0]

/-- Definitional unfolding of `IsKaplanskyHermiteRing`. -/
theorem isKaplanskyHermiteRing_def (R : Type u) [CommRing R] :
    IsKaplanskyHermiteRing R =
      ∀ a b : R, ∃ (d : R) (U : GL (Fin 2) R), Matrix.vecMul ![a, b] U.val = ![d, 0] := by rfl

/-- Characterization of `IsKaplanskyHermiteRing`. -/
theorem isKaplanskyHermiteRing_iff {R : Type u} [CommRing R] :
    IsKaplanskyHermiteRing R ↔
      ∀ a b : R, ∃ (d : R) (U : GL (Fin 2) R), Matrix.vecMul ![a, b] U.val = ![d, 0] := Iff.rfl

private lemma dvd_of_vecMul_gl2 {R : Type u} [CommRing R] {a b d : R} {U : GL (Fin 2) R}
    (hU : Matrix.vecMul ![a, b] U.val = ![d, 0]) : d ∣ a ∧ d ∣ b := by
  have hrow : Matrix.vecMul ![d, 0] U⁻¹.val = ![a, b] := by
    rw [← hU, Matrix.vecMul_vecMul, show U.val * U⁻¹.val = 1 by change (U * U⁻¹).val = 1; simp,
      Matrix.vecMul_one]
  exact ⟨⟨U⁻¹.val 0 0, by simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
      (congrFun hrow 0).symm⟩,
    ⟨U⁻¹.val 0 1, by simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
      (congrFun hrow 1).symm⟩⟩

private lemma dvd_of_gl2_mulVec {R : Type u} [CommRing R] {a b d : R} {P : GL (Fin 2) R}
    (hP : P.val *ᵥ ![a, b] = ![d, 0]) : d ∣ a ∧ d ∣ b := by
  have hcol : P⁻¹.val *ᵥ ![d, 0] = ![a, b] := by
    rw [← hP, Matrix.mulVec_mulVec, show P⁻¹.val * P.val = 1 by change (P⁻¹ * P).val = 1; simp,
      Matrix.one_mulVec]
  exact ⟨⟨P⁻¹.val 0 0, by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using
      (congrFun hcol 0).symm⟩,
    ⟨P⁻¹.val 1 0, by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using
      (congrFun hcol 1).symm⟩⟩

/-- Factor-unimodular characterization of `IsKaplanskyHermiteRing`: a commutative ring $R$ is
Kaplansky Hermite if and only if every pair $(a_0, a_1) \in R^2$ admits a common factor $g$ and a
unimodular pair $(c_0, c_1)$ ($s_0 c_0 + s_1 c_1 = 1$) with $a_0 = c_0 g$ and $a_1 = c_1 g$. -/
theorem isKaplanskyHermiteRing_iff_factor_unimodular {R : Type u} [CommRing R] :
    IsKaplanskyHermiteRing R ↔
      ∀ a₀ a₁ : R, ∃ g c₀ c₁ s₀ s₁ : R,
        a₀ = c₀ * g ∧ a₁ = c₁ * g ∧ s₀ * c₀ + s₁ * c₁ = 1 := by
  constructor
  · intro h a b; obtain ⟨g, U, hU⟩ := h a b
    let V : Matrix (Fin 2) (Fin 2) R := U⁻¹.val
    have hVU : V * U.val = 1 := by change (U⁻¹ * U).val = 1; simp
    have hUV : U.val * V = 1 := by change (U * U⁻¹).val = 1; simp
    have hrow : Matrix.vecMul ![g, 0] V = ![a, b] := by
      rw [← hU, Matrix.vecMul_vecMul, hUV, Matrix.vecMul_one]
    exact ⟨g, V 0 0, V 0 1, U.val 0 0, U.val 1 0,
      by simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm] using (congrFun hrow 0).symm,
      by simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm] using (congrFun hrow 1).symm,
      by simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrFun (congrFun hVU 0) 0⟩
  · intro h a b; obtain ⟨g, c₀, c₁, s₀, s₁, ha, hb, hs⟩ := h a b
    let M : Matrix (Fin 2) (Fin 2) R := !![s₀, -c₁; s₁, c₀]
    have hdet : IsUnit M.det := by
      rw [Matrix.det_fin_two_of, show s₀ * c₀ - -c₁ * s₁ = 1 by rw [← hs]; ring]
      exact isUnit_one
    refine ⟨g, Matrix.GeneralLinearGroup.mk'' M hdet, ?_⟩
    change Matrix.vecMul ![a, b] M = ![g, 0]; ext j; fin_cases j
    · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, M, Matrix.of_apply]
      calc a * s₀ + b * s₁ = (s₀ * c₀ + s₁ * c₁) * g := by rw [ha, hb]; ring
        _ = g := by rw [hs, one_mul]
    · change Matrix.vecMul ![a, b] M 1 = ![g, 0] 1
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, M, Matrix.of_apply]
      rw [ha, hb]; ring

/-- Dual column-vector characterization of `IsKaplanskyHermiteRing`: every column vector
$[a, b]^T \in R^2$ can be left-multiplied by some $U \in \mathrm{GL}_2(R)$ into $[d, 0]^T$. -/
theorem isKaplanskyHermiteRing_iff_col2_gl2 {R : Type u} [CommRing R] :
    IsKaplanskyHermiteRing R ↔
      ∀ a b : R, ∃ (d : R) (U : GL (Fin 2) R), U.val *ᵥ ![a, b] = ![d, 0] := by
  constructor
  · intro h a b; obtain ⟨d, V, hV⟩ := h a b
    refine ⟨d, (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) V).unop, ?_⟩
    rw [Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv (Fin 2) V, Matrix.mulVec_transpose]
    exact hV
  · intro h a b; obtain ⟨d, U, hU⟩ := h a b
    refine ⟨d, (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) U).unop, ?_⟩
    rw [Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv (Fin 2) U, ← Matrix.mulVec_transpose]
    simpa [Matrix.transpose_transpose] using hU

/-- Every commutative Kaplansky Hermite ring is a Bézout ring (`IsBezout`). -/
theorem IsKaplanskyHermiteRing.isBezout {R : Type u} [CommRing R]
    (hR : IsKaplanskyHermiteRing R) : IsBezout R := by
  rw [IsBezout.iff_span_pair_isPrincipal]; intro a₀ a₁
  obtain ⟨g, c₀, c₁, s₀, s₁, ha₀, ha₁, hs⟩ :=
    isKaplanskyHermiteRing_iff_factor_unimodular.mp hR a₀ a₁
  have hspan : Ideal.span {a₀, a₁} = Ideal.span {g} := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_singleton.mpr ⟨c₀, by rw [ha₀, mul_comm]⟩,
        Ideal.mem_span_singleton.mpr ⟨c₁, by rw [ha₁, mul_comm]⟩⟩
    · rw [Ideal.span_singleton_le_iff_mem,
        show g = s₀ * a₀ + s₁ * a₁ by rw [ha₀, ha₁]; linear_combination -g * hs]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert a₀ _)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem a₀ rfl)))
  rw [hspan]; infer_instance

/-- Every Bézout integral domain is a Kaplansky Hermite ring. -/
theorem IsKaplanskyHermiteRing.of_isBezout_isDomain {D : Type u} [CommRing D] [IsDomain D]
    [IsBezout D] : IsKaplanskyHermiteRing D := by
  rw [isKaplanskyHermiteRing_iff_factor_unimodular]; intro a₀ a₁
  obtain ⟨g, hg⟩ := IsBezout.span_pair_isPrincipal a₀ a₁
  have hspan : Ideal.span {a₀, a₁} = Ideal.span {g} := hg
  have ha₀_mem : a₀ ∈ Ideal.span {g} := hspan ▸ Ideal.subset_span (Set.mem_insert a₀ _)
  have ha₁_mem : a₁ ∈ Ideal.span {g} :=
    hspan ▸ Ideal.subset_span (Set.mem_insert_of_mem a₀ (Set.mem_singleton a₁))
  by_cases hg0 : g = 0
  · subst hg0; simp only [Ideal.span_singleton_zero, Submodule.mem_bot] at ha₀_mem ha₁_mem
    exact ⟨0, 1, 0, 1, 0, by simp [ha₀_mem], by simp [ha₁_mem], by ring⟩
  · obtain ⟨c₀, hc₀⟩ := Ideal.mem_span_singleton.mp ha₀_mem
    obtain ⟨c₁, hc₁⟩ := Ideal.mem_span_singleton.mp ha₁_mem
    obtain ⟨s₀, s₁, hs⟩ := Ideal.mem_span_pair.mp (hspan ▸ Ideal.mem_span_singleton_self g)
    refine ⟨g, c₀, c₁, s₀, s₁, by rw [hc₀, mul_comm], by rw [hc₁, mul_comm], ?_⟩
    apply mul_right_cancel₀ hg0
    calc (s₀ * c₀ + s₁ * c₁) * g = s₀ * (g * c₀) + s₁ * (g * c₁) := by ring
      _ = 1 * g := by rw [← hc₀, ← hc₁, hs, one_mul]

/-- Finite Hermite factorization on `Fin (n + 1)`: over any commutative Kaplansky Hermite ring
$R$, every tuple $a : \mathrm{Fin}\,(n + 1) \to R$ factors as $a_i = c_i g$ with
$\sum_i s_i c_i = 1$. -/
theorem exists_factor_unimodular_fin_succ_of_isKaplanskyHermiteRing {R : Type u} [CommRing R]
    (hR : IsKaplanskyHermiteRing R) :
    ∀ {n : ℕ} (a : Fin (n + 1) → R),
      ∃ (g : R) (c s : Fin (n + 1) → R), (∀ i, a i = c i * g) ∧ ∑ i, s i * c i = 1
  | 0, a => ⟨a 0, fun _ ↦ 1, fun _ ↦ 1, fun i ↦ by fin_cases i; simp, by simp⟩
  | n + 1, a => by
    obtain ⟨g₁, c₁, s₁, ha₁, hs₁⟩ :=
      exists_factor_unimodular_fin_succ_of_isKaplanskyHermiteRing hR (fun i ↦ a i.castSucc)
    obtain ⟨g, u₀, u₁, t₀, t₁, hg₁, hlast, ht⟩ :=
      isKaplanskyHermiteRing_iff_factor_unimodular.mp hR g₁ (a (Fin.last (n + 1)))
    refine ⟨g, Fin.snoc (fun i ↦ c₁ i * u₀) u₁, Fin.snoc (fun i ↦ t₀ * s₁ i) t₁,
      Fin.lastCases (by simpa using hlast) (fun j ↦ by simp [ha₁ j, hg₁, mul_assoc]), ?_⟩
    rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
    calc (∑ i : Fin (n + 1), (t₀ * s₁ i) * (c₁ i * u₀)) + t₁ * u₁
        = t₀ * (∑ i : Fin (n + 1), s₁ i * c₁ i) * u₀ + t₁ * u₁ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact congrArg (· + t₁ * u₁) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ = 1 := by rw [hs₁, mul_one, ht]

/-- Finite Hermite factorization for any nonempty finite index type $\iota$: over any commutative
Kaplansky Hermite ring $R$, every family $a : \iota \to R$ factors as $a_i = c_i g$ with
$\sum_i s_i c_i = 1$. -/
theorem exists_factor_unimodular_of_isKaplanskyHermiteRing {R : Type u} [CommRing R]
    (hR : IsKaplanskyHermiteRing R) {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → R) :
    ∃ (g : R) (c s : ι → R), (∀ i, a i = c i * g) ∧ ∑ i, s i * c i = 1 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e : ι ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  obtain ⟨g, c, s, ha, hs⟩ :=
    exists_factor_unimodular_fin_succ_of_isKaplanskyHermiteRing hR (fun k ↦ a (e.symm k))
  refine ⟨g, c ∘ e, s ∘ e, fun i ↦ by simpa using ha (e i), ?_⟩
  simpa [Function.comp] using (Equiv.sum_comp e (fun k ↦ s k * c k)).trans hs

/-- Over a commutative Kaplansky Hermite ring $R$, every row vector
$v : \mathrm{Fin}\,(n + 1) \to R$ can be right-multiplied by some $U \in \mathrm{GL}_{n+1}(R)$ into
`Pi.single 0 d`. -/
theorem exists_gl_vecMul_eq_single_zero {R : Type u} [CommRing R]
    (hR : IsKaplanskyHermiteRing R) :
    ∀ {n : ℕ} (v : Fin (n + 1) → R),
      ∃ (d : R) (U : GL (Fin (n + 1)) R), Matrix.vecMul v U.val = Pi.single 0 d
  | 0, v => ⟨v 0, 1, by ext i; fin_cases i; simp⟩
  | n + 1, v => by
    obtain ⟨d₁, U₁, hU₁⟩ := exists_gl_vecMul_eq_single_zero hR (fun j : Fin (n + 1) ↦ v j.succ)
    let v₁ : Fin (n + 2) → R := Matrix.vecMul v (blockOneGL U₁).val
    have hv₁_succ : ∀ j : Fin (n + 1),
        v₁ j.succ = (Pi.single 0 d₁ : Fin (n + 1) → R) j := fun j ↦ by
      simp only [v₁, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, blockOneGL_zero_succ,
        blockOneGL_succ_succ, mul_zero, zero_add]
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_succ] using congrFun hU₁ j
    have hv₁_tail : ∀ j : Fin n, v₁ j.succ.succ = 0 := fun j ↦ by
      simpa [Pi.single_eq_of_ne (Fin.succ_ne_zero j)] using hv₁_succ j.succ
    obtain ⟨d, U₂, hU₂⟩ := hR (v₁ 0) (v₁ 1)
    refine ⟨d, blockOneGL U₁ * blockTopTwoGL U₂, ?_⟩
    rw [Units.val_mul, ← Matrix.vecMul_vecMul]
    exact vecMul_blockTopTwoGL_of_tail_zero hv₁_tail hU₂

/-- Dual column reduction over a commutative Kaplansky Hermite ring $R$: every column vector
$v : \mathrm{Fin}\,(n + 1) \to R$ can be left-multiplied by some $U \in \mathrm{GL}_{n+1}(R)$ into
`Pi.single 0 d`. -/
theorem exists_gl_mulVec_eq_single_zero {R : Type u} [CommRing R]
    (hR : IsKaplanskyHermiteRing R) {n : ℕ} (v : Fin (n + 1) → R) :
    ∃ (d : R) (U : GL (Fin (n + 1)) R), U.val *ᵥ v = Pi.single 0 d := by
  obtain ⟨d, V, hV⟩ := exists_gl_vecMul_eq_single_zero hR v
  refine ⟨d, (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin (n + 1)) V).unop, ?_⟩
  rw [Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv (Fin (n + 1)) V,
    Matrix.mulVec_transpose]
  exact hV

/-- Over a commutative Kaplansky Hermite ring $R$, every $2 \times 2$ matrix is right-equivalent
under $\mathrm{GL}_2(R)$ to a lower-triangular matrix `!![a, 0; b, c]`. -/
theorem exists_gl_mul_lowerTriangular_of_isKaplanskyHermiteRing {R : Type u} [CommRing R]
    (hR : IsKaplanskyHermiteRing R) (A : Matrix (Fin 2) (Fin 2) R) :
    ∃ (U : GL (Fin 2) R) (a b c : R), A * U.val = !![a, 0; b, c] := by
  obtain ⟨a, U, hU⟩ := hR (A 0 0) (A 0 1)
  refine ⟨U, a, (A * U.val) 1 0, (A * U.val) 1 1, ?_⟩
  have hrow0 : ∀ j : Fin 2, (A * U.val) 0 j = ![a, 0] j := fun j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hU j
  ext i j; fin_cases i <;> fin_cases j <;> first | exact hrow0 0 | exact hrow0 1 | rfl

/-- Over a commutative Kaplansky Hermite ring $R$, every $2 \times 2$ matrix is left-equivalent
under $\mathrm{GL}_2(R)$ to an upper-triangular matrix `!![a, b; 0, c]`. -/
theorem exists_gl_mul_upperTriangular_of_isKaplanskyHermiteRing {R : Type u} [CommRing R]
    (hR : IsKaplanskyHermiteRing R) (A : Matrix (Fin 2) (Fin 2) R) :
    ∃ (P : GL (Fin 2) R) (a b c : R), P.val * A = !![a, b; 0, c] := by
  obtain ⟨U, a, b, c, hU⟩ := exists_gl_mul_lowerTriangular_of_isKaplanskyHermiteRing hR Aᵀ
  let P : GL (Fin 2) R := (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) U).unop
  refine ⟨P, a, b, c, ?_⟩
  rw [show P.val * A = (Aᵀ * U.val)ᵀ by
    rw [Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv (Fin 2) U, Matrix.transpose_mul,
      Matrix.transpose_transpose], hU]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Bundled summary for Bézout integral domains: every Bézout domain is a Kaplansky Hermite ring,
so every $1 \times 2$ row reduces under $\mathrm{GL}_2(R)$ to $[d, 0]$, and every $2 \times 2$
matrix reduces on the right to lower-triangular form and on the left to upper-triangular form.
(Note that despite the historical suffix, this theorem gives $2 \times 2$ triangularization via
`exists_gl_mul_lowerTriangular_of_isKaplanskyHermiteRing` and
`exists_gl_mul_upperTriangular_of_isKaplanskyHermiteRing`, not diagonalization.) -/
theorem bezoutDomain_isKaplanskyHermite_diagonal2x2 {R : Type u}
    [CommRing R] [IsDomain R] [IsBezout R] :
    IsKaplanskyHermiteRing R ∧
      (∀ a b : R, ∃ (d : R) (U : GL (Fin 2) R), Matrix.vecMul ![a, b] U.val = ![d, 0]) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) R,
        ∃ (U : GL (Fin 2) R) (a b c : R), A * U.val = !![a, 0; b, c]) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) R,
        ∃ (P : GL (Fin 2) R) (a b c : R), P.val * A = !![a, b; 0, c]) :=
  ⟨IsKaplanskyHermiteRing.of_isBezout_isDomain, IsKaplanskyHermiteRing.of_isBezout_isDomain,
    exists_gl_mul_lowerTriangular_of_isKaplanskyHermiteRing
      IsKaplanskyHermiteRing.of_isBezout_isDomain,
    exists_gl_mul_upperTriangular_of_isKaplanskyHermiteRing
      IsKaplanskyHermiteRing.of_isBezout_isDomain⟩

end KaplanskyHermite

/-! ### Finitely generated torsion-free modules over Bézout domains are free -/

section FreeModuleBezout

private lemma free_of_span_fin {R : Type u} [CommRing R] [IsDomain R] [IsBezout R] :
    ∀ {n : ℕ} (M : Type v) [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
      (v : Fin n → M), Submodule.span R (Set.range v) = ⊤ → Module.Free R M
  | 0, M, _, _, _, v, hv => by
    have hbot : (⊤ : Submodule R M) = ⊥ := by
      rw [← hv, Set.range_eq_empty_iff.mpr inferInstance, Submodule.span_empty]
    exact @Module.Free.of_subsingleton R M _ _ _ <| subsingleton_iff.mpr fun x y ↦ by
      rw [(Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_top : x ∈ ⊥),
        (Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_top : y ∈ ⊥)]
  | n + 1, M, _, _, _, v, hv => by
    by_cases hv0 : v 0 = 0
    · have hv' : Submodule.span R (Set.range (v ∘ Fin.succ)) = ⊤ := by
        rw [← hv]; refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
        · rintro _ ⟨j, rfl⟩; exact ⟨j.succ, rfl⟩
        · rintro _ ⟨i, rfl⟩; refine Fin.cases ?_ (fun j ↦ Submodule.subset_span ⟨j, rfl⟩) i
          rw [hv0]; exact Submodule.zero_mem _
      exact free_of_span_fin M (v ∘ Fin.succ) hv'
    · let S : Submodule R M :=
        { carrier := {m : M | ∃ r : R, r ≠ 0 ∧ r • m ∈ Submodule.span R {v 0}}
          zero_mem' := ⟨1, one_ne_zero, by simp⟩
          add_mem' := fun ⟨rx, hrx, hx⟩ ⟨ry, hry, hy⟩ ↦ ⟨rx * ry, mul_ne_zero hrx hry, by
            rw [mul_smul, smul_add, smul_add, smul_comm rx ry]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy)⟩
          smul_mem' := fun c _ ⟨rx, hrx, hx⟩ ↦ ⟨rx, hrx, by
            rw [smul_comm]; exact Submodule.smul_mem _ _ hx⟩ }
      have htfQ : Module.IsTorsionFree R (M ⧸ S) :=
        Module.IsTorsionFree.of_smul_eq_zero fun c q hcq ↦ by
          induction q using Submodule.Quotient.induction_on with
          | H m =>
            by_cases hc : c = 0
            · exact Or.inl hc
            · right; obtain ⟨r, hr, hrm⟩ : c • m ∈ S := by
                change S.mkQ (c • m) = 0 at hcq; rwa [← LinearMap.mem_ker, Submodule.ker_mkQ] at hcq
              change S.mkQ m = 0; rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
              exact ⟨r * c, mul_ne_zero hr hc, by rwa [mul_smul]⟩
      have hv0_mem : v 0 ∈ S := ⟨1, one_ne_zero, by simp⟩
      have hvQ : Submodule.span R (Set.range (S.mkQ ∘ v ∘ Fin.succ)) = ⊤ := by
        rw [eq_top_iff]; intro q _
        induction q using Submodule.Quotient.induction_on with
        | H m =>
          have hqm : S.mkQ m ∈ Submodule.span R (S.mkQ '' Set.range v) := by
            rw [← Submodule.map_span]; exact Submodule.mem_map_of_mem (hv ▸ Submodule.mem_top)
          refine Submodule.span_le.mpr ?_ hqm; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          refine Fin.cases ?_ (fun j ↦ Submodule.subset_span ⟨j, rfl⟩) i
          have h0 : S.mkQ (v 0) = 0 :=
            LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact hv0_mem)
          change S.mkQ (v 0) ∈ _; rw [h0]; exact Submodule.zero_mem _
      have hfreeQ : Module.Free R (M ⧸ S) :=
        @free_of_span_fin R _ _ _ n (M ⧸ S) _ _ htfQ (S.mkQ ∘ v ∘ Fin.succ) hvQ
      have hprojQ : Module.Projective R (M ⧸ S) := Module.Projective.of_free
      obtain ⟨l, hl⟩ := LinearMap.exists_rightInverse_of_surjective S.mkQ (Submodule.range_mkQ S)
      let eSplit : M ≃ₗ[R] S × (M ⧸ S) :=
        ((LinearMap.exact_subtype_mkQ S).splitSurjectiveEquiv Subtype.coe_injective ⟨l, hl⟩).1
      have hfinM : Module.Finite R M := ⟨by rw [← hv]; exact Submodule.fg_span (Set.finite_range v)⟩
      have hfinProd : Module.Finite R (S × (M ⧸ S)) := Module.Finite.equiv eSplit
      have hfinS : Module.Finite R S :=
        Module.Finite.of_surjective (LinearMap.fst R S (M ⧸ S)) LinearMap.fst_surjective
      obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := S)
      let rfun : Fin k → R := fun i ↦ ((g i).2).choose
      let r : R := ∏ i : Fin k, rfun i
      have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ((g i).2).choose_spec.1
      have hr_all : ∀ x : S, r • (x : M) ∈ Submodule.span R {v 0} := by
        let T : Submodule R S :=
          { carrier := {x : S | r • (x : M) ∈ Submodule.span R {v 0}}
            zero_mem' := by simp
            add_mem' := fun hx hy ↦ by simpa [smul_add] using Submodule.add_mem _ hx hy
            smul_mem' := fun c _ hx ↦ by simpa [smul_comm r c] using Submodule.smul_mem _ c hx }
        have hT : T = ⊤ := by
          rw [eq_top_iff, ← hg, Submodule.span_le]; rintro _ ⟨i, rfl⟩
          change r • (g i : M) ∈ Submodule.span R {v 0}
          rw [show r = (∏ j ∈ Finset.univ.erase i, rfun j) * rfun i by
            rw [mul_comm]; exact (Finset.mul_prod_erase Finset.univ rfun (Finset.mem_univ i)).symm,
            mul_smul]
          exact Submodule.smul_mem _ _ ((g i).2).choose_spec.2
        exact fun x ↦ show x ∈ T from hT ▸ Submodule.mem_top
      have hcoeff : ∀ x : S, ∃ a : R, a • v 0 = r • (x : M) :=
        fun x ↦ Submodule.mem_span_singleton.mp (hr_all x)
      let φFun : S → R := fun x ↦ (hcoeff x).choose
      have hφ_spec : ∀ x : S, φFun x • v 0 = r • (x : M) := fun x ↦ (hcoeff x).choose_spec
      let φ : S →ₗ[R] R :=
        { toFun := φFun
          map_add' := fun x y ↦ smul_left_injective R hv0 <| by
            dsimp only; rw [add_smul, hφ_spec (x + y), hφ_spec x, hφ_spec y]; simp [smul_add]
          map_smul' := fun c x ↦ smul_left_injective R hv0 <| by
            dsimp only; rw [RingHom.id_apply, smul_eq_mul, mul_smul, hφ_spec (c • x), hφ_spec x]
            simp [smul_comm c r] }
      have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun x hx ↦
        Subtype.ext <| smul_right_injective M hr <| by
          change r • (x : M) = r • (0 : M)
          rw [smul_zero, ← hφ_spec x]; change φ x • v 0 = 0; rw [hx, zero_smul]
      let I : Ideal R := LinearMap.range φ
      obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG I (Submodule.fg_range φ)).principal
      have hI_ne_bot : I ≠ ⊥ := fun hbot ↦ by
        have h0 : φ ⟨v 0, hv0_mem⟩ = φ 0 := by
          rw [map_zero]; exact (Submodule.mem_bot R).mp (hbot ▸ LinearMap.mem_range_self φ _)
        exact hv0 (congrArg Subtype.val (hφ_inj h0))
      have hd0 : d ≠ 0 := fun h0 ↦ hI_ne_bot (by rw [hd, h0, Submodule.span_singleton_eq_bot])
      let ψ : R →ₗ[R] I :=
        { toFun := fun c ↦ ⟨c * d, hd ▸ Ideal.mem_span_singleton.mpr ⟨c, mul_comm c d⟩⟩
          map_add' := fun a b ↦ Subtype.ext (add_mul a b d)
          map_smul' := fun a b ↦ Subtype.ext (by simp [smul_eq_mul, mul_assoc]) }
      have hψ_bij : Function.Bijective ψ :=
        ⟨fun _ _ hab ↦ mul_right_cancel₀ hd0 (congrArg Subtype.val hab),
         fun ⟨_, hy⟩ ↦ let ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hd ▸ hy)
           ⟨c, Subtype.ext (hc ▸ mul_comm c d)⟩⟩
      have : Module.Free R S := Module.Free.of_equiv
        ((LinearEquiv.ofBijective ψ hψ_bij).trans (LinearEquiv.ofInjective φ hφ_inj).symm)
      exact Module.Free.of_equiv eSplit.symm

/-- **Kaplansky–Bourbaki theorem**: over any Bézout integral domain $R$, every finitely generated
torsion-free $R$-module $M$ is free. -/
theorem bezoutDomain_fgTorsionFree_isFreeModule {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M] :
    Module.Free R M := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  exact free_of_span_fin M v hv

end FreeModuleBezout

/-! ### Elementary-divisor rings and Kaplansky's $2 \times 2$ reduction theorem -/

section ElementaryDivisor

/-- An $m \times n$ matrix $A$ over a commutative ring $R$ is **Smith-diagonal** if there exists a
divisibility chain $d : \mathrm{Fin}\,(\min m\,n) \to R$ ($i \le j \implies d_i \mid d_j$) such that
$A_{i, j} = d_i$ when $i = j$ and $A_{i, j} = 0$ otherwise. -/
def IsSmithDiagonal {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∃ d : Fin (min m n) → R, (∀ i j : Fin (min m n), i ≤ j → d i ∣ d j) ∧
    ∀ (i : Fin m) (j : Fin n),
      A i j = if h : (i : ℕ) = (j : ℕ) then d ⟨i, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩ else 0

/-- Definitional unfolding of `IsSmithDiagonal`. -/
theorem isSmithDiagonal_def {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    IsSmithDiagonal A =
      ∃ d : Fin (min m n) → R, (∀ i j : Fin (min m n), i ≤ j → d i ∣ d j) ∧
        ∀ (i : Fin m) (j : Fin n),
          A i j = if h : (i : ℕ) = (j : ℕ) then d ⟨i, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩ else 0 := by
  rfl

/-- Characterization of `IsSmithDiagonal` via vanishing of off-diagonal entries and divisibility
along the main diagonal. -/
theorem isSmithDiagonal_iff {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    IsSmithDiagonal A ↔
      (∀ (i : Fin m) (j : Fin n), (i : ℕ) ≠ (j : ℕ) → A i j = 0) ∧
      ∀ (i j : Fin (min m n)), i ≤ j →
        A ⟨i, Nat.lt_of_lt_of_le i.2 (Nat.min_le_left m n)⟩
          ⟨i, Nat.lt_of_lt_of_le i.2 (Nat.min_le_right m n)⟩ ∣
        A ⟨j, Nat.lt_of_lt_of_le j.2 (Nat.min_le_left m n)⟩
          ⟨j, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right m n)⟩ := by
  constructor
  · rintro ⟨d, hd_dvd, hA⟩
    exact ⟨fun i j hij ↦ by simp [hA i j, hij], fun i j hij ↦ by simpa [hA] using hd_dvd i j hij⟩
  · rintro ⟨hoff, hdvd⟩
    refine ⟨fun k ↦ A ⟨k, Nat.lt_of_lt_of_le k.2 (Nat.min_le_left m n)⟩
        ⟨k, Nat.lt_of_lt_of_le k.2 (Nat.min_le_right m n)⟩, hdvd, fun i j ↦ ?_⟩
    by_cases hij : (i : ℕ) = (j : ℕ)
    · simp only [hij, ↓reduceDIte]; congr 1; exact Fin.ext (by simp [hij])
    · simp only [hij, ↓reduceDIte]; exact hoff i j hij

/-- Transposing a Smith-diagonal matrix yields a Smith-diagonal matrix. -/
theorem IsSmithDiagonal.transpose {R : Type u} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hA : IsSmithDiagonal A) : IsSmithDiagonal Aᵀ := by
  obtain ⟨d, hd_dvd, hA_eq⟩ := hA
  refine ⟨fun k ↦ d ⟨k, Nat.lt_min.mpr ⟨(Nat.lt_min.mp k.2).2, (Nat.lt_min.mp k.2).1⟩⟩,
    fun i j hij ↦ hd_dvd ⟨i, by omega⟩ ⟨j, by omega⟩ hij, fun j i ↦ ?_⟩
  rw [Matrix.transpose_apply, hA_eq i j]
  by_cases hji : (j : ℕ) = (i : ℕ)
  · simp only [hji, ↓reduceDIte]
  · simp [hji, Ne.symm hji]

/-- Scaling a Smith-diagonal matrix by any $r \in R$ yields a Smith-diagonal matrix. -/
theorem IsSmithDiagonal.smul {R : Type u} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (r : R) (hA : IsSmithDiagonal A) :
    IsSmithDiagonal (r • A) := by
  obtain ⟨d, hd_dvd, hA_eq⟩ := hA
  refine ⟨fun k ↦ r * d k, fun i j hij ↦ mul_dvd_mul_left r (hd_dvd i j hij), fun i j ↦ ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, hA_eq i j]; split_ifs <;> simp

/-- An $m \times n$ matrix $A$ over $R$ is **diagonal-reducible** if there exist
$P \in \mathrm{GL}_m(R)$ and $Q \in \mathrm{GL}_n(R)$ such that $P A Q$ is Smith-diagonal. -/
def IsDiagonalReducible {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∃ (P : GL (Fin m) R) (Q : GL (Fin n) R) (d : Fin (min m n) → R),
    (∀ i j : Fin (min m n), i ≤ j → d i ∣ d j) ∧
    ∀ (i : Fin m) (j : Fin n),
      (P.val * A * Q.val) i j =
        if h : (i : ℕ) = (j : ℕ) then d ⟨i, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩ else 0

/-- Definitional unfolding of `IsDiagonalReducible`. -/
theorem isDiagonalReducible_def {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    IsDiagonalReducible A =
      ∃ (P : GL (Fin m) R) (Q : GL (Fin n) R) (d : Fin (min m n) → R),
        (∀ i j : Fin (min m n), i ≤ j → d i ∣ d j) ∧
        ∀ (i : Fin m) (j : Fin n),
          (P.val * A * Q.val) i j =
            if h : (i : ℕ) = (j : ℕ) then d ⟨i, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩ else 0 := by rfl

/-- Characterization of `IsDiagonalReducible` via existence of `GL` multipliers yielding an
`IsSmithDiagonal` product. -/
theorem isDiagonalReducible_iff_exists_isSmithDiagonal {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    IsDiagonalReducible A ↔
      ∃ (P : GL (Fin m) R) (Q : GL (Fin n) R), IsSmithDiagonal (P.val * A * Q.val) := by rfl

/-- Equivalence characterization of `IsDiagonalReducible`. -/
theorem isDiagonalReducible_iff {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    IsDiagonalReducible A ↔
      ∃ (P : GL (Fin m) R) (Q : GL (Fin n) R) (d : Fin (min m n) → R),
        (∀ i j : Fin (min m n), i ≤ j → d i ∣ d j) ∧
        ∀ (i : Fin m) (j : Fin n),
          (P.val * A * Q.val) i j =
            if h : (i : ℕ) = (j : ℕ) then d ⟨i, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩ else 0 := by rfl

/-- `IsDiagonalReducible` is preserved under matrix transpose. -/
theorem IsDiagonalReducible.transpose {R : Type u} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hA : IsDiagonalReducible A) : IsDiagonalReducible Aᵀ := by
  obtain ⟨P, Q, hS⟩ := (isDiagonalReducible_iff_exists_isSmithDiagonal A).mp hA
  let Q' : GL (Fin n) R := (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) Q).unop
  let P' : GL (Fin m) R := (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin m) P).unop
  refine (isDiagonalReducible_iff_exists_isSmithDiagonal Aᵀ).mpr ⟨Q', P', ?_⟩
  rw [show Q'.val * Aᵀ * P'.val = (P.val * A * Q.val)ᵀ by
    rw [Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv (Fin n) Q,
      Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv (Fin m) P,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]]
  exact hS.transpose

/-- A matrix is diagonal-reducible if and only if its transpose is diagonal-reducible. -/
@[simp]
theorem isDiagonalReducible_transpose_iff {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : IsDiagonalReducible Aᵀ ↔ IsDiagonalReducible A :=
  ⟨fun h ↦ by simpa using h.transpose, fun h ↦ h.transpose⟩

/-- Left multiplication by `GL (Fin m) R` preserves `IsDiagonalReducible`. -/
theorem IsDiagonalReducible.gl_mul_left {R : Type u} [CommRing R] {m n : ℕ}
    (U : GL (Fin m) R) {A : Matrix (Fin m) (Fin n) R} (hA : IsDiagonalReducible A) :
    IsDiagonalReducible (U.val * A) := by
  obtain ⟨P, Q, d, hd, hPAQ⟩ := hA
  refine ⟨P * U⁻¹, Q, d, hd, fun i j ↦ ?_⟩
  rw [show (P * U⁻¹).val * (U.val * A) * Q.val = P.val * A * Q.val by
    rw [Units.val_mul, Matrix.mul_assoc P.val, ← Matrix.mul_assoc U⁻¹.val U.val A,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]]
  exact hPAQ i j

/-- Right multiplication by `GL (Fin n) R` preserves `IsDiagonalReducible`. -/
theorem IsDiagonalReducible.mul_gl_right {R : Type u} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (V : GL (Fin n) R) (hA : IsDiagonalReducible A) :
    IsDiagonalReducible (A * V.val) := by
  obtain ⟨P, Q, d, hd, hPAQ⟩ := hA
  refine ⟨P, V⁻¹ * Q, d, hd, fun i j ↦ ?_⟩
  rw [show P.val * (A * V.val) * (V⁻¹ * Q).val = P.val * A * Q.val by
    simp only [Units.val_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.val V⁻¹.val Q.val, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.one_mul]]
  exact hPAQ i j

/-- Left multiplication by `GL (Fin m) R` is an equivalence for `IsDiagonalReducible`. -/
@[simp]
theorem isDiagonalReducible_gl_mul_iff {R : Type u} [CommRing R] {m n : ℕ}
    (U : GL (Fin m) R) (A : Matrix (Fin m) (Fin n) R) :
    IsDiagonalReducible (U.val * A) ↔ IsDiagonalReducible A :=
  ⟨fun h ↦ by
    simpa [← Matrix.mul_assoc, ← Units.val_mul] using h.gl_mul_left U⁻¹, fun h ↦ h.gl_mul_left U⟩

/-- Right multiplication by `GL (Fin n) R` is an equivalence for `IsDiagonalReducible`. -/
@[simp]
theorem isDiagonalReducible_mul_gl_iff {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (V : GL (Fin n) R) :
    IsDiagonalReducible (A * V.val) ↔ IsDiagonalReducible A :=
  ⟨fun h ↦ by
    simpa [Matrix.mul_assoc, ← Units.val_mul] using h.mul_gl_right V⁻¹, fun h ↦ h.mul_gl_right V⟩

/-- Scalar multiplication by any $r \in R$ preserves `IsDiagonalReducible`. -/
theorem IsDiagonalReducible.smul {R : Type u} [CommRing R] {m n : ℕ}
    (r : R) {A : Matrix (Fin m) (Fin n) R} (hA : IsDiagonalReducible A) :
    IsDiagonalReducible (r • A) := by
  obtain ⟨P, Q, hS⟩ := (isDiagonalReducible_iff_exists_isSmithDiagonal A).mp hA
  refine (isDiagonalReducible_iff_exists_isSmithDiagonal (r • A)).mpr ⟨P, Q, ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul]; exact hS.smul r

/-- Every $0 \times n$ matrix is diagonal-reducible. -/
theorem IsDiagonalReducible.of_zero_left {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin 0) (Fin n) R) : IsDiagonalReducible A :=
  ⟨1, 1, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- Every $m \times 0$ matrix is diagonal-reducible. -/
theorem IsDiagonalReducible.of_zero_right {R : Type u} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin 0) R) : IsDiagonalReducible A :=
  ⟨1, 1, fun i ↦ Fin.elim0 (Fin.cast (Nat.min_zero m) i),
    fun i ↦ Fin.elim0 (Fin.cast (Nat.min_zero m) i), fun _ j ↦ Fin.elim0 j⟩

/-- The zero matrix of any dimensions is diagonal-reducible. -/
theorem IsDiagonalReducible.of_zero {R : Type u} [CommRing R] (m n : ℕ) :
    IsDiagonalReducible (0 : Matrix (Fin m) (Fin n) R) :=
  ⟨1, 1, 0, fun _ _ _ ↦ dvd_refl 0, fun i j ↦ by simp⟩

/-- A commutative ring $R$ is an **elementary-divisor ring** (Kaplansky 1949) if every finite
matrix over $R$ is diagonal-reducible. -/
def IsElementaryDivisorRing (R : Type u) [CommRing R] : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R), IsDiagonalReducible A

/-- Definitional unfolding of `IsElementaryDivisorRing`. -/
theorem isElementaryDivisorRing_def (R : Type u) [CommRing R] :
    IsElementaryDivisorRing R =
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R), IsDiagonalReducible A := by rfl

/-- Characterization of `IsElementaryDivisorRing`. -/
theorem isElementaryDivisorRing_iff {R : Type u} [CommRing R] :
    IsElementaryDivisorRing R ↔
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R), IsDiagonalReducible A := Iff.rfl

/-- Transport of `IsElementaryDivisorRing` along a ring isomorphism `R ≃+* S`. -/
theorem IsElementaryDivisorRing.of_ringEquiv {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (e : R ≃+* S) (hR : IsElementaryDivisorRing R) :
    IsElementaryDivisorRing S := by
  intro m n A
  obtain ⟨P, Q, d, hd, hPAQ⟩ := hR m n (A.map e.symm)
  refine ⟨P.map e.toRingHom, Q.map e.toRingHom, e ∘ d, fun i j hij ↦ map_dvd e (hd i j hij),
    fun i j ↦ ?_⟩
  rw [show ((P.map e.toRingHom).val * A * (Q.map e.toRingHom).val) i j =
      e ((P.val * A.map e.symm * Q.val) i j) by
    simp only [Matrix.mul_apply, Matrix.GeneralLinearGroup.map_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, Matrix.map_apply, map_sum, map_mul, e.apply_symm_apply], hPAQ i j]
  split_ifs <;> simp

/-- Congruence of `IsElementaryDivisorRing` under a ring isomorphism `R ≃+* S`. -/
theorem isElementaryDivisorRing_congr {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) : IsElementaryDivisorRing R ↔ IsElementaryDivisorRing S :=
  ⟨IsElementaryDivisorRing.of_ringEquiv e, IsElementaryDivisorRing.of_ringEquiv e.symm⟩

/-- Kaplansky's $2 \times 2$ triangular condition: every lower-triangular $2 \times 2$ matrix
`!![a, 0; b, c]` whose entries generate the unit ideal is diagonal-reducible. -/
def HasKaplanskyTriangular2x2 (R : Type u) [CommRing R] : Prop :=
  ∀ a b c : R, Ideal.span ({a, b, c} : Set R) = ⊤ → IsDiagonalReducible !![a, 0; b, c]

/-- Definitional unfolding of `HasKaplanskyTriangular2x2`. -/
theorem hasKaplanskyTriangular2x2_def (R : Type u) [CommRing R] :
    HasKaplanskyTriangular2x2 R =
      ∀ a b c : R, Ideal.span ({a, b, c} : Set R) = ⊤ → IsDiagonalReducible !![a, 0; b, c] := by rfl

/-- Characterization of `HasKaplanskyTriangular2x2`. -/
theorem hasKaplanskyTriangular2x2_iff {R : Type u} [CommRing R] :
    HasKaplanskyTriangular2x2 R ↔
      ∀ a b c : R, Ideal.span ({a, b, c} : Set R) = ⊤ → IsDiagonalReducible !![a, 0; b, c] :=
        Iff.rfl

private def matrixEntries {R : Type u} {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) : Set R :=
  Set.range (fun p : Fin m × Fin n ↦ A p.1 p.2)

private lemma mem_ideal_span_matrixEntries_mul {R : Type u} [CommRing R] {k l m n : ℕ}
    (X : Matrix (Fin k) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) (Y : Matrix (Fin n) (Fin l) R)
    (i : Fin k) (j : Fin l) : (X * B * Y) i j ∈ Ideal.span (matrixEntries B) := by
  rw [Matrix.mul_apply]; refine Submodule.sum_mem _ fun b _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]; refine Submodule.sum_mem _ fun a _ ↦ ?_
  rw [show (X i a * B a b) * Y b j = (X i a * Y b j) * B a b by ring]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(a, b), rfl⟩)

private lemma ideal_span_matrixEntries_gl_mul_gl {R : Type u} [CommRing R] {m n : ℕ}
    (P : GL (Fin m) R) (A : Matrix (Fin m) (Fin n) R) (Q : GL (Fin n) R) :
    Ideal.span (matrixEntries (P.val * A * Q.val)) = Ideal.span (matrixEntries A) := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]; rintro _ ⟨⟨i, j⟩, rfl⟩
    exact mem_ideal_span_matrixEntries_mul P.val A Q.val i j
  · rw [Ideal.span_le]; rintro _ ⟨⟨i, j⟩, rfl⟩
    have hP : P⁻¹.val * P.val = 1 := by change (P⁻¹ * P).val = 1; simp
    have hQ : Q.val * Q⁻¹.val = 1 := by change (Q * Q⁻¹).val = 1; simp
    have hA : A = P⁻¹.val * (P.val * A * Q.val) * Q⁻¹.val := by
      calc A = (P⁻¹.val * P.val) * A * (Q.val * Q⁻¹.val) := by
            rw [hP, hQ, Matrix.one_mul, Matrix.mul_one]
        _ = P⁻¹.val * (P.val * A * Q.val) * Q⁻¹.val := by simp only [Matrix.mul_assoc]
    have hmem := mem_ideal_span_matrixEntries_mul P⁻¹.val (P.val * A * Q.val) Q⁻¹.val i j
    rwa [← hA] at hmem

private lemma ideal_span_matrixEntries_triangular2x2 {R : Type u} [CommRing R] (a b c : R) :
    Ideal.span (matrixEntries !![a, 0; b, c]) = Ideal.span {a, b, c} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]; rintro _ ⟨⟨i, j⟩, rfl⟩
    change !![a, 0; b, c] i j ∈ Ideal.span ({a, b, c} : Set R)
    fin_cases i <;> fin_cases j
    · exact Ideal.subset_span (Set.mem_insert a _)
    · exact Ideal.zero_mem _
    · exact Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_insert b _))
    · exact Ideal.subset_span
        (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c)))
  · rw [Ideal.span_le]; rintro x (rfl | rfl | rfl)
    · exact Ideal.subset_span ⟨(0, 0), rfl⟩
    · exact Ideal.subset_span ⟨(1, 0), rfl⟩
    · exact Ideal.subset_span ⟨(1, 1), rfl⟩

private lemma exists_gl_mul_diag_one_of_triangular2x2 {R : Type u} [CommRing R]
    (hTri : HasKaplanskyTriangular2x2 R) {a b c : R} (hspan : Ideal.span ({a, b, c} : Set R) = ⊤) :
    ∃ (P Q : GL (Fin 2) R) (d : R), P.val * !![a, 0; b, c] * Q.val = !![1, 0; 0, d] := by
  obtain ⟨P, Q, d, hd, hPAQ⟩ := hTri a b c hspan
  let i0 : Fin (min 2 2) := ⟨0, by decide⟩; let i1 : Fin (min 2 2) := ⟨1, by decide⟩
  have htop : Ideal.span (matrixEntries (P.val * !![a, 0; b, c] * Q.val)) = ⊤ := by
    rw [ideal_span_matrixEntries_gl_mul_gl, ideal_span_matrixEntries_triangular2x2, hspan]
  have hle : Ideal.span (matrixEntries (P.val * !![a, 0; b, c] * Q.val)) ≤ Ideal.span {d i0} := by
    rw [Ideal.span_le]; rintro _ ⟨⟨i, j⟩, rfl⟩
    change (P.val * !![a, 0; b, c] * Q.val) i j ∈ Ideal.span {d i0}
    rw [hPAQ i j]; fin_cases i <;> fin_cases j
    · exact Ideal.subset_span (Set.mem_singleton (d i0))
    · exact Ideal.zero_mem _
    · exact Ideal.zero_mem _
    · exact Ideal.mem_span_singleton.mpr (hd i0 i1 (by decide))
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_top.mp (eq_top_iff.mpr (htop ▸ hle))
  refine ⟨Matrix.GeneralLinearGroup.rowScale (0 : Fin 2) u⁻¹ * P, Q, d i1, ?_⟩
  rw [show (Matrix.GeneralLinearGroup.rowScale (0 : Fin 2) u⁻¹ * P).val * !![a, 0; b, c] *
      Q.val = Matrix.rowScale (0 : Fin 2) (u⁻¹ : Rˣ).val * (P.val * !![a, 0; b, c] * Q.val) by
    simp only [Units.val_mul, Matrix.mul_assoc]; rfl, Matrix.rowScale_mul]
  ext i j; fin_cases i <;> fin_cases j <;> dsimp
  · rw [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, hPAQ 0 0]
    change (u⁻¹ : Rˣ).val * d i0 = 1
    rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  · simp [hPAQ 0 1]
  · simp [hPAQ 1 0]
  · simp [hPAQ 1 1, i1]

private lemma exists_gl_mul_two_rows_unit_topLeft {R : Type u} [CommRing R]
    (hHerm : IsKaplanskyHermiteRing R) (hTri : HasKaplanskyTriangular2x2 R) :
    ∀ {n : ℕ} (A : Matrix (Fin 2) (Fin (n + 1)) R),
      Ideal.span (matrixEntries A) = ⊤ →
      ∃ (P : GL (Fin 2) R) (Q : GL (Fin (n + 1)) R), (P.val * A * Q.val) 0 = Pi.single 0 1
  | 0, A, hspan => by
    obtain ⟨d, P, hP⟩ := isKaplanskyHermiteRing_iff_col2_gl2.mp hHerm (A 0 0) (A 1 0)
    have hPA : ∀ i, (P.val * A) i 0 = ![d, 0] i := fun i ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hP i
    have htop : Ideal.span (matrixEntries (P.val * A * (1 : GL (Fin 1) R).val)) = ⊤ := by
      rw [ideal_span_matrixEntries_gl_mul_gl, hspan]
    have hle : Ideal.span (matrixEntries (P.val * A * (1 : GL (Fin 1) R).val)) ≤
        Ideal.span {d} := by
      rw [Ideal.span_le]; rintro _ ⟨⟨i, j⟩, rfl⟩
      change (P.val * A * (1 : GL (Fin 1) R).val) i j ∈ Ideal.span {d}
      simp only [Units.val_one, Matrix.mul_one]; fin_cases i <;> fin_cases j <;> simp [hPA 0, hPA 1]
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_top.mp (eq_top_iff.mpr (htop ▸ hle))
    refine ⟨Matrix.GeneralLinearGroup.rowScale (0 : Fin 2) u⁻¹ * P, 1, ?_⟩
    rw [show (Matrix.GeneralLinearGroup.rowScale (0 : Fin 2) u⁻¹ * P).val * A *
        (1 : GL (Fin 1) R).val = Matrix.rowScale (0 : Fin 2) (u⁻¹ : Rˣ).val * (P.val * A) by
      simp only [Units.val_mul, Units.val_one, Matrix.mul_one, Matrix.mul_assoc]; rfl,
      Matrix.rowScale_mul]
    ext j; fin_cases j; simp [hPA 0, hu]
  | k + 1, A, hspan => by
    obtain ⟨a, Q₁, hQ₁⟩ := exists_gl_vecMul_eq_single_zero hHerm (A 0)
    let A₁ : Matrix (Fin 2) (Fin (k + 2)) R := A * Q₁.val
    have hA₁_row0 : A₁ 0 = Pi.single 0 a := by
      ext j; simpa [A₁, Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun hQ₁ j
    obtain ⟨c, Q₂', hQ₂'⟩ :=
      exists_gl_vecMul_eq_single_zero hHerm (fun j : Fin (k + 1) ↦ A₁ 1 j.succ)
    let Q₂ : GL (Fin (k + 2)) R := blockOneGL Q₂'; let b : R := A₁ 1 0
    have hA₂_00 : (A₁ * Q₂.val) 0 0 = a := by rw [mul_blockOneGL_zero]; exact congrFun hA₁_row0 0
    have hA₂_0s : ∀ j : Fin (k + 1), (A₁ * Q₂.val) 0 j.succ = 0 := fun j ↦ by
      rw [mul_blockOneGL_succ]; exact Finset.sum_eq_zero fun l _ ↦ by
        rw [show A₁ 0 l.succ = 0 by
          simpa [Pi.single_eq_of_ne (Fin.succ_ne_zero l)] using congrFun hA₁_row0 l.succ, zero_mul]
    have hA₂_10 : (A₁ * Q₂.val) 1 0 = b := mul_blockOneGL_zero A₁ Q₂' 1
    have hA₂_11 : (A₁ * Q₂.val) 1 1 = c := by
      change (A₁ * Q₂.val) 1 (Fin.succ 0) = c; rw [mul_blockOneGL_succ]
      simpa [Matrix.vecMul, dotProduct] using congrFun hQ₂' 0
    have hA₂_1tail : ∀ j : Fin k, (A₁ * Q₂.val) 1 j.succ.succ = 0 := fun j ↦ by
      rw [mul_blockOneGL_succ]
      simpa [Matrix.vecMul, dotProduct, Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
        using congrFun hQ₂' j.succ
    have hA₂_span : Ideal.span ({a, b, c} : Set R) = ⊤ := by
      have htop : Ideal.span (matrixEntries (A₁ * Q₂.val)) = ⊤ := by
        simpa [A₁, Matrix.mul_assoc] using
          (ideal_span_matrixEntries_gl_mul_gl (1 : GL (Fin 2) R) A (Q₁ * Q₂)).trans hspan
      refine eq_top_iff.mpr (htop ▸ Ideal.span_le.mpr ?_)
      rintro _ ⟨⟨i, j⟩, rfl⟩
      fin_cases i
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · change (A₁ * Q₂.val) 0 0 ∈ _; rw [hA₂_00]; exact Ideal.subset_span (Set.mem_insert a _)
        · change (A₁ * Q₂.val) 0 j'.succ ∈ _; rw [hA₂_0s j']; exact Ideal.zero_mem _
      · refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun l ↦ ?_) j') j
        · change (A₁ * Q₂.val) 1 0 ∈ _; rw [hA₂_10]
          exact Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_insert b _))
        · change (A₁ * Q₂.val) 1 1 ∈ _; rw [hA₂_11]
          exact Ideal.subset_span
            (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c)))
        · change (A₁ * Q₂.val) 1 l.succ.succ ∈ _; rw [hA₂_1tail l]; exact Ideal.zero_mem _
    obtain ⟨P, Q₃', _, hPQ₃⟩ := exists_gl_mul_diag_one_of_triangular2x2 hTri hA₂_span
    let Q₃ : GL (Fin (k + 2)) R := blockTopTwoGL Q₃'
    refine ⟨P, Q₁ * Q₂ * Q₃, ?_⟩
    rw [show P.val * A * (Q₁ * Q₂ * Q₃).val = P.val * ((A₁ * Q₂.val) * Q₃.val) by
      simp [A₁, Matrix.mul_assoc]]
    ext j
    have htail : ∀ r : Fin 2, ∀ l : Fin k, (A₁ * Q₂.val) r l.succ.succ = 0 := fun r l ↦ by
      fin_cases r
      · exact hA₂_0s l.succ
      · exact hA₂_1tail l
    have h0_sum : ∀ c₀ : Fin (k + 2), ((A₁ * Q₂.val) * Q₃.val) 0 c₀ = a * Q₃.val 0 c₀ :=
      fun c₀ ↦ by
        rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, hA₂_00, hA₂_0s 0, zero_mul,
          zero_add, Finset.sum_eq_zero fun l _ ↦ by rw [htail 0 l, zero_mul], add_zero]
    have h1_sum : ∀ c₀ : Fin (k + 2),
        ((A₁ * Q₂.val) * Q₃.val) 1 c₀ = b * Q₃.val 0 c₀ + c * Q₃.val 1 c₀ := fun c₀ ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, hA₂_10, Fin.succ_zero_eq_one,
        hA₂_11, Finset.sum_eq_zero fun l _ ↦ by rw [htail 1 l, zero_mul], add_zero]
    refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun l ↦ ?_) j') j
    · rw [Matrix.mul_apply, Fin.sum_univ_two, h0_sum 0, h1_sum 0]
      have h00 : (P.val 0 0 * a + P.val 0 1 * b) * Q₃'.val 0 0 +
          P.val 0 1 * c * Q₃'.val 1 0 = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hPQ₃ 0) 0
      simp only [Q₃, blockTopTwoGL_val, finTwoSumEquiv_symm_zero, finTwoSumEquiv_symm_one,
        Matrix.fromBlocks_apply₁₁, Pi.single_eq_same]
      rw [← h00]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Fin.succ_zero_eq_one, h0_sum 1, h1_sum 1]
      have h01 : (P.val 0 0 * a + P.val 0 1 * b) * Q₃'.val 0 1 +
          P.val 0 1 * c * Q₃'.val 1 1 = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hPQ₃ 0) 1
      have hne : (1 : Fin (k + 2)) ≠ 0 := by rw [← Fin.succ_zero_eq_one]; exact Fin.succ_ne_zero 0
      simp only [Q₃, blockTopTwoGL_val, finTwoSumEquiv_symm_zero, finTwoSumEquiv_symm_one,
        Matrix.fromBlocks_apply₁₁, Pi.single_eq_of_ne hne]
      rw [← h01]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, h0_sum l.succ.succ, h1_sum l.succ.succ]
      simp [Q₃, blockTopTwoGL_val, finTwoSumEquiv_symm_zero, finTwoSumEquiv_symm_one,
        finTwoSumEquiv_symm_succ_succ]

private lemma exists_gl_mul_unit_topLeft {R : Type u} [CommRing R]
    (hHerm : IsKaplanskyHermiteRing R) (hTri : HasKaplanskyTriangular2x2 R) :
    ∀ {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) R),
      Ideal.span (matrixEntries A) = ⊤ →
      ∃ (P : GL (Fin (m + 1)) R) (Q : GL (Fin (n + 1)) R),
        (P.val * A * Q.val) 0 = Pi.single 0 1 ∧ ∀ i : Fin m, (P.val * A * Q.val) i.succ 0 = 0
  | 0, n, A, hspan => by
    obtain ⟨d, Q, hQ⟩ := exists_gl_vecMul_eq_single_zero hHerm (A 0)
    have hAQ : (A * Q.val) 0 = (Pi.single 0 d : Fin (n + 1) → R) := by
      ext j; simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun hQ j
    have htop : Ideal.span (matrixEntries ((1 : GL (Fin 1) R).val * A * Q.val)) = ⊤ := by
      rw [ideal_span_matrixEntries_gl_mul_gl, hspan]
    have hle : Ideal.span (matrixEntries ((1 : GL (Fin 1) R).val * A * Q.val)) ≤
        Ideal.span {d} := by
      rw [Ideal.span_le]; rintro _ ⟨⟨i, j⟩, rfl⟩
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      change ((1 : GL (Fin 1) R).val * A * Q.val) 0 j ∈ Ideal.span {d}
      simp only [Units.val_one, Matrix.one_mul, hAQ]
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj]
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_top.mp (eq_top_iff.mpr (htop ▸ hle))
    refine ⟨Matrix.GeneralLinearGroup.rowScale (0 : Fin 1) u⁻¹, Q, ?_, fun i ↦ Fin.elim0 i⟩
    rw [show (Matrix.GeneralLinearGroup.rowScale (0 : Fin 1) u⁻¹).val * A * Q.val =
        Matrix.rowScale (0 : Fin 1) (u⁻¹ : Rˣ).val * (A * Q.val) by rw [Matrix.mul_assoc]; rfl,
      Matrix.rowScale_mul]
    ext j; simp only [Matrix.updateRow_self, Matrix.row_apply, Pi.smul_apply, smul_eq_mul, hAQ]
    by_cases hj : j = 0
    · subst hj; simp [hu]
    · simp [hj]
  | m + 1, n, A, hspan => by
    obtain ⟨g, c, s, hAtop, hsc⟩ := exists_factor_unimodular_of_isKaplanskyHermiteRing hHerm
      (fun p : Fin (m + 1) × Fin (n + 1) ↦ A p.1.castSucc p.2)
    let C : Matrix (Fin (m + 1)) (Fin (n + 1)) R := fun i j ↦ c (i, j)
    have hCspan : Ideal.span (matrixEntries C) = ⊤ := by
      rw [Ideal.eq_top_iff_one, ← hsc]
      exact Submodule.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p, rfl⟩)
    obtain ⟨P₁, Q₁, hC_row0, _⟩ := exists_gl_mul_unit_topLeft hHerm hTri C hCspan
    let P₁_big : GL (Fin (m + 2)) R := blockInitGL P₁
    let A₁ : Matrix (Fin (m + 2)) (Fin (n + 1)) R := P₁_big.val * A * Q₁.val
    have hP₁A : ∀ (i : Fin (m + 1)) (l : Fin (n + 1)),
        (P₁_big.val * A) i.castSucc l = g * (P₁.val * C) i l := fun i l ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, blockInitGL_castSucc_last, zero_mul, add_zero,
        Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [blockInitGL_castSucc_castSucc, show A k.castSucc l = C k l * g from hAtop (k, l)]; ring
    have hA₁_top : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
        A₁ i.castSucc j = g * (P₁.val * C * Q₁.val) i j := fun i j ↦ by
      change ((P₁_big.val * A) * Q₁.val) i.castSucc j = g * ((P₁.val * C) * Q₁.val) i j
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hP₁A i l]; ring
    have hA₁_row0 : A₁ 0 = Pi.single 0 g := by
      ext j; have h0 := hA₁_top 0 j; rw [Fin.castSucc_zero] at h0
      rw [h0, congrFun hC_row0 j]; by_cases hj : j = 0 <;> simp [hj]
    let M : Matrix (Fin 2) (Fin (n + 1)) R :=
      Matrix.of fun r j ↦ if r = 0 then A₁ 0 j else A₁ (Fin.last (m + 1)) j
    have hMspan : Ideal.span (matrixEntries M) = ⊤ := by
      have htop : Ideal.span (matrixEntries A₁) = ⊤ :=
        (ideal_span_matrixEntries_gl_mul_gl P₁_big A Q₁).trans hspan
      refine eq_top_iff.mpr (htop ▸ Ideal.span_le.mpr ?_)
      rintro _ ⟨⟨i, j⟩, rfl⟩
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · change A₁ (Fin.last (m + 1)) j ∈ _
        rw [show A₁ (Fin.last (m + 1)) j = M 1 j by simp [M]]
        exact Ideal.subset_span ⟨(1, j), rfl⟩
      · change A₁ i'.castSucc j ∈ _
        rw [hA₁_top i' j, show g = M 0 0 by
          have h0 := congrFun hA₁_row0 0; simp only [Pi.single_eq_same] at h0
          simpa [M] using h0.symm, mul_comm]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(0, 0), rfl⟩)
    obtain ⟨P₂, Q₂, hM_row0⟩ := exists_gl_mul_two_rows_unit_topLeft hHerm hTri M hMspan
    let S : GL (Fin (m + 2)) R :=
      Matrix.GeneralLinearGroup.swap R (1 : Fin (m + 2)) (Fin.last (m + 1))
    let P₂_big : GL (Fin (m + 2)) R := S * blockTopTwoGL (n := m) P₂ * S
    let A₂ : Matrix (Fin (m + 2)) (Fin (n + 1)) R := P₂_big.val * A₁ * Q₂.val
    have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
    have h0last : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
    have hSA₁_0 : ∀ j : Fin (n + 1), (S.val * A₁) 0 j = M 0 j := fun j ↦ by
      change (Matrix.swap R (1 : Fin (m + 2)) (Fin.last (m + 1)) * A₁) 0 j = M 0 j
      rw [Matrix.swap_mul_of_ne h01 h0last]; simp [M]
    have hSA₁_1 : ∀ j : Fin (n + 1), (S.val * A₁) 1 j = M 1 j := fun j ↦ by
      change (Matrix.swap R (1 : Fin (m + 2)) (Fin.last (m + 1)) * A₁) 1 j = M 1 j
      rw [Matrix.swap_mul_apply_left]; simp [M]
    have hA₂_row0 : A₂ 0 = Pi.single 0 1 := by
      ext j
      rw [show A₂ = S.val * ((blockTopTwoGL (n := m) P₂).val * (S.val * A₁) * Q₂.val) by
        simp only [A₂, P₂_big, Units.val_mul, Matrix.mul_assoc]]
      change (Matrix.swap R (1 : Fin (m + 2)) (Fin.last (m + 1)) *
        ((blockTopTwoGL (n := m) P₂).val * (S.val * A₁) * Q₂.val)) 0 j =
        (Pi.single 0 1 : Fin (n + 1) → R) j
      rw [Matrix.swap_mul_of_ne h01 h0last]
      have hmid : ((blockTopTwoGL (n := m) P₂).val * (S.val * A₁) * Q₂.val) 0 j =
          (P₂.val * M * Q₂.val) 0 j := by
        rw [Matrix.mul_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
        simp only [blockTopTwoGL_val, finTwoSumEquiv_symm_zero, finTwoSumEquiv_symm_one,
          finTwoSumEquiv_symm_succ_succ, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hSA₁_0 l, hSA₁_1 l,
          Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmid, congrFun hM_row0 j]
    let E : GL (Fin (m + 2)) R := lowerColClearGL (fun i : Fin (m + 1) ↦ -A₂ i.succ 0)
    obtain ⟨hE0, hEs⟩ := lowerColClearGL_mul_eq A₂ hA₂_row0
    exact ⟨E * P₂_big * P₁_big, Q₁ * Q₂,
      by simpa [E, A₂, A₁, Units.val_mul, Matrix.mul_assoc] using hE0,
      by simpa [E, A₂, A₁, Units.val_mul, Matrix.mul_assoc] using hEs⟩

private lemma isDiagonalReducible_of_kaplansky {R : Type u} [CommRing R]
    (hHerm : IsKaplanskyHermiteRing R) (hTri : HasKaplanskyTriangular2x2 R) :
    ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) R), IsDiagonalReducible A
  | 0, _, A => IsDiagonalReducible.of_zero_left A
  | _ + 1, 0, A => IsDiagonalReducible.of_zero_right A
  | m + 1, k + 1, A => by
    obtain ⟨d₀, c, s, hA, hsc⟩ := exists_factor_unimodular_of_isKaplanskyHermiteRing hHerm
      (fun p : Fin (m + 1) × Fin (k + 1) ↦ A p.1 p.2)
    let A' : Matrix (Fin (m + 1)) (Fin (k + 1)) R := fun i j ↦ c (i, j)
    have hA_eq : A = d₀ • A' := by
      ext i j; rw [Matrix.smul_apply, smul_eq_mul, mul_comm]; exact hA (i, j)
    have hA'span : Ideal.span (matrixEntries A') = ⊤ := by
      rw [Ideal.eq_top_iff_one, ← hsc]
      exact Submodule.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p, rfl⟩)
    obtain ⟨P₁, Q₁, hrow0, hcol0⟩ := exists_gl_mul_unit_topLeft hHerm hTri A' hA'span
    let M : Matrix (Fin (m + 1)) (Fin (k + 1)) R := P₁.val * A' * Q₁.val
    let B' : Matrix (Fin m) (Fin k) R := fun i j ↦ M i.succ j.succ
    obtain ⟨P₂, Q₂, d', hd', hB'⟩ := isDiagonalReducible_of_kaplansky hHerm hTri B'
    let P : GL (Fin (m + 1)) R := blockOneGL P₂ * P₁
    let Q : GL (Fin (k + 1)) R := Q₁ * blockOneGL Q₂
    have hPMQ_00 : ((blockOneGL P₂).val * M * (blockOneGL Q₂).val) 0 0 = 1 := by
      rw [mul_blockOneGL_zero, blockOneGL_mul_zero]; simpa [M] using congrFun hrow0 0
    have hPMQ_0s : ∀ j : Fin k,
        ((blockOneGL P₂).val * M * (blockOneGL Q₂).val) 0 j.succ = 0 := fun j ↦ by
      rw [mul_blockOneGL_succ]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [blockOneGL_mul_zero, show M 0 l.succ = 0 by
        simpa [M, Pi.single_eq_of_ne (Fin.succ_ne_zero l)] using congrFun hrow0 l.succ, zero_mul]
    have hPMQ_s0 : ∀ i : Fin m,
        ((blockOneGL P₂).val * M * (blockOneGL Q₂).val) i.succ 0 = 0 := fun i ↦ by
      rw [mul_blockOneGL_zero, blockOneGL_mul_succ]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [show M l.succ 0 = 0 from hcol0 l, mul_zero]
    have hPMQ_ss : ∀ (i : Fin m) (j : Fin k),
        ((blockOneGL P₂).val * M * (blockOneGL Q₂).val) i.succ j.succ =
          (P₂.val * B' * Q₂.val) i j := fun i j ↦ by
      rw [mul_blockOneGL_succ, Matrix.mul_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [blockOneGL_mul_succ, Matrix.mul_apply]
    let eMin : Fin (min (m + 1) (k + 1)) ≃ Fin (min m k + 1) := finCongr (by omega)
    let d : Fin (min (m + 1) (k + 1)) → R := fun t ↦ Fin.cases d₀ (fun s ↦ d₀ * d' s) (eMin t)
    refine ⟨P, Q, d, ?_, ?_⟩
    · intro i j hij
      rcases Fin.eq_zero_or_eq_succ (eMin i) with hi0 | ⟨i', hi'⟩ <;>
        rcases Fin.eq_zero_or_eq_succ (eMin j) with hj0 | ⟨j', hj'⟩
      · simp [d, hi0, hj0]
      · simp [d, hi0, hj', dvd_mul_right]
      · exfalso
        have hi1 : (eMin i : ℕ) = (i' : ℕ) + 1 := congrArg Fin.val hi'
        have hj1 : (eMin j : ℕ) = 0 := congrArg Fin.val hj0
        have : (eMin i : ℕ) ≤ (eMin j : ℕ) := hij; omega
      · have hi1 : (eMin i : ℕ) = (i' : ℕ) + 1 := congrArg Fin.val hi'
        have hj1 : (eMin j : ℕ) = (j' : ℕ) + 1 := congrArg Fin.val hj'
        have : (eMin i : ℕ) ≤ (eMin j : ℕ) := hij
        simp only [d, hi', hj', Fin.cases_succ]
        exact mul_dvd_mul_left d₀ (hd' i' j' (Fin.le_def.mpr (by omega)))
    · intro i j
      rw [show P.val * A * Q.val = d₀ • ((blockOneGL P₂).val * M * (blockOneGL Q₂).val) by
        rw [hA_eq, Matrix.mul_smul, Matrix.smul_mul]
        congr 1; simp only [P, Q, M, Units.val_mul, Matrix.mul_assoc],
        Matrix.smul_apply, smul_eq_mul]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [hPMQ_00, mul_one]
        have h00 : eMin ⟨0, Nat.lt_min.mpr ⟨(0 : Fin (m + 1)).2, (0 : Fin (k + 1)).2⟩⟩ = 0 := by
          ext; rfl
        simp [d, h00]
      · rw [hPMQ_0s j', mul_zero]; simp
      · rw [hPMQ_s0 i', mul_zero]; simp
      · rw [hPMQ_ss i' j', hB' i' j']
        by_cases hij : (i'.succ : ℕ) = (j'.succ : ℕ)
        · have hij' : (i' : ℕ) = (j' : ℕ) := by simpa using hij
          simp only [hij, hij', ↓reduceDIte, d]; congr 1
        · simp [show (i' : ℕ) ≠ (j' : ℕ) by simpa using hij]

/-- **Kaplansky's $2 \times 2$ reduction theorem**: a commutative ring $R$ is an elementary-divisor
ring if and only if $R$ is a Kaplansky Hermite ring (`IsKaplanskyHermiteRing R`) satisfying
Kaplansky's $2 \times 2$ lower-triangular reduction property (`HasKaplanskyTriangular2x2 R`). -/
theorem isElementaryDivisorRing_kaplansky2x2_iff {R : Type u} [CommRing R] :
    IsElementaryDivisorRing R ↔ IsKaplanskyHermiteRing R ∧ HasKaplanskyTriangular2x2 R := by
  constructor
  · intro hEDR; refine ⟨?_, fun a b c _ ↦ hEDR 2 2 !![a, 0; b, c]⟩
    intro a b; let A : Matrix (Fin 1) (Fin 2) R := Matrix.of fun _ j ↦ ![a, b] j
    obtain ⟨P, Q, d, _, hPAQ⟩ := hEDR 1 2 A; let d0 : Fin (min 1 2) := ⟨0, by decide⟩
    refine ⟨P⁻¹.val 0 0 * d d0, Q, ?_⟩
    have hAQ : A * Q.val = P⁻¹.val * (P.val * A * Q.val) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc P⁻¹.val P.val A, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.one_mul]
    ext j; rw [show Matrix.vecMul ![a, b] Q.val j = (A * Q.val) 0 j by
      simp [A, Matrix.mul_apply, Matrix.vecMul, dotProduct], hAQ, Matrix.mul_apply,
        Fin.sum_univ_one]
    fin_cases j
    · have h00 := hPAQ 0 0; simp only [Fin.isValue, Fin.val_zero, ↓reduceDIte] at h00
      simpa [d0] using congrArg (P⁻¹.val 0 0 * ·) h00
    · simpa using congrArg (P⁻¹.val 0 0 * ·) (hPAQ 0 1)
  · rintro ⟨hHerm, hTri⟩ m n A; exact isDiagonalReducible_of_kaplansky hHerm hTri A

end ElementaryDivisor

/-! ### Principal ideal domains, fields, and positive/negative witnesses -/

section PIDAndWitnesses

private lemma isDiagonalReducible_two_of_wfDvdMonoid_aux {R : Type u}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    ∀ x : R, ∀ A : Matrix (Fin 2) (Fin 2) R, A 0 0 = x → IsDiagonalReducible A := by
  intro x
  refine (wellFounded_dvdNotUnit (α := R)).induction
    (C := fun x ↦ ∀ A : Matrix (Fin 2) (Fin 2) R, A 0 0 = x → IsDiagonalReducible A)
    x fun x ih A hx ↦ ?_
  have hHerm : IsKaplanskyHermiteRing R := IsKaplanskyHermiteRing.of_isBezout_isDomain
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hA0 : A = 0
    · subst hA0; exact IsDiagonalReducible.of_zero 2 2
    · obtain ⟨i, j, hij⟩ : ∃ i j : Fin 2, A i j ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hA0 (by ext i j; exact hnone i j)
      let P : GL (Fin 2) R := Matrix.GeneralLinearGroup.swap R 0 i
      let Q : GL (Fin 2) R := Matrix.GeneralLinearGroup.swap R 0 j
      let A' : Matrix (Fin 2) (Fin 2) R := P.val * A * Q.val
      have hdvd : DvdNotUnit (A' 0 0) 0 := ⟨by
        change (Matrix.swap R 0 i * A * Matrix.swap R 0 j) 0 0 ≠ 0
        rw [Matrix.mul_swap_apply_left, Matrix.swap_mul_apply_left]; exact hij,
        0, not_isUnit_zero, (mul_zero _).symm⟩
      simpa [A', isDiagonalReducible_mul_gl_iff, isDiagonalReducible_gl_mul_iff] using
        ih (A' 0 0) hdvd A' rfl
  · by_cases hd01 : x ∣ A 0 1
    · obtain ⟨q₁, hq₁⟩ := hd01
      let U₁ : GL (Fin 2) R :=
        Matrix.GeneralLinearGroup.transvection (0 : Fin 2) 1 (by decide) (-q₁)
      let A₁ : Matrix (Fin 2) (Fin 2) R := A * U₁.val
      have hA₁00 : A₁ 0 0 = x := by simp [A₁, U₁, Matrix.mul_transvection_apply_of_ne, hx]
      have hA₁01 : A₁ 0 1 = 0 := by
        simp only [A₁, U₁, Matrix.GeneralLinearGroup.transvection, Units.val_mk,
          Matrix.mul_transvection_apply_same, hx, hq₁]; ring
      by_cases hd10 : x ∣ A₁ 1 0
      · obtain ⟨q₂, hq₂⟩ := hd10
        let P₁ : GL (Fin 2) R :=
          Matrix.GeneralLinearGroup.transvection (1 : Fin 2) 0 (by decide) (-q₂)
        let A₂ : Matrix (Fin 2) (Fin 2) R := P₁.val * A₁
        have hA₂00 : A₂ 0 0 = x := by simp [A₂, P₁, Matrix.transvection_mul_apply_of_ne, hA₁00]
        have hA₂01 : A₂ 0 1 = 0 := by simp [A₂, P₁, Matrix.transvection_mul_apply_of_ne, hA₁01]
        have hA₂10 : A₂ 1 0 = 0 := by
          simp only [A₂, P₁, Matrix.GeneralLinearGroup.transvection, Units.val_mk,
            Matrix.transvection_mul_apply_same, hA₁00, hq₂]; ring
        by_cases hdiv : x ∣ A₂ 1 1
        · refine (isDiagonalReducible_mul_gl_iff A U₁).mp
            ((isDiagonalReducible_gl_mul_iff P₁ A₁).mp ⟨1, 1, ![A₂ 0 0, A₂ 1 1], ?_, ?_⟩)
          · intro i j hij; fin_cases i <;> fin_cases j
            · exact dvd_refl _
            · change A₂ 0 0 ∣ A₂ 1 1; rw [hA₂00]; exact hdiv
            · exact absurd hij (by decide)
            · exact dvd_refl _
          · intro i j; fin_cases i <;> fin_cases j <;> dsimp <;> simp [hA₂01, hA₂10, A₂]
        · let T : GL (Fin 2) R := Matrix.GeneralLinearGroup.transvection 0 1 (by decide) 1
          let A₃ : Matrix (Fin 2) (Fin 2) R := T.val * A₂
          have hA₃00 : A₃ 0 0 = x := by
            simp only [A₃, T, Matrix.GeneralLinearGroup.transvection, Units.val_mk,
              Matrix.transvection_mul_apply_same]; rw [hA₂00, hA₂10]; ring
          have hA₃01 : A₃ 0 1 = A₂ 1 1 := by
            simp only [A₃, T, Matrix.GeneralLinearGroup.transvection, Units.val_mk,
              Matrix.transvection_mul_apply_same]; rw [hA₂01]; ring
          obtain ⟨d, U₂, hU₂⟩ := hHerm (A₃ 0 0) (A₃ 0 1)
          obtain ⟨hd_x, hd_01⟩ := dvd_of_vecMul_gl2 hU₂
          have hdvd := dvdNotUnit_of_dvd_of_not_dvd (hA₃00 ▸ hd_x)
            fun hxd ↦ hdiv (hA₃01 ▸ hxd.trans hd_01)
          exact (isDiagonalReducible_mul_gl_iff A U₁).mp
            ((isDiagonalReducible_gl_mul_iff P₁ A₁).mp ((isDiagonalReducible_gl_mul_iff T A₂).mp
              ((isDiagonalReducible_mul_gl_iff A₃ U₂).mp (ih d hdvd (A₃ * U₂.val) (by
                simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
                  using congrFun hU₂ 0)))))
      · obtain ⟨d, P, hP⟩ := isKaplanskyHermiteRing_iff_col2_gl2.mp hHerm (A₁ 0 0) (A₁ 1 0)
        obtain ⟨hd_x, hd_10⟩ := dvd_of_gl2_mulVec hP
        have hdvd := dvdNotUnit_of_dvd_of_not_dvd (hA₁00 ▸ hd_x) fun hxd ↦ hd10 (hxd.trans hd_10)
        exact (isDiagonalReducible_mul_gl_iff A U₁).mp ((isDiagonalReducible_gl_mul_iff P A₁).mp
          (ih d hdvd (P.val * A₁) (by
            simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
              using congrFun hP 0)))
    · obtain ⟨d, U, hU⟩ := hHerm (A 0 0) (A 0 1)
      obtain ⟨hd_x, hd_01⟩ := dvd_of_vecMul_gl2 hU
      have hdvd := dvdNotUnit_of_dvd_of_not_dvd (hx ▸ hd_x) fun hxd ↦ hd01 (hxd.trans hd_01)
      exact (isDiagonalReducible_mul_gl_iff A U).mp (ih d hdvd (A * U.val) (by
        simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hU 0))

/-- Over any principal ideal domain, every $2 \times 2$ matrix is diagonal-reducible. -/
theorem isDiagonalReducible_two_of_isPrincipalIdealRing {R : Type u}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    IsDiagonalReducible A :=
  isDiagonalReducible_two_of_wfDvdMonoid_aux (A 0 0) A rfl

/-- Every principal ideal domain is an elementary-divisor ring. -/
theorem isElementaryDivisorRing_of_isPrincipalIdealRing {R : Type u}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] : IsElementaryDivisorRing R := by
  rw [isElementaryDivisorRing_kaplansky2x2_iff]
  exact ⟨IsKaplanskyHermiteRing.of_isBezout_isDomain, fun a b c _ ↦
    isDiagonalReducible_two_of_isPrincipalIdealRing !![a, 0; b, c]⟩

/-- Every field $K$ is an elementary-divisor ring. -/
theorem isElementaryDivisorRing_of_field {K : Type u} [Field K] : IsElementaryDivisorRing K :=
  isElementaryDivisorRing_of_isPrincipalIdealRing

/-- Positive non-field witness: the ring of integers $\mathbb{Z}$ is an elementary-divisor
ring. -/
theorem isElementaryDivisorRing_int : IsElementaryDivisorRing ℤ :=
  isElementaryDivisorRing_of_isPrincipalIdealRing

/-- Concrete $2 \times 2$ Smith diagonalization witness over $\mathbb{Z}$:
`!![1, 0; 3, -1] * !![2, 4; 6, 8] * !![1, -2; 0, 1] = !![2, 0; 0, 4]`. -/
theorem isDiagonalReducible_int_two_four_six_eight :
    IsDiagonalReducible !![(2 : ℤ), 4; 6, 8] := by
  let Pmat : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 3, -1]
  let Qmat : Matrix (Fin 2) (Fin 2) ℤ := !![1, -2; 0, 1]
  have hPdet : IsUnit Pmat.det := by rw [Matrix.det_fin_two_of]; norm_num
  have hQdet : IsUnit Qmat.det := by rw [Matrix.det_fin_two_of]; norm_num
  refine ⟨Matrix.GeneralLinearGroup.mk'' Pmat hPdet, Matrix.GeneralLinearGroup.mk'' Qmat hQdet,
    ![2, 4], fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [Fin.le_def] at hij ⊢
  · fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.mk'',
        Matrix.nonsingInvUnit, Pmat, Qmat]

private lemma not_isBezout_polynomial_int : ¬ IsBezout (Polynomial ℤ) := by
  intro hBez
  obtain ⟨g, hg⟩ := (IsBezout.iff_span_pair_isPrincipal.mp hBez) (2 : Polynomial ℤ) Polynomial.X
  have hgg : Ideal.span {(2 : Polynomial ℤ), Polynomial.X} = Ideal.span {g} := hg
  have hg2 : g ∣ (2 : Polynomial ℤ) :=
    Ideal.mem_span_singleton.mp (hgg ▸ Ideal.subset_span (Set.mem_insert (2 : Polynomial ℤ) _))
  have hgX : g ∣ (Polynomial.X : Polynomial ℤ) := Ideal.mem_span_singleton.mp
    (hgg ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hdeg : g.natDegree = 0 := by
    have hle := Polynomial.natDegree_le_of_dvd hg2 two_ne_zero
    have hdeg2 : (2 : Polynomial ℤ).natDegree = 0 := by simp
    omega
  have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  obtain ⟨q, hXq⟩ := hgX
  have hXq' : (Polynomial.X : Polynomial ℤ) = Polynomial.C (g.coeff 0) * q := hgC ▸ hXq
  have hcoeff1 : g.coeff 0 * q.coeff 1 = 1 := by
    simpa [Polynomial.coeff_C_mul] using (congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) hXq').symm
  have hug : IsUnit g := hgC ▸ (IsUnit.of_mul_eq_one (q.coeff 1) hcoeff1).map Polynomial.C
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp
    (show (1 : Polynomial ℤ) ∈ Ideal.span {(2 : Polynomial ℤ), Polynomial.X} by
      rw [hgg, Ideal.span_singleton_eq_top.mpr hug]; exact Submodule.mem_top)
  have heval := congrArg (Polynomial.eval 0) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    mul_zero, add_zero, Polynomial.eval_one] at heval
  omega

/-- Negative witness: the polynomial ring $\mathbb{Z}[X]$ is not a Kaplansky Hermite ring. -/
theorem not_isKaplanskyHermiteRing_polynomial_int :
    ¬ IsKaplanskyHermiteRing (Polynomial ℤ) := fun h ↦
  not_isBezout_polynomial_int h.isBezout

/-- Negative witness: the polynomial ring $\mathbb{Z}[X]$ is not an elementary-divisor ring. -/
theorem not_isElementaryDivisorRing_polynomial_int :
    ¬ IsElementaryDivisorRing (Polynomial ℤ) := fun h ↦
  not_isKaplanskyHermiteRing_polynomial_int
    (isElementaryDivisorRing_kaplansky2x2_iff.mp h).1

/-- Combined negative witness: $\mathbb{Z}[X]$ is neither a Kaplansky Hermite ring nor an
elementary-divisor ring. -/
theorem not_kaplanskyHermite_elementaryDivisor_polynomial_int :
    ¬ IsKaplanskyHermiteRing (Polynomial ℤ) ∧ ¬ IsElementaryDivisorRing (Polynomial ℤ) :=
  ⟨not_isKaplanskyHermiteRing_polynomial_int, not_isElementaryDivisorRing_polynomial_int⟩

end PIDAndWitnesses

end PaperLib.Bezout
