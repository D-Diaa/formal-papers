module

public import PaperLib.KnotTheory.Genus.BennequinStallingsSeifert.BraidSeifertMatrix
public import PaperLib.KnotTheory.Slice.Metabolic
public import TauCeti.KnotTheory.Markov.Conway
public import TauCeti.KnotTheory.Markov.TristramLevine

import all TauCeti.KnotTheory.Markov.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.KnotTheory.BraidWord.SeifertMatrix.ConnectedSum
import TauCeti.KnotTheory.Markov.Skein
import TauCeti.KnotTheory.SeifertMatrix.Alexander
import TauCeti.KnotTheory.SeifertMatrix.Conway
import TauCeti.KnotTheory.SeifertMatrix.Enlargement

/-!
# Algebraic Seifert Genus, Conway Polynomial Degree, and Connected-Sum Additivity

This module develops the connected-sum Seifert-matrix bridge, Conway polynomial degree and constant
coefficient bounds, primitive isotropic compression for S-equivalence, minimal-size algebraic
genus on `IntegralSquareMatrix`, closed-braid `algebraicGenus`, `braidSeifertGenus`, and
`cassonInvariant`, and exact connected-sum additivity of `algebraicGenus` and `cassonInvariant`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Connected-sum Seifert matrix & Conway degree**:
  `KnotTheory.KrammerGenusThurston.card_seifertLoops_connectedSum`,
  `KnotTheory.KrammerGenusThurston.usedLevels_connectedSum_eq`,
  `KnotTheory.KrammerGenusThurston.usesAllLevels_connectedSum_iff`,
  `KnotTheory.KrammerGenusThurston.sEquivalent_integralSeifertMatrix_connectedSum`,
  `KnotTheory.KrammerGenusThurston.natDegree_conwayPolynomial_le`,
  `KnotTheory.KrammerGenusThurston.natDegree_conwayPolynomial_of_det_ne_zero`,
  `KnotTheory.KrammerGenusThurston.coeff_zero_conwayPolynomial`,
  `KnotTheory.KrammerGenusThurston.conwayPolynomial_fromBlocks_zero`.
- **Algebraic Seifert genus & S-equivalence compression**:
  `KnotTheory.KrammerGenusThurston.matrixMinSEquivSize`,
  `KnotTheory.KrammerGenusThurston.matrixAlgebraicGenus`,
  `KnotTheory.KrammerGenusThurston.two_mul_matrixAlgebraicGenus_eq_natDegree_conwayPolynomial`,
  `KnotTheory.KrammerGenusThurston.algebraicGenus_orthogonalSum`.
- **Closed-braid genera, Casson invariant & connected sums**:
  `KnotTheory.KrammerGenusThurston.algebraicGenus`,
  `KnotTheory.KrammerGenusThurston.braidSeifertGenus`,
  `KnotTheory.KrammerGenusThurston.cassonInvariant`,
  `KnotTheory.KrammerGenusThurston.conwayPolynomial_connectedSum`,
  `KnotTheory.KrammerGenusThurston.cassonInvariant_connectedSum`,
  `KnotTheory.KrammerGenusThurston.tristramLevineSignature_connectedSum`,
  `KnotTheory.KrammerGenusThurston.algebraicGenus_connectedSum`.
-/

public section

namespace KnotTheory.KrammerGenusThurston

open Matrix Polynomial
open TauCeti TauCeti.BraidGroup TauCeti.BraidWord TauCeti.KnotTheory TauCeti.MarkovBraid

/-! ## Section 3: Connected-Sum Bridge, Conway Polynomial Degree, and Algebraic Genus -/

section MatrixConwayAndAlgebraicGenus

theorem card_seifertLoops_connectedSum {n m : ℕ}
    (w₁ : BraidWord (n + 1)) (w₂ : BraidWord (m + 1)) :
    (w₁.connectedSum w₂).seifertLoops.card = w₁.seifertLoops.card + w₂.seifertLoops.card := by
  classical
  rw [← Fintype.card_coe (w₁.connectedSum w₂).seifertLoops,
    ← Fintype.card_congr (TauCeti.BraidWord.seifertLoopsConnectedSumEquiv w₁ w₂), Fintype.card_sum,
    Fintype.card_coe, Fintype.card_coe]

theorem usedLevels_connectedSum_eq {n m : ℕ}
    (w₁ : BraidWord (n + 1)) (w₂ : BraidWord (m + 1)) :
    usedLevels (w₁.connectedSum w₂) =
      (usedLevels w₁).image (Fin.castAdd m) ∪ (usedLevels w₂).image (Fin.natAdd n) := by
  ext i
  rw [mem_usedLevels, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [BraidWord.connectedSum_def, List.mem_append, List.mem_map, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨y.1, mem_usedLevels.mpr ⟨y, hy, rfl⟩, rfl⟩
    · exact Or.inr ⟨y.1, mem_usedLevels.mpr ⟨y, hy, rfl⟩, rfl⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · obtain ⟨y, hy, rfl⟩ := mem_usedLevels.mp hk
      refine ⟨(Fin.castAdd m y.1, y.2), ?_, rfl⟩
      rw [BraidWord.connectedSum_def, List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨y, hy, rfl⟩)
    · obtain ⟨y, hy, rfl⟩ := mem_usedLevels.mp hk
      refine ⟨(Fin.natAdd n y.1, y.2), ?_, rfl⟩
      rw [BraidWord.connectedSum_def, List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨y, hy, rfl⟩)

private theorem castAdd_ne_natAdd {n m : ℕ} (i : Fin n) (j : Fin m) :
    Fin.castAdd m i ≠ Fin.natAdd n j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

@[simp]
theorem usesAllLevels_connectedSum_iff {n m : ℕ}
    (w₁ : BraidWord (n + 1)) (w₂ : BraidWord (m + 1)) :
    UsesAllLevels (w₁.connectedSum w₂) ↔ UsesAllLevels w₁ ∧ UsesAllLevels w₂ := by
  constructor
  · intro hall
    rw [usesAllLevels_def, Finset.eq_univ_iff_forall] at hall
    constructor
    · rw [usesAllLevels_def, Finset.eq_univ_iff_forall]
      intro i
      have hi := hall (Fin.castAdd m i)
      rw [usedLevels_connectedSum_eq, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hi
      rcases hi with ⟨i', hi', hEq⟩ | ⟨j', _, hEq⟩
      · exact (Fin.castAdd_injective n m hEq) ▸ hi'
      · exact False.elim ((castAdd_ne_natAdd i j').symm hEq)
    · rw [usesAllLevels_def, Finset.eq_univ_iff_forall]
      intro j
      have hj := hall (Fin.natAdd n j)
      rw [usedLevels_connectedSum_eq, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hj
      rcases hj with ⟨i', _, hEq⟩ | ⟨j', hj', hEq⟩
      · exact False.elim (castAdd_ne_natAdd i' j hEq)
      · exact (Fin.natAdd_injective m n hEq) ▸ hj'
  · rintro ⟨h₁, h₂⟩
    rw [usesAllLevels_def, usedLevels_connectedSum_eq, (usesAllLevels_def _).mp h₁,
      (usesAllLevels_def _).mp h₂, Finset.eq_univ_iff_forall]
    intro i
    by_cases hi : (i : ℕ) < n
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨i.1 - n, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)

private theorem fromBlocks_zero_submatrix_sumCongr {α β α' β' R : Type*} [Zero R]
    (A : Matrix α α R) (B : Matrix β β R) (e₁ : α' ≃ α) (e₂ : β' ≃ β) :
    (Matrix.fromBlocks A 0 0 B).submatrix (Equiv.sumCongr e₁ e₂) (Equiv.sumCongr e₁ e₂) =
      Matrix.fromBlocks (A.submatrix e₁ e₁) 0 0 (B.submatrix e₂ e₂) := by
  ext i j
  cases i <;> cases j <;> rfl

/-- Canonical integral Seifert matrix of `w₁.connectedSum w₂` is `S`-equivalent to the
orthogonal sum of the summands' canonical integral Seifert matrices. -/
theorem sEquivalent_integralSeifertMatrix_connectedSum {n m : ℕ}
    (w₁ : BraidWord (n + 1)) (w₂ : BraidWord (m + 1)) :
    IntegralSquareMatrix.SEquivalent
      (integralSeifertMatrix (w₁.connectedSum w₂))
      ((integralSeifertMatrix w₁).orthogonalSum (integralSeifertMatrix w₂)) := by
  let eSum : Fin (w₁.seifertLoops.card + w₂.seifertLoops.card) ≃
      (w₁.connectedSum w₂).seifertLoops :=
    finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (seifertLoopsFinEquiv w₁) (seifertLoopsFinEquiv w₂)).trans
        (TauCeti.BraidWord.seifertLoopsConnectedSumEquiv w₁ w₂))
  have hsub : (w₁.connectedSum w₂).seifertMatrix.submatrix eSum eSum =
      (Matrix.fromBlocks
        (w₁.seifertMatrix.submatrix (seifertLoopsFinEquiv w₁) (seifertLoopsFinEquiv w₁)) 0 0
        (w₂.seifertMatrix.submatrix (seifertLoopsFinEquiv w₂) (seifertLoopsFinEquiv w₂))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    dsimp [eSum]
    rw [← Matrix.submatrix_submatrix, ← Matrix.submatrix_submatrix,
      TauCeti.BraidWord.submatrix_seifertMatrix_connectedSum, fromBlocks_zero_submatrix_sumCongr]
  have heqv := sEquivalent_submatrix_integralSeifertMatrix (w₁.connectedSum w₂) eSum
  rw [hsub] at heqv
  rw [integralSeifertMatrix_def w₁, integralSeifertMatrix_def w₂,
    IntegralSquareMatrix.orthogonalSum_mk]
  exact heqv.symm

section ConwayDegreeHelpers

open LaurentPolynomial

variable {R : Type*} [CommRing R]

private theorem neg_one_pow_mul_self (m : ℕ) : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

private theorem coeff_T_neg_sub_T_pow_of_le :
    ∀ (k : ℕ) {d : ℤ}, (k : ℤ) ≤ d →
      ((T (-1) - T 1 : R[T;T⁻¹]) ^ k).coeff d = if d = k then (-1 : R) ^ k else 0
  | 0, d, _ => by
      simp only [pow_zero, LaurentPolynomial.coeff_one]
      split_ifs <;> simp_all
  | k + 1, d, hd => by
      have h1 : (k : ℤ) ≤ d + 1 := by omega
      have h2 : (k : ℤ) ≤ d - 1 := by omega
      have hne : d + 1 ≠ (k : ℤ) := by omega
      have hsub1 : d - (-1 : ℤ) = d + 1 := by omega
      rw [pow_succ', sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        coeff_T_mul, coeff_T_mul, hsub1, coeff_T_neg_sub_T_pow_of_le k h1,
        coeff_T_neg_sub_T_pow_of_le k h2, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_sub]
      by_cases hdk : d = (k : ℤ) + 1
      · simp [hdk, pow_succ']
      · have hne2 : d - 1 ≠ (k : ℤ) := by omega
        simp [hdk, hne2]

private theorem coeff_T_neg_sub_T_pow_of_lt {k m : ℕ} (hm : k < m) :
    ((T (-1) - T 1 : R[T;T⁻¹]) ^ k).coeff (m : ℤ) = 0 := by
  rw [coeff_T_neg_sub_T_pow_of_le (R := R) k (by exact_mod_cast hm.le)]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (Int.ofNat.inj h) hm.ne'

private theorem coeff_T_neg_sub_T_pow_self (m : ℕ) :
    ((T (-1) - T 1 : R[T;T⁻¹]) ^ m).coeff (m : ℤ) = (-1 : R) ^ m := by
  rw [coeff_T_neg_sub_T_pow_of_le (R := R) m le_rfl, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private theorem coeff_prod_T_sub_T_of_gt {α : Type*} (s : Finset α) (a b : α → R) :
    ∀ {d : ℤ}, (s.card : ℤ) < d →
      (∏ i ∈ s, (T 1 * LaurentPolynomial.C (a i) -
        T (-1) * LaurentPolynomial.C (b i) : R[T;T⁻¹])).coeff d = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro d hd
      rw [Finset.prod_empty, LaurentPolynomial.coeff_one]
      exact ite_eq_right_iff.mpr (by simp at hd; omega)
  | insert x s hx ih =>
      intro d hd
      rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one] at hd
      rw [Finset.prod_insert hx, sub_mul, mul_comm (T 1) (LaurentPolynomial.C (a x)), mul_assoc,
        mul_comm (T (-1)) (LaurentPolynomial.C (b x)), mul_assoc, AddMonoidAlgebra.coeff_sub,
        Finsupp.sub_apply, LaurentPolynomial.coeff_C_mul, coeff_T_mul,
        LaurentPolynomial.coeff_C_mul, coeff_T_mul, ih (by omega), ih (by omega),
        mul_zero, mul_zero, sub_zero]

private theorem coeff_prod_T_sub_T_card {α : Type*} (s : Finset α) (a b : α → R) :
    (∏ i ∈ s, (T 1 * LaurentPolynomial.C (a i) -
        T (-1) * LaurentPolynomial.C (b i) : R[T;T⁻¹])).coeff (s.card : ℤ) =
      ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, Finset.prod_insert hx,
        Finset.prod_insert hx, sub_mul, mul_comm (T 1) (LaurentPolynomial.C (a x)), mul_assoc,
        mul_comm (T (-1)) (LaurentPolynomial.C (b x)), mul_assoc, AddMonoidAlgebra.coeff_sub,
        Finsupp.sub_apply, LaurentPolynomial.coeff_C_mul, coeff_T_mul,
        LaurentPolynomial.coeff_C_mul, coeff_T_mul, add_sub_cancel_right, ih,
        coeff_prod_T_sub_T_of_gt s a b (by omega), mul_zero, sub_zero]

private theorem coeff_units_zsmul (u : ℤˣ) (f : R[T;T⁻¹]) (d : ℤ) :
    (u • f).coeff d = u • f.coeff d := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem coeff_seifertConwayDeterminant_of_gt (V : Matrix ι ι R) {m : ℤ}
    (hm : (Fintype.card ι : ℤ) < m) : V.seifertConwayDeterminant.coeff m = 0 := by
  rw [Matrix.seifertConwayDeterminant_def, Matrix.det_apply, AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply']
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [coeff_units_zsmul]
  simp only [Matrix.seifertConwayMatrix_apply]
  rw [coeff_prod_T_sub_T_of_gt Finset.univ (fun i ↦ V (σ i) i) (fun i ↦ V i (σ i))
    (by simpa only [Finset.card_univ] using hm), smul_zero]

private theorem coeff_seifertConwayDeterminant_card (V : Matrix ι ι R) :
    V.seifertConwayDeterminant.coeff (Fintype.card ι : ℤ) = V.det := by
  rw [Matrix.seifertConwayDeterminant_def, Matrix.det_apply, Matrix.det_apply,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [coeff_units_zsmul]
  simp only [Matrix.seifertConwayMatrix_apply]
  rw [← Finset.card_univ,
    coeff_prod_T_sub_T_card Finset.univ (fun i ↦ V (σ i) i) (fun i ↦ V i (σ i))]

private theorem coeff_conwayPolynomial_of_gt_aux (V : Matrix ι ι R) :
    ∀ (d m : ℕ), V.conwayPolynomial.natDegree < m + d → Fintype.card ι < m →
      V.conwayPolynomial.coeff m = 0
  | 0, m, hdeg, _ =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa only [add_zero] using hdeg)
  | d + 1, m, hdeg, hm => by
      by_cases hlt : V.conwayPolynomial.natDegree < m
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      · have hle : m ≤ V.conwayPolynomial.natDegree := not_lt.mp hlt
        have heval := congrArg (fun f : R[T;T⁻¹] ↦ f.coeff (m : ℤ))
          V.eval₂_C_conwayPolynomial
        rw [coeff_seifertConwayDeterminant_of_gt V (Nat.cast_lt.mpr hm),
          Polynomial.eval₂_eq_sum_range, AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at heval
        rw [Finset.sum_eq_single m] at heval
        · rw [LaurentPolynomial.coeff_C_mul, coeff_T_neg_sub_T_pow_self] at heval
          calc V.conwayPolynomial.coeff m
              = V.conwayPolynomial.coeff m * ((-1 : R) ^ m * (-1 : R) ^ m) := by
                  rw [neg_one_pow_mul_self, mul_one]
            _ = 0 := by rw [← mul_assoc, heval, zero_mul]
        · intro k _ hkm
          rcases lt_or_gt_of_ne hkm with hlt_k | hgt_k
          · rw [LaurentPolynomial.coeff_C_mul, coeff_T_neg_sub_T_pow_of_lt hlt_k, mul_zero]
          · have hk0 := coeff_conwayPolynomial_of_gt_aux V d k (by omega) (hm.trans hgt_k)
            rw [hk0, map_zero, zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hmem

theorem natDegree_conwayPolynomial_le (V : Matrix ι ι R) :
    V.conwayPolynomial.natDegree ≤ Fintype.card ι :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦
    coeff_conwayPolynomial_of_gt_aux V (V.conwayPolynomial.natDegree + 1) m (by omega) hm

theorem coeff_conwayPolynomial_card (V : Matrix ι ι R) :
    V.conwayPolynomial.coeff (Fintype.card ι) = (-1 : R) ^ Fintype.card ι * V.det := by
  set N := Fintype.card ι
  have heval := congrArg (fun f : R[T;T⁻¹] ↦ f.coeff (N : ℤ)) V.eval₂_C_conwayPolynomial
  rw [coeff_seifertConwayDeterminant_card V,
    Polynomial.eval₂_eq_sum_range' LaurentPolynomial.C
      (Nat.lt_succ_of_le (natDegree_conwayPolynomial_le V)),
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at heval
  rw [Finset.sum_eq_single N] at heval
  · rw [LaurentPolynomial.coeff_C_mul, coeff_T_neg_sub_T_pow_self] at heval
    calc V.conwayPolynomial.coeff N
        = (-1 : R) ^ N * (-1 : R) ^ N * V.conwayPolynomial.coeff N := by
            rw [neg_one_pow_mul_self, one_mul]
      _ = (-1 : R) ^ N * (V.conwayPolynomial.coeff N * (-1 : R) ^ N) := by ring
      _ = (-1 : R) ^ N * V.det := by rw [heval]
  · intro k hk hkN
    have hlt : k < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkN
    rw [LaurentPolynomial.coeff_C_mul, coeff_T_neg_sub_T_pow_of_lt hlt, mul_zero]
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hmem

theorem natDegree_conwayPolynomial_of_det_ne_zero {V : Matrix ι ι R} (hV : V.det ≠ 0) :
    V.conwayPolynomial.natDegree = Fintype.card ι := by
  refine le_antisymm (natDegree_conwayPolynomial_le V) ?_
  refine Polynomial.le_natDegree_of_ne_zero fun hzero ↦ hV ?_
  rw [coeff_conwayPolynomial_card] at hzero
  calc V.det = (-1 : R) ^ Fintype.card ι * ((-1 : R) ^ Fintype.card ι * V.det) := by
          rw [← mul_assoc, neg_one_pow_mul_self, one_mul]
    _ = 0 := by rw [hzero, mul_zero]

theorem coeff_zero_conwayPolynomial (V : Matrix ι ι R) :
    V.conwayPolynomial.coeff 0 = (V - Vᵀ).det := by
  have heval := Matrix.eval₂_conwayPolynomial V (RingHom.id R) 1
  simp only [Units.val_one, inv_one, sub_self, one_smul, Polynomial.eval₂_at_zero] at heval
  simpa using heval

theorem conwayPolynomial_fromBlocks_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix ι ι R) (W : Matrix κ κ R) :
    (Matrix.fromBlocks V 0 0 W).conwayPolynomial = V.conwayPolynomial * W.conwayPolynomial := by
  symm
  rw [Matrix.conwayPolynomial_eq_iff, Polynomial.eval₂_mul, Matrix.eval₂_C_conwayPolynomial,
    Matrix.eval₂_C_conwayPolynomial, Matrix.seifertConwayDeterminant_def,
    Matrix.seifertConwayDeterminant_def, Matrix.seifertConwayDeterminant_def]
  have hblk : (Matrix.fromBlocks V 0 0 W).seifertConwayMatrix =
      Matrix.fromBlocks V.seifertConwayMatrix 0 0 W.seifertConwayMatrix := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.seifertConwayMatrix_apply]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁]

end ConwayDegreeHelpers

section PrimitiveIsotropicCompression

private lemma exists_primitive_ker_and_dual {n : ℕ} {V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ}
    (hI : IsUnit (V - Vᵀ).det) (hdet : V.det = 0) :
    ∃ (e₀ : Module.Basis (Fin (n + 2)) ℤ (Fin (n + 2) → ℤ)) (v₀ : Fin (n + 2) → ℤ),
      V *ᵥ e₀ (Fin.last (n + 1)) = 0 ∧ e₀ (Fin.last (n + 1)) ⬝ᵥ (V *ᵥ v₀) = 1 := by
  obtain ⟨u₀, hu₀_ne, hu₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let K : Submodule ℤ (Fin (n + 2) → ℤ) := LinearMap.ker V.mulVecLin
  let ⟨k, s⟩ := K.smithNormalForm (Pi.basisFun ℤ (Fin (n + 2)))
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hu₀_ne (by
    subst hk0
    exact congrArg Subtype.val (s.bN.ext_elem (x := ⟨u₀, hu₀_ker⟩) (y := 0) fun i ↦ i.elim0))
  let j₀ : Fin k := ⟨0, hk⟩
  let v₁ : Fin (n + 2) → ℤ := s.bM (s.f j₀)
  have hv₁_ker : V *ᵥ v₁ = 0 := by
    have hb0_ne : (s.bN j₀ : Fin (n + 2) → ℤ) ≠ 0 := Subtype.coe_ne_coe.mpr (s.bN.ne_zero j₀)
    have ha0_ne : s.a j₀ ≠ 0 := fun h0 ↦ hb0_ne (by rw [s.snf j₀, h0, zero_smul])
    have h1 : V *ᵥ (s.bN j₀ : Fin (n + 2) → ℤ) = 0 := (s.bN j₀).2
    rw [s.snf j₀, Matrix.mulVec_smul, smul_eq_zero] at h1
    exact h1.resolve_left ha0_ne
  let e₀ := s.bM.reindex (Equiv.swap (s.f j₀) (Fin.last (n + 1)))
  have he₀_last : e₀ (Fin.last (n + 1)) = v₁ := by simp [e₀, v₁]
  let w : Fin (n + 2) → ℤ := fun m ↦ e₀.coord (Fin.last (n + 1)) (Pi.single m 1)
  have hvw : v₁ ⬝ᵥ w = 1 := by
    have hcoord : ∀ x : Fin (n + 2) → ℤ, x ⬝ᵥ w = e₀.coord (Fin.last (n + 1)) x := fun x ↦ by
      conv_rhs => rw [← Finset.univ_sum_single x]
      rw [map_sum, dotProduct]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hsmul : Pi.single m (x m) = x m • (Pi.single m 1 : Fin (n + 2) → ℤ) := by
        ext r; simp [Pi.single_apply]
      rw [hsmul, map_smul, smul_eq_mul]
    rw [hcoord, ← he₀_last, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  let v₀ : Fin (n + 2) → ℤ := (V - Vᵀ)⁻¹ *ᵥ w
  have hVT : v₁ ⬝ᵥ (Vᵀ *ᵥ v₀) = 0 := by
    rw [dotProduct_mulVec, vecMul_transpose, hv₁_ker, zero_dotProduct]
  have hv₀ : v₁ ⬝ᵥ (V *ᵥ v₀) = 1 := by
    have hsub : v₁ ⬝ᵥ (V *ᵥ v₀) = v₁ ⬝ᵥ ((V - Vᵀ) *ᵥ v₀) := by
      simp [Matrix.sub_mulVec, dotProduct_sub, hVT]
    rw [hsub]
    dsimp only [v₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (V - Vᵀ) hI, Matrix.one_mulVec, hvw]
  exact ⟨e₀, v₀, by rw [he₀_last, hv₁_ker], by rw [he₀_last, hv₀]⟩

private theorem exists_congr_col_last_eq_zero_row_last_eq_single {n : ℕ}
    {V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ}
    (hI : IsUnit (V - Vᵀ).det) (hdet : V.det = 0) :
    ∃ Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ, IsUnit Q.det ∧
      (∀ i, (Q * V * Qᵀ) i (Fin.last (n + 1)) = 0) ∧
      (Q * V * Qᵀ) (Fin.last (n + 1)) = Pi.single (Fin.castSucc (Fin.last n)) 1 := by
  obtain ⟨e₀, v₀_raw, hv₁_ker, hφ_v₀_raw⟩ := exists_primitive_ker_and_dual hI hdet
  let v₁ : Fin (n + 2) → ℤ := e₀ (Fin.last (n + 1))
  let φ : (Fin (n + 2) → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun x ↦ v₁ ⬝ᵥ (V *ᵥ x)
      map_add' := fun x y ↦ by rw [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun r x ↦ by rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; rfl }
  have hφ_v₁ : φ v₁ = 0 := by simp [φ, v₁, hv₁_ker]
  let ιN : (Fin (n + 1) → ℤ) →ₗ[ℤ] (Fin (n + 2) → ℤ) :=
    { toFun := fun y ↦ ∑ j : Fin (n + 1), y j • e₀ j.castSucc
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by simp [Finset.smul_sum, mul_smul] }
  let ψ : (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ := φ.comp ιN
  let y₀ : Fin (n + 1) → ℤ := fun j ↦ e₀.repr v₀_raw j.castSucc
  have hψ_y₀ : ψ y₀ = 1 := by
    have hsum : ιN y₀ + (e₀.repr v₀_raw (Fin.last (n + 1))) • v₁ = v₀_raw := by
      have hrepr := e₀.sum_repr v₀_raw
      rw [Fin.sum_univ_castSucc] at hrepr
      exact hrepr
    have h1 := congrArg φ hsum
    rw [map_add, map_smul, hφ_v₁, smul_zero, add_zero] at h1
    exact h1.trans hφ_v₀_raw
  let splitN : (LinearMap.ker ψ × ℤ) ≃ₗ[ℤ] (Fin (n + 1) → ℤ) :=
    { toFun := fun p ↦ p.1.1 + p.2 • y₀
      map_add' := fun p q ↦ by
        change (p.1.1 + q.1.1) + (p.2 + q.2) • y₀ = (p.1.1 + p.2 • y₀) + (q.1.1 + q.2 • y₀)
        rw [add_smul]; abel
      map_smul' := fun r p ↦ by
        change r • p.1.1 + (r * p.2) • y₀ = r • (p.1.1 + p.2 • y₀)
        rw [smul_add, mul_smul]
      invFun := fun y ↦ (⟨y - ψ y • y₀, by
        rw [LinearMap.mem_ker, map_sub, map_smul, hψ_y₀, smul_eq_mul, mul_one, sub_self]⟩, ψ y)
      left_inv := fun ⟨⟨u, hu⟩, t⟩ ↦ by
        have hψt : ψ (u + t • y₀) = t := by
          rw [map_add, (show ψ u = 0 from hu), zero_add, map_smul, hψ_y₀, smul_eq_mul, mul_one]
        ext
        · change (u + t • y₀ - ψ (u + t • y₀) • y₀) _ = u _; rw [hψt, add_sub_cancel_right]
        · exact hψt
      right_inv := fun y ↦ sub_add_cancel y (ψ y • y₀) }
  have hrank : Module.finrank ℤ (LinearMap.ker ψ) = n := by
    have h1 := splitN.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at h1; omega
  let bU := (Module.finBasis ℤ (LinearMap.ker ψ)).reindex (finCongr hrank)
  let bN1 := (bU.prod (Module.Basis.singleton (Fin 1) ℤ)).map splitN
  let e_sum : ((Fin (n + 1) → ℤ) × (Fin 1 → ℤ)) ≃ₗ[ℤ] (Fin (n + 2) → ℤ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin (n + 1)) (Fin 1) ℤ ℤ).symm.trans
      ((e₀.reindex (finSumFinEquiv (m := n + 1) (n := 1)).symm).equivFun.symm)
  let σ_idx : (Fin n ⊕ Fin 1) ⊕ Fin 1 ≃ Fin n ⊕ Fin 2 :=
    (Equiv.sumAssoc (Fin n) (Fin 1) (Fin 1)).trans
      (Equiv.sumCongr (Equiv.refl (Fin n)) (finSumFinEquiv (m := 1) (n := 1)))
  let B := ((bN1.prod (Pi.basisFun ℤ (Fin 1))).map e_sum).reindex σ_idx
  have he_sum : ∀ (y : Fin (n + 1) → ℤ) (z : Fin 1 → ℤ), e_sum (y, z) = ιN y + z 0 • v₁ :=
    fun y z ↦ by
      change (e₀.reindex (finSumFinEquiv (m := n + 1) (n := 1)).symm).equivFun.symm
        (Sum.elim y z) = _
      rw [Module.Basis.equivFun_symm_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
      simp only [Sum.elim_inl, Sum.elim_inr, Module.Basis.reindex_apply, Equiv.symm_symm]
      have hc : ∀ j : Fin (n + 1), finSumFinEquiv (m := n + 1) (n := 1) (.inl j) = j.castSucc :=
        fun j ↦ by ext; simp
      have hl : finSumFinEquiv (m := n + 1) (n := 1) (.inr 0) = Fin.last (n + 1) := by ext; simp
      simp only [hc, hl, v₁, ιN, LinearMap.coe_mk, AddHom.coe_mk]
  have hB_inl : ∀ i : Fin n, B (.inl i) = ιN (bU i).1 := fun i ↦ by
    have hσ : σ_idx.symm (.inl i) = .inl (.inl i) := rfl
    rw [Module.Basis.reindex_apply, hσ, Module.Basis.map_apply, Module.Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, he_sum, Pi.zero_apply,
      zero_smul, add_zero]; simp [bN1, splitN, Module.Basis.prod_apply]
  have hB_inr0 : B (.inr 0) = ιN y₀ := by
    have hσ : σ_idx.symm (.inr 0) = .inl (.inr 0) := rfl
    rw [Module.Basis.reindex_apply, hσ, Module.Basis.map_apply, Module.Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, he_sum, Pi.zero_apply,
      zero_smul, add_zero]; simp [bN1, splitN, Module.Basis.prod_apply]
  have hB_inr1 : B (.inr 1) = v₁ := by
    have hσ : σ_idx.symm (.inr 1) = .inr 0 := rfl
    rw [Module.Basis.reindex_apply, hσ, Module.Basis.map_apply, Module.Basis.prod_apply]
    simp [he_sum]
  let P : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℤ := Matrix.of fun p q ↦ B p (finSumFinEquiv q)
  let P_inv : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℤ :=
    Matrix.of fun q p ↦ B.repr (Pi.basisFun ℤ (Fin (n + 2)) (finSumFinEquiv q)) p
  have hP_inv_P : P_inv * P = 1 := by
    ext q r
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum := congrFun (B.sum_repr (Pi.basisFun ℤ (Fin (n + 2)) (finSumFinEquiv q)))
      (finSumFinEquiv r)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply,
      Pi.single_apply, finSumFinEquiv.injective.eq_iff] at hsum
    simpa [P, P_inv, eq_comm] using hsum
  have hP_unit : IsUnit P.det :=
    IsUnit.of_mul_eq_one P_inv.det (by rw [mul_comm, ← det_mul, hP_inv_P, det_one])
  let W_sum := P * V.submatrix finSumFinEquiv finSumFinEquiv * Pᵀ
  have hW_entry : ∀ p q, W_sum p q = B p ⬝ᵥ (V *ᵥ B q) := fun p q ↦ by
    simp only [W_sum, P, Matrix.mul_apply, transpose_apply, submatrix_apply, of_apply, dotProduct,
      mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (finSumFinEquiv.sum_comp (fun a ↦ ∑ c, B p a * V a (finSumFinEquiv c) *
      B q (finSumFinEquiv c))).trans (Finset.sum_congr rfl fun a _ ↦ ?_)
    exact (finSumFinEquiv.sum_comp (fun c ↦ B p a * V a c * B q c)).trans
      (Finset.sum_congr rfl fun c _ ↦ mul_assoc _ _ _)
  let Q_fin := P.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have hQ_congr : Q_fin * V * Q_finᵀ = W_sum.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    have hV_sub : V = (V.submatrix finSumFinEquiv finSumFinEquiv).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by ext; simp
    have hQT : Q_finᵀ = Pᵀ.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl
    conv_lhs => rw [hV_sub, hQT]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have hinr1 : (finSumFinEquiv (m := n) (n := 2)).symm (Fin.last (n + 1)) = .inr 1 :=
    (finSumFinEquiv (m := n) (n := 2)).injective (by ext; simp)
  have hinr0 : (finSumFinEquiv (m := n) (n := 2)).symm (Fin.castSucc (Fin.last n)) = .inr 0 :=
    (finSumFinEquiv (m := n) (n := 2)).injective (by ext; simp)
  refine ⟨Q_fin, (Matrix.det_submatrix_equiv_self finSumFinEquiv.symm P).symm ▸ hP_unit,
    fun i ↦ ?_, ?_⟩
  · rw [hQ_congr, submatrix_apply, hinr1, hW_entry, hB_inr1, hv₁_ker, dotProduct_zero]
  · ext j
    rw [hQ_congr, submatrix_apply, hinr1, hW_entry, hB_inr1]
    rcases hjs : (finSumFinEquiv (m := n) (n := 2)).symm j with k | k
    · rw [hB_inl, Pi.single_eq_of_ne (fun h ↦ by simp [h, hinr0] at hjs)]
      exact (bU k).2
    · fin_cases k
      · have hj_eq : j = Fin.castSucc (Fin.last n) :=
          (finSumFinEquiv (m := n) (n := 2)).symm.injective (hjs.trans hinr0.symm)
        subst hj_eq
        rw [show B (Sum.inr ⟨0, _⟩) = B (.inr 0) from rfl, hB_inr0, Pi.single_eq_same]
        exact hψ_y₀
      · rw [show B (Sum.inr ⟨1, _⟩) = B (.inr 1) from rfl, hB_inr1,
          Pi.single_eq_of_ne (fun h ↦ by simp [h, hinr0] at hjs)]
        exact hφ_v₁

private theorem exists_sEquivalent_fin_of_det_eq_zero {n : ℕ}
    {V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ}
    (hI : IsUnit (V - Vᵀ).det) (hdet : V.det = 0) :
    ∃ W : Matrix (Fin n) (Fin n) ℤ, IntegralSquareMatrix.SEquivalent ⟨n + 2, V⟩ ⟨n, W⟩ := by
  obtain ⟨Q_fin, hQ_unit, hcol_fin, hrow_fin⟩ :=
    exists_congr_col_last_eq_zero_row_last_eq_single hI hdet
  let W_sum : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℤ :=
    (Q_fin * V * Q_finᵀ).submatrix finSumFinEquiv finSumFinEquiv
  have hinr1 : finSumFinEquiv (m := n) (n := 2) (.inr 1) = Fin.last (n + 1) := by ext; simp
  have hinr0 : finSumFinEquiv (m := n) (n := 2) (.inr 0) = Fin.castSucc (Fin.last n) := by ext; simp
  have hcol : ∀ p, W_sum p (.inr 1) = 0 := fun p ↦ by simp [W_sum, hinr1, hcol_fin]
  have hrow : W_sum (.inr 1) = Pi.single (.inr 0) ((1 : ℤˣ) : ℤ) := by
    ext q
    simp only [W_sum, submatrix_apply, hinr1, Units.val_one]
    rw [congrFun hrow_fin (finSumFinEquiv q), ← hinr0]
    by_cases hq : q = .inr 0
    · subst hq; simp
    · rw [Pi.single_eq_of_ne (finSumFinEquiv.injective.ne hq), Pi.single_eq_of_ne hq]
  obtain ⟨P, η, hP_unit, hPW⟩ := exists_mul_mul_transpose_eq_enlargeRow W_sum hrow hcol
  let P_fin := P.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let R_mat := P_fin * Q_fin
  have hR_unit : IsUnit R_mat.det := by
    rw [Matrix.det_mul, Matrix.det_submatrix_equiv_self]
    exact hP_unit.mul hQ_unit
  have hR_congr : R_mat * V * R_matᵀ = enlargeRowFin W_sum.toBlocks₁₁ η := by
    have hQV : Q_fin * V * Q_finᵀ =
        W_sum.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by ext; simp [W_sum]
    have hPT : P_finᵀ = Pᵀ.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl
    calc R_mat * V * R_matᵀ
        = P_fin * (Q_fin * V * Q_finᵀ) * P_finᵀ := by simp [R_mat, transpose_mul, Matrix.mul_assoc]
      _ = (P * W_sum * Pᵀ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
          rw [hQV, hPT, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      _ = enlargeRowFin W_sum.toBlocks₁₁ η := by rw [hPW, enlargeRowFin_def]
  exact ⟨W_sum.toBlocks₁₁, (IntegralSquareMatrix.sEquivalent_congr V R_mat hR_unit).trans
    (hR_congr ▸ (IntegralSquareMatrix.sEquivalent_enlargeRow W_sum.toBlocks₁₁ η).symm)⟩

private theorem even_of_isUnit_det_sub_transpose {m : ℕ} {V : Matrix (Fin m) (Fin m) ℤ}
    (hI : IsUnit (V - Vᵀ).det) : Even m := by
  by_contra hodd
  have ho : Odd m := Nat.not_even_iff_odd.mp hodd
  have hskew : (V - Vᵀ)ᵀ = -(V - Vᵀ) := by rw [transpose_sub, transpose_transpose, neg_sub]
  have hdet : (V - Vᵀ).det = -(V - Vᵀ).det := by
    calc (V - Vᵀ).det = ((V - Vᵀ)ᵀ).det := (Matrix.det_transpose _).symm
      _ = (-(V - Vᵀ)).det := by rw [hskew]
      _ = (-1 : ℤ) ^ m * (V - Vᵀ).det := by rw [Matrix.det_neg, Fintype.card_fin]
      _ = -(V - Vᵀ).det := by rw [ho.neg_one_pow, neg_one_mul]
  have h0 : (V - Vᵀ).det = 0 := by omega
  exact hI.ne_zero h0

private theorem det_sub_transpose_eq_of_sEquivalent {X Y : IntegralSquareMatrix}
    (h : X.SEquivalent Y) : (X.2 - X.2ᵀ).det = (Y.2 - Y.2ᵀ).det := by
  rw [← coeff_zero_conwayPolynomial, ← coeff_zero_conwayPolynomial, h.conwayPolynomial_eq]

/-- Minimal matrix size in the `S`-equivalence class of an integral square matrix `X`. -/
noncomputable def matrixMinSEquivSize (X : IntegralSquareMatrix) : ℕ :=
  sInf {m : ℕ | ∃ W : Matrix (Fin m) (Fin m) ℤ, X.SEquivalent ⟨m, W⟩}

theorem matrixMinSEquivSize_def (X : IntegralSquareMatrix) :
    matrixMinSEquivSize X =
      sInf {m : ℕ | ∃ W : Matrix (Fin m) (Fin m) ℤ, X.SEquivalent ⟨m, W⟩} :=
  (rfl)

/-- Algebraic Seifert genus `⌊minSEquivSize X / 2⌋` of an `S`-equivalence class on
`IntegralSquareMatrix`. -/
noncomputable def matrixAlgebraicGenus (X : IntegralSquareMatrix) : ℕ :=
  matrixMinSEquivSize X / 2

theorem matrixAlgebraicGenus_def (X : IntegralSquareMatrix) :
    matrixAlgebraicGenus X = matrixMinSEquivSize X / 2 := (rfl)

theorem matrixAlgebraicGenus_eq_of_sEquivalent {X Y : IntegralSquareMatrix}
    (h : X.SEquivalent Y) : matrixAlgebraicGenus X = matrixAlgebraicGenus Y := by
  have hset : {m : ℕ | ∃ W : Matrix (Fin m) (Fin m) ℤ, X.SEquivalent ⟨m, W⟩} =
      {m : ℕ | ∃ W : Matrix (Fin m) (Fin m) ℤ, Y.SEquivalent ⟨m, W⟩} := by
    ext m
    exact ⟨fun ⟨W, hXW⟩ ↦ ⟨W, h.symm.trans hXW⟩, fun ⟨W, hYW⟩ ↦ ⟨W, h.trans hYW⟩⟩
  rw [matrixAlgebraicGenus_def, matrixAlgebraicGenus_def, matrixMinSEquivSize_def,
    matrixMinSEquivSize_def, hset]

private theorem exists_sEquivalent_matrixMinSEquivSize (X : IntegralSquareMatrix) :
    ∃ W : Matrix (Fin (matrixMinSEquivSize X)) (Fin (matrixMinSEquivSize X)) ℤ,
      X.SEquivalent ⟨matrixMinSEquivSize X, W⟩ := by
  have hne : ({m : ℕ | ∃ W : Matrix (Fin m) (Fin m) ℤ, X.SEquivalent ⟨m, W⟩}).Nonempty :=
    ⟨X.1, X.2, by rcases X with ⟨n, V⟩; exact IntegralSquareMatrix.SEquivalent.refl _⟩
  exact Nat.sInf_mem hne

theorem matrixMinSEquivSize_le_fst (X : IntegralSquareMatrix) :
    matrixMinSEquivSize X ≤ X.1 := by
  refine Nat.sInf_le ?_
  rcases X with ⟨m, W⟩
  exact ⟨W, IntegralSquareMatrix.SEquivalent.refl _⟩

theorem two_mul_matrixAlgebraicGenus_eq_natDegree_conwayPolynomial
    {X : IntegralSquareMatrix} (hI : IsUnit (X.2 - X.2ᵀ).det) :
    2 * matrixAlgebraicGenus X = X.2.conwayPolynomial.natDegree := by
  obtain ⟨W, hXW⟩ := exists_sEquivalent_matrixMinSEquivSize X
  have hIW : IsUnit (W - Wᵀ).det := by
    rwa [← det_sub_transpose_eq_of_sEquivalent hXW]
  obtain ⟨k, hk⟩ := even_of_isUnit_det_sub_transpose hIW
  have hdet : W.det ≠ 0 := by
    intro h0
    rcases k with _ | k
    · have h0' : matrixMinSEquivSize X = 0 := by omega
      let e0 : Fin 0 ≃ Fin (matrixMinSEquivSize X) := finCongr h0'.symm
      have hdet0 : (W.submatrix e0 e0).det = 0 := by
        rw [Matrix.det_submatrix_equiv_self]
        exact h0
      rw [Matrix.det_isEmpty] at hdet0
      exact one_ne_zero hdet0
    · have hm : 2 * k + 2 = matrixMinSEquivSize X := by omega
      let e : Fin (2 * k + 2) ≃ Fin (matrixMinSEquivSize X) := finCongr hm
      have hIW' : IsUnit ((W.submatrix e e) - (W.submatrix e e)ᵀ).det := by
        rw [show (W.submatrix e e) - (W.submatrix e e)ᵀ = (W - Wᵀ).submatrix e e from by ext; rfl,
          Matrix.det_submatrix_equiv_self]
        exact hIW
      have hdet' : (W.submatrix e e).det = 0 := by
        simpa [Matrix.det_submatrix_equiv_self] using h0
      obtain ⟨W', hWW'⟩ := exists_sEquivalent_fin_of_det_eq_zero hIW' hdet'
      have heqv := hXW.trans ((IntegralSquareMatrix.sEquivalent_of_equiv e W).trans hWW')
      have hle : matrixMinSEquivSize X ≤ 2 * k := Nat.sInf_le ⟨W', heqv⟩
      omega
  have hdeg := natDegree_conwayPolynomial_of_det_ne_zero hdet
  rw [Fintype.card_fin, ← hXW.conwayPolynomial_eq] at hdeg
  rw [matrixAlgebraicGenus_def, ← hdeg]
  omega

/-- The orthogonal sum of two integral square matrices has unimodular intersection form if and
only if both summands do. -/
theorem isUnit_det_seifertIntersection_orthogonalSum_iff (X Y : IntegralSquareMatrix) :
    IsUnit ((X.orthogonalSum Y).2 - (X.orthogonalSum Y).2ᵀ).det ↔
      IsUnit (X.2 - X.2ᵀ).det ∧ IsUnit (Y.2 - Y.2ᵀ).det := by
  rcases X with ⟨n₁, V₁⟩
  rcases Y with ⟨n₂, V₂⟩
  rw [IntegralSquareMatrix.orthogonalSum_mk]
  dsimp only
  have hsub :
      (Matrix.fromBlocks V₁ 0 0 V₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm -
        ((Matrix.fromBlocks V₁ 0 0 V₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)ᵀ =
      (Matrix.fromBlocks (V₁ - V₁ᵀ) 0 0 (V₂ - V₂ᵀ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
      simp [hi, hj]
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff]

/-- Exact additivity of `matrixAlgebraicGenus` under orthogonal sum for unimodular intersection
forms. -/
theorem algebraicGenus_orthogonalSum {X Y : IntegralSquareMatrix}
    (hX : IsUnit (X.2 - X.2ᵀ).det) (hY : IsUnit (Y.2 - Y.2ᵀ).det) :
    matrixAlgebraicGenus (X.orthogonalSum Y) =
      matrixAlgebraicGenus X + matrixAlgebraicGenus Y := by
  have hXY : IsUnit ((X.orthogonalSum Y).2 - (X.orthogonalSum Y).2ᵀ).det :=
    (isUnit_det_seifertIntersection_orthogonalSum_iff X Y).mpr ⟨hX, hY⟩
  have hXne : X.2.conwayPolynomial ≠ 0 := fun h0 ↦
    hX.ne_zero (by rw [← coeff_zero_conwayPolynomial, h0, Polynomial.coeff_zero])
  have hYne : Y.2.conwayPolynomial ≠ 0 := fun h0 ↦
    hY.ne_zero (by rw [← coeff_zero_conwayPolynomial, h0, Polynomial.coeff_zero])
  have h2XY := two_mul_matrixAlgebraicGenus_eq_natDegree_conwayPolynomial hXY
  have h2X := two_mul_matrixAlgebraicGenus_eq_natDegree_conwayPolynomial hX
  have h2Y := two_mul_matrixAlgebraicGenus_eq_natDegree_conwayPolynomial hY
  have hpoly : (X.orthogonalSum Y).2.conwayPolynomial =
      X.2.conwayPolynomial * Y.2.conwayPolynomial := by
    rcases X with ⟨n₁, V₁⟩
    rcases Y with ⟨n₂, V₂⟩
    rw [IntegralSquareMatrix.orthogonalSum_mk]
    dsimp only
    rw [Matrix.conwayPolynomial_submatrix_equiv_self, conwayPolynomial_fromBlocks_zero]
  rw [hpoly, Polynomial.natDegree_mul hXne hYne] at h2XY
  omega

end PrimitiveIsotropicCompression

end MatrixConwayAndAlgebraicGenus

/-! ## Section 4: Closed-Braid Genera, Casson Invariant, and Schubert Additivity -/

section ClosedBraidGeneraAndSchubert

/-- Canonical algebraic genus of a closed braid `β`. -/
noncomputable def algebraicGenus (β : MarkovBraid) : ℕ :=
  matrixAlgebraicGenus (integralSeifertMatrix (exists_toBraid_eq_and_usesAllLevels β.braid).choose)

theorem algebraicGenus_def (β : MarkovBraid) :
    algebraicGenus β =
      matrixAlgebraicGenus
        (integralSeifertMatrix (exists_toBraid_eq_and_usesAllLevels β.braid).choose) := (rfl)

theorem algebraicGenus_eq_of_toBraid_eq_and_usesAllLevels {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) (hu : UsesAllLevels w) :
    algebraicGenus β = matrixAlgebraicGenus (integralSeifertMatrix w) := by
  have hspec := (exists_toBraid_eq_and_usesAllLevels β.braid).choose_spec
  rw [algebraicGenus_def]
  exact matrixAlgebraicGenus_eq_of_sEquivalent
    (sEquivalent_integralSeifertMatrix_of_toBraid_eq (hspec.1.trans hw.symm) hspec.2 hu)

theorem markovEquiv_algebraicGenus_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    algebraicGenus β = algebraicGenus γ := by
  rcases β with ⟨n, b⟩
  rcases γ with ⟨m, c⟩
  obtain ⟨w, rfl, hu⟩ := exists_toBraid_eq_and_usesAllLevels b
  obtain ⟨w', rfl, hu'⟩ := exists_toBraid_eq_and_usesAllLevels c
  rw [algebraicGenus_eq_of_toBraid_eq_and_usesAllLevels rfl hu,
    algebraicGenus_eq_of_toBraid_eq_and_usesAllLevels rfl hu']
  exact matrixAlgebraicGenus_eq_of_sEquivalent
    (sEquivalent_integralSeifertMatrix_of_markovEquiv h hu hu')

/-- Braided Seifert genus `g_br(β)`: least `g` realized by an all-level Markov-equivalent braid
word with `w.seifertLoops.card = 2 * g`. -/
noncomputable def braidSeifertGenus (β : MarkovBraid) : ℕ :=
  sInf { g : ℕ | ∃ (m : ℕ) (w : BraidWord (m + 1)),
    MarkovEquiv β ⟨m, w.toBraid⟩ ∧ UsesAllLevels w ∧ 2 * g = w.seifertLoops.card }

theorem braidSeifertGenus_def (β : MarkovBraid) :
    braidSeifertGenus β =
      sInf { g : ℕ | ∃ (m : ℕ) (w : BraidWord (m + 1)),
        MarkovEquiv β ⟨m, w.toBraid⟩ ∧ UsesAllLevels w ∧ 2 * g = w.seifertLoops.card } := (rfl)

theorem braidSeifertGenus_le_of_markovEquiv {β : MarkovBraid} {m g : ℕ}
    {w : BraidWord (m + 1)} (hM : MarkovEquiv β ⟨m, w.toBraid⟩) (hu : UsesAllLevels w)
    (hg : 2 * g = w.seifertLoops.card) : braidSeifertGenus β ≤ g := by
  rw [braidSeifertGenus_def]
  exact Nat.sInf_le ⟨m, w, hM, hu, hg⟩

theorem markovEquiv_braidSeifertGenus_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    braidSeifertGenus β = braidSeifertGenus γ := by
  have hset :
      { g : ℕ | ∃ (m : ℕ) (w : BraidWord (m + 1)),
          MarkovEquiv β ⟨m, w.toBraid⟩ ∧ UsesAllLevels w ∧ 2 * g = w.seifertLoops.card } =
      { g : ℕ | ∃ (m : ℕ) (w : BraidWord (m + 1)),
          MarkovEquiv γ ⟨m, w.toBraid⟩ ∧ UsesAllLevels w ∧ 2 * g = w.seifertLoops.card } := by
    ext g
    exact ⟨fun ⟨m, w, hM, hu, hg⟩ ↦ ⟨m, w, h.symm.trans hM, hu, hg⟩,
      fun ⟨m, w, hM, hu, hg⟩ ↦ ⟨m, w, h.trans hM, hu, hg⟩⟩
  rw [braidSeifertGenus_def, braidSeifertGenus_def, hset]

/-- Casson invariant `a₂(β)` of a closed braid, defined as `(β.conwayPolynomial).coeff 2`. -/
noncomputable def cassonInvariant (β : MarkovBraid) : ℤ :=
  β.conwayPolynomial.coeff 2

theorem cassonInvariant_def (β : MarkovBraid) :
    cassonInvariant β = β.conwayPolynomial.coeff 2 := (rfl)

theorem markovEquiv_cassonInvariant_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    cassonInvariant β = cassonInvariant γ := by
  rw [cassonInvariant_def, cassonInvariant_def, h.conwayPolynomial_eq]

private theorem orbitCount_eq_of_sigma_mul {n : ℕ} (c : BraidGroup (n + 1)) (i : Fin n) :
    orbitCount (BraidGroup.permHom (n + 1) (BraidGroup.sigma (n := n + 1) i * c)) =
      orbitCount (BraidGroup.permHom (n + 1) ((BraidGroup.sigma (n := n + 1) i)⁻¹ * c)) := by
  rw [map_mul, map_mul, map_inv, BraidGroup.permHom_sigma]
  have hinv : (BraidGroup.transposition (n := n + 1) i)⁻¹ =
      BraidGroup.transposition (n := n + 1) i :=
    inv_eq_of_mul_eq_one_left (BraidGroup.transposition_mul_self (n := n + 1) i)
  rw [hinv]

private theorem orbitCount_strandIncl_ne_one {n : ℕ} (b : BraidGroup (n + 1)) :
    orbitCount (BraidGroup.permHom (n + 2) (BraidGroup.strandIncl b)) ≠ 1 := by
  intro horb
  have hsc := (TauCeti.orbitCount_le_one_iff.mp horb.le) 0 (Fin.last (n + 1))
  obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
  have hfix : ∀ r : ℕ,
      (BraidGroup.permHom (n + 2) (BraidGroup.strandIncl b) ^ r) (Fin.last (n + 1)) =
        Fin.last (n + 1) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, BraidGroup.permHom_strandIncl_last]
  have hfix' : ∀ r : ℕ,
      (BraidGroup.permHom (n + 2) (BraidGroup.strandIncl b) ^ r) 0 ≠ Fin.last (n + 1) := by
    intro r h0
    have h0' : (BraidGroup.permHom (n + 2) (BraidGroup.strandIncl b) ^ r) 0 =
        (BraidGroup.permHom (n + 2) (BraidGroup.strandIncl b) ^ r) (Fin.last (n + 1)) := by
      rw [h0, hfix r]
    have hinj := ((BraidGroup.permHom (n + 2) (BraidGroup.strandIncl b) ^ r).injective h0')
    have hval := congrArg Fin.val hinj
    simp at hval
  exact hfix' k hk

theorem coeff_zero_conwayPolynomial_markov (β : MarkovBraid) :
    β.conwayPolynomial.coeff 0 =
      if β.componentCount = 1 then 1 else 0 := by
  let F : MarkovBraid → ℤ := fun γ ↦ γ.conwayPolynomial.coeff 0
  let G : MarkovBraid → ℤ :=
    fun γ ↦ if γ.componentCount = 1 then 1 else 0
  have hFG : F = G := by
    refine MarkovBraid.eq_of_skein (1 : ℤˣ) (0 : ℤ) (0 : ℤ)
      (fun _ _ h ↦ by simp [F, h.conwayPolynomial_eq])
      (fun _ _ h ↦ by simp only [G, h.componentCount_eq])
      (fun n c i ↦ ?_) (fun n c i ↦ ?_) (fun n b ↦ ?_) (fun n b ↦ ?_) ?_
    · have hs := congrArg (fun p : ℤ[X] ↦ p.coeff 0) (MarkovBraid.conwayPolynomial_skein 1 c i)
      simp only [one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero] at hs
      simpa [F] using hs
    · simp only [G, Units.val_one, inv_one, one_smul, zero_smul]
      change (if orbitCount (BraidGroup.permHom (n + 1) (BraidGroup.sigma (n := n + 1) i * c)) =
          1 then (1 : ℤ) else 0) -
        (if orbitCount (BraidGroup.permHom (n + 1)
            ((BraidGroup.sigma (n := n + 1) i)⁻¹ * c)) = 1 then 1 else 0) = 0
      rw [orbitCount_eq_of_sigma_mul c i, sub_self]
    · simp [F, MarkovBraid.conwayPolynomial_strandIncl]
    · simp only [G, zero_smul]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (orbitCount_strandIncl_ne_one b)
    · simp [F, G, MarkovBraid.conwayPolynomial_one, MarkovBraid.componentCount_one]
  exact congrFun hFG β

theorem IsKnot.coeff_zero_conwayPolynomial {β : MarkovBraid} (hβ : IsKnot β) :
    β.conwayPolynomial.coeff 0 = 1 := by
  rw [isKnot_iff] at hβ
  rw [coeff_zero_conwayPolynomial_markov, ite_eq_left_iff.mpr (fun h ↦ absurd hβ h)]

theorem isUnit_det_seifertIntersection_integralSeifertMatrix_of_isKnot {n : ℕ}
    {w : BraidWord (n + 1)} (hk : IsKnot ⟨n, w.toBraid⟩) :
    IsUnit ((integralSeifertMatrix w).2 - (integralSeifertMatrix w).2ᵀ).det := by
  have hu := UsesAllLevels.of_isKnot hk
  have hc0 : (integralSeifertMatrix w).2.conwayPolynomial.coeff 0 = 1 := by
    rw [integralSeifertMatrix_def]
    dsimp only
    rw [Matrix.conwayPolynomial_submatrix_equiv_self w.seifertMatrix (seifertLoopsFinEquiv w),
      ← BraidWord.conwayPolynomial_of_forall w
        (fun i ↦ mem_usedLevels.mp ((usesAllLevels_def w ▸ hu) ▸ Finset.mem_univ i)),
      ← MarkovBraid.conwayPolynomial_mk]
    exact hk.coeff_zero_conwayPolynomial
  rw [coeff_zero_conwayPolynomial] at hc0
  rw [hc0]
  exact isUnit_one

theorem IsKnot.coeff_one_conwayPolynomial {β : MarkovBraid} (hβ : IsKnot β) :
    β.conwayPolynomial.coeff 1 = 0 := by
  rcases β with ⟨n, b⟩
  obtain ⟨w, rfl, hu⟩ := exists_toBraid_eq_and_usesAllLevels b
  have hpoly : (⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial =
      w.seifertMatrix.conwayPolynomial := by
    rw [MarkovBraid.conwayPolynomial_mk, BraidWord.conwayPolynomial_of_forall]
    exact fun i ↦ mem_usedLevels.mp ((usesAllLevels_def w ▸ hu) ▸ Finset.mem_univ i)
  have heven : Even w.seifertLoops.card := by
    have hunit := isUnit_det_seifertIntersection_integralSeifertMatrix_of_isKnot hβ
    simpa only [fst_integralSeifertMatrix] using even_of_isUnit_det_sub_transpose hunit
  rw [hpoly]
  exact Matrix.coeff_conwayPolynomial_eq_zero_of_odd w.seifertMatrix
    (by simpa [Fintype.card_coe] using heven) 1 odd_one

theorem conwayPolynomial_connectedSum (β₁ β₂ : MarkovBraid) :
    (connectedSum β₁ β₂).conwayPolynomial = β₁.conwayPolynomial * β₂.conwayPolynomial := by
  rcases β₁ with ⟨n, b₁⟩
  rcases β₂ with ⟨m, b₂⟩
  obtain ⟨w₁, rfl, hu₁⟩ := exists_toBraid_eq_and_usesAllLevels b₁
  obtain ⟨w₂, rfl, hu₂⟩ := exists_toBraid_eq_and_usesAllLevels b₂
  have hu : UsesAllLevels (w₁.connectedSum w₂) :=
    (usesAllLevels_connectedSum_iff w₁ w₂).mpr ⟨hu₁, hu₂⟩
  rw [connectedSum_mk, ← BraidWord.toBraid_connectedSum,
    MarkovBraid.conwayPolynomial_mk, MarkovBraid.conwayPolynomial_mk,
    MarkovBraid.conwayPolynomial_mk,
    BraidWord.conwayPolynomial_of_forall _
      (fun i ↦ mem_usedLevels.mp ((usesAllLevels_def _ ▸ hu) ▸ Finset.mem_univ i)),
    BraidWord.conwayPolynomial_of_forall _
      (fun i ↦ mem_usedLevels.mp ((usesAllLevels_def _ ▸ hu₁) ▸ Finset.mem_univ i)),
    BraidWord.conwayPolynomial_of_forall _
      (fun i ↦ mem_usedLevels.mp ((usesAllLevels_def _ ▸ hu₂) ▸ Finset.mem_univ i)),
    ← Matrix.conwayPolynomial_submatrix_equiv_self (w₁.connectedSum w₂).seifertMatrix
      (TauCeti.BraidWord.seifertLoopsConnectedSumEquiv w₁ w₂),
    TauCeti.BraidWord.submatrix_seifertMatrix_connectedSum, conwayPolynomial_fromBlocks_zero]

theorem cassonInvariant_connectedSum {β₁ β₂ : MarkovBraid} (h₁ : IsKnot β₁) (h₂ : IsKnot β₂) :
    cassonInvariant (connectedSum β₁ β₂) = cassonInvariant β₁ + cassonInvariant β₂ := by
  rw [cassonInvariant_def, cassonInvariant_def, cassonInvariant_def,
    conwayPolynomial_connectedSum, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
  simp [h₁.coeff_zero_conwayPolynomial, h₂.coeff_zero_conwayPolynomial,
    h₁.coeff_one_conwayPolynomial, h₂.coeff_one_conwayPolynomial, add_comm]

theorem tristramLevineSignature_connectedSum (β₁ β₂ : MarkovBraid) (ω : ℂ) :
    (connectedSum β₁ β₂).tristramLevineSignature ω =
      β₁.tristramLevineSignature ω + β₂.tristramLevineSignature ω := by
  rcases β₁ with ⟨n, b₁⟩
  rcases β₂ with ⟨m, b₂⟩
  rw [connectedSum_mk]
  exact TauCeti.MarkovBraid.tristramLevineSignature_mk_castAdd_mul_natAdd b₁ b₂ ω

theorem IsKnot.two_mul_algebraicGenus_eq_natDegree_conwayPolynomial {β : MarkovBraid}
    (hβ : IsKnot β) : 2 * algebraicGenus β = β.conwayPolynomial.natDegree := by
  rcases β with ⟨n, b⟩
  obtain ⟨w, rfl, hu⟩ := exists_toBraid_eq_and_usesAllLevels b
  rw [algebraicGenus_eq_of_toBraid_eq_and_usesAllLevels rfl hu]
  have hpoly : (integralSeifertMatrix w).2.conwayPolynomial =
      (⟨n, w.toBraid⟩ : MarkovBraid).conwayPolynomial := by
    rw [MarkovBraid.conwayPolynomial_mk,
      BraidWord.conwayPolynomial_of_forall _
        (fun i ↦ mem_usedLevels.mp ((usesAllLevels_def w ▸ hu) ▸ Finset.mem_univ i)),
      integralSeifertMatrix_def]
    exact Matrix.conwayPolynomial_submatrix_equiv_self w.seifertMatrix (seifertLoopsFinEquiv w)
  rw [two_mul_matrixAlgebraicGenus_eq_natDegree_conwayPolynomial
      (isUnit_det_seifertIntersection_integralSeifertMatrix_of_isKnot hβ), hpoly]

theorem IsKnot.exists_markovEquiv_card_seifertLoops_eq_two_mul_braidSeifertGenus
    {β : MarkovBraid} (hβ : IsKnot β) :
    ∃ (m : ℕ) (w : BraidWord (m + 1)),
      MarkovEquiv β ⟨m, w.toBraid⟩ ∧ UsesAllLevels w ∧
        2 * braidSeifertGenus β = w.seifertLoops.card := by
  let S : Set ℕ := { g : ℕ | ∃ (m : ℕ) (w : BraidWord (m + 1)),
    MarkovEquiv β ⟨m, w.toBraid⟩ ∧ UsesAllLevels w ∧ 2 * g = w.seifertLoops.card }
  have hne : S.Nonempty := by
    rcases β with ⟨n, b⟩
    obtain ⟨w, rfl, hu⟩ := exists_toBraid_eq_and_usesAllLevels b
    have hunit := isUnit_det_seifertIntersection_integralSeifertMatrix_of_isKnot hβ
    have heven := even_of_isUnit_det_sub_transpose hunit
    rw [fst_integralSeifertMatrix] at heven
    obtain ⟨g, hg⟩ := heven
    exact ⟨g, n, w, MarkovEquiv.refl _, hu, by omega⟩
  rw [braidSeifertGenus_def]
  exact Nat.sInf_mem hne

theorem IsKnot.algebraicGenus_le_braidSeifertGenus {β : MarkovBraid} (hβ : IsKnot β) :
    algebraicGenus β ≤ braidSeifertGenus β := by
  obtain ⟨m, w, hM, hu, hg⟩ := hβ.exists_markovEquiv_card_seifertLoops_eq_two_mul_braidSeifertGenus
  rw [markovEquiv_algebraicGenus_eq hM, algebraicGenus_eq_of_toBraid_eq_and_usesAllLevels rfl hu,
    matrixAlgebraicGenus_def]
  have hle := matrixMinSEquivSize_le_fst (integralSeifertMatrix w)
  rw [fst_integralSeifertMatrix] at hle
  omega

theorem algebraicGenus_connectedSum {β₁ β₂ : MarkovBraid} (h₁ : IsKnot β₁) (h₂ : IsKnot β₂) :
    algebraicGenus (connectedSum β₁ β₂) = algebraicGenus β₁ + algebraicGenus β₂ := by
  have h₁₂ : IsKnot (connectedSum β₁ β₂) := (isKnot_connectedSum_iff β₁ β₂).mpr ⟨h₁, h₂⟩
  have hne₁ : β₁.conwayPolynomial ≠ 0 := fun h0 ↦ by
    have hc := h₁.coeff_zero_conwayPolynomial
    rw [h0, Polynomial.coeff_zero] at hc
    omega
  have hne₂ : β₂.conwayPolynomial ≠ 0 := fun h0 ↦ by
    have hc := h₂.coeff_zero_conwayPolynomial
    rw [h0, Polynomial.coeff_zero] at hc
    omega
  have h2s := h₁₂.two_mul_algebraicGenus_eq_natDegree_conwayPolynomial
  have h2₁ := h₁.two_mul_algebraicGenus_eq_natDegree_conwayPolynomial
  have h2₂ := h₂.two_mul_algebraicGenus_eq_natDegree_conwayPolynomial
  rw [conwayPolynomial_connectedSum, Polynomial.natDegree_mul hne₁ hne₂] at h2s
  omega

theorem two_mul_braidSeifertGenus_connectedSum_le {n m : ℕ}
    (w₁ : BraidWord (n + 1)) (w₂ : BraidWord (m + 1))
    (hk₁ : IsKnot ⟨n, w₁.toBraid⟩) (hk₂ : IsKnot ⟨m, w₂.toBraid⟩) :
    2 * braidSeifertGenus (connectedSum ⟨n, w₁.toBraid⟩ ⟨m, w₂.toBraid⟩) ≤
      w₁.seifertLoops.card + w₂.seifertLoops.card := by
  have hu₁ := UsesAllLevels.of_isKnot hk₁
  have hu₂ := UsesAllLevels.of_isKnot hk₂
  have hu : UsesAllLevels (w₁.connectedSum w₂) :=
    (usesAllLevels_connectedSum_iff w₁ w₂).mpr ⟨hu₁, hu₂⟩
  have hknot : IsKnot ⟨n + m, (w₁.connectedSum w₂).toBraid⟩ := by
    rw [BraidWord.toBraid_connectedSum, ← connectedSum_mk]
    exact (isKnot_connectedSum_iff _ _).mpr ⟨hk₁, hk₂⟩
  have heven := even_of_isUnit_det_sub_transpose
    (isUnit_det_seifertIntersection_integralSeifertMatrix_of_isKnot hknot)
  rw [fst_integralSeifertMatrix] at heven
  obtain ⟨g, hg⟩ := heven
  have hle : braidSeifertGenus ⟨n + m, (w₁.connectedSum w₂).toBraid⟩ ≤ g :=
    braidSeifertGenus_le_of_markovEquiv (MarkovEquiv.refl _) hu (by omega)
  rw [BraidWord.toBraid_connectedSum, ← connectedSum_mk] at hle
  rw [← card_seifertLoops_connectedSum w₁ w₂]
  omega

end ClosedBraidGeneraAndSchubert

end KnotTheory.KrammerGenusThurston
