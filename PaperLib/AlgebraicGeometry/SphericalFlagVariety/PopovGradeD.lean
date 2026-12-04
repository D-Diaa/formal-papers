/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovOppD
import TauCeti.Algebra.Lie.Orthogonal.TypeD.DiagonalCartan

/-!
# Type $D_l$ Parabolic Gradings and Opposite-Parabolic Intersections

This module applies the derivation-grading characterizations from `PopovPencil` to the split even
orthogonal Lie algebra `TypeDMat l K` ($\mathfrak{so}_{2l}(K)$) across `typeDLieEquiv`. It
establishes the 5-grading at chain nodes $i < l - 2$, the 3-grading at $i = 0$ and at the spinor
endpoint $i = l - 1$, explicit block characterizations of $\mathfrak{g}_k$, $\mathfrak{l}_i$, and
$\mathfrak{u}_i^-$, and the block characterization of
$\mathfrak{q}_{l-1} = \mathfrak{p}_{l-1} \cap \mathrm{Ad}(w_0)(\mathfrak{p}_{l-1})$ for odd
$l \ge 5$.

## Main declarations

- Weight function and witnesses: `typeDWeight`, `typeDWeight_inl`, `typeDWeight_inr`,
  `typeDWeight_four_one_witness`.
- Chain-node gradings ($i < l - 2$): `typeD_fiveGrading`, `typeD_threeGrading_zero`,
  `typeD_mem_gradeSubmodule_iff`, `typeD_mem_levi_iff`, `typeD_mem_negUnipotent_iff`.
- Spinor-endpoint gradings ($i = l - 1$, $l - 2$) and odd-$l$ opposite-parabolic intersection:
  `typeD_threeGrading_last`, `typeD_last_mem_grade_zero_iff`, `typeD_last_mem_grade_one_iff`,
  `typeD_last_mem_grade_negOne_iff`, `typeD_last_mem_negUnipotent_iff`,
  `typeD_last_gradeProj_blocks`, `typeD_last_mem_parabolicIntersectOpp_odd_iff`.
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open scoped TensorProduct _root_.Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Generic Diagonal Grading Derivations on `TypeDMat l K` -/

/-- Integer coordinate weights on `Fin l ⊕ Fin l` with cutoff `p`: sends `.inl k` to `1` and
`.inr k` to `-1` when `k.1 < p`, and to `0` otherwise. For `p = i.1 + 1` ($i < l - 2$), this gives
the diagonal grading weights for the chain parabolic node `i` of $D_l$. -/
def typeDWeight {l : ℕ} (p : ℕ) : Fin l ⊕ Fin l → ℤ
  | .inl k => if k.1 < p then 1 else 0
  | .inr k => if k.1 < p then -1 else 0

/-- Evaluation of `typeDWeight p` on the left index block `.inl k`: `1` if `k.1 < p`, else `0`. -/
@[simp]
theorem typeDWeight_inl {l : ℕ} (p : ℕ) (k : Fin l) :
    typeDWeight p (.inl k) = if k.1 < p then 1 else 0 := by rfl

/-- Evaluation of `typeDWeight p` on the right index block `.inr k`: `-1` if `k.1 < p`, else `0`. -/
@[simp]
theorem typeDWeight_inr {l : ℕ} (p : ℕ) (k : Fin l) :
    typeDWeight p (.inr k) = if k.1 < p then -1 else 0 := by rfl

/-- Concrete non-vacuity witness for `typeDWeight`: at `l = 4`, `p = 1`, `typeDWeight` attains all
three values `1`, `0`, and `-1`. -/
theorem typeDWeight_four_one_witness :
    typeDWeight (l := 4) 1 (.inl 0) = 1 ∧
      typeDWeight (l := 4) 1 (.inl 1) = 0 ∧
      typeDWeight (l := 4) 1 (.inr 0) = -1 ∧
      typeDWeight (l := 4) 1 (.inr 1) = 0 := by
  simp

section TypeDDiagDeriv

variable (K : Type u) [Field K]

private lemma typeD_add_val {l : ℕ} (X Y : TypeDMat l K) :
    (X + Y).1 = X.1 + Y.1 := rfl

private lemma typeD_neg_val {l : ℕ} (X : TypeDMat l K) :
    (-X).1 = -X.1 := rfl

private def typeDDiagElem {l : ℕ} (d : Fin l → K) : TypeDMat l K :=
  ⟨typeDDiagonalMatrix d, typeDDiagonalMatrix_mem_typeD d⟩

private def typeDDiagDeriv {l : ℕ} (d : Fin l → K) : TypeDMat l K →ₗ[K] TypeDMat l K :=
  LieAlgebra.ad K (TypeDMat l K) (typeDDiagElem K d)

private lemma typeDDiagDeriv_lie {l : ℕ} (d : Fin l → K) (X Y : TypeDMat l K) :
    typeDDiagDeriv K d ⁅X, Y⁆ =
      ⁅typeDDiagDeriv K d X, Y⁆ + ⁅X, typeDDiagDeriv K d Y⁆ := by
  simp only [typeDDiagDeriv, LieAlgebra.ad_apply, lie_lie]
  abel

private lemma typeDDiagDeriv_apply {l : ℕ} (d : Fin l → K) (X : TypeDMat l K)
    (a b : Fin l ⊕ Fin l) :
    (typeDDiagDeriv K d X).1 a b =
      (typeDDiagonalValue d a - typeDDiagonalValue d b) * X.1 a b := by
  change ⁅typeDDiagonalMatrix d, X.1⁆ a b = _
  exact typeDDiagonalMatrix_lie_apply d X.1 a b

private lemma typeDDiagDeriv_rootGenerator_chain {l : ℕ} (hl : 4 ≤ l) (d : Fin l → K)
    {j : Fin l} (hj : j.1 + 1 < l) :
    typeDDiagDeriv K d (TypeDStd.rootGenerator (K := K) l hl (.inl j)) =
      (d j - d (TypeDStd.chainNext l j hj)) •
        TypeDStd.rootGenerator (K := K) l hl (.inl j) := by
  apply Subtype.ext; ext (a | a) (b | b)
  · simp only [typeDDiagDeriv_apply, typeDDiagonalValue_inl, SetLike.val_smul, Matrix.smul_apply,
      smul_eq_mul, TypeDStd.val_rootGenerator_inl, TypeDStd.raisingMatrix_of_chain l hl hj,
      Matrix.fromBlocks_apply₁₁, Matrix.single_apply]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp
  · simp [typeDDiagDeriv_apply, TypeDStd.raisingMatrix_of_chain l hl hj]
  · simp [typeDDiagDeriv_apply, TypeDStd.raisingMatrix_of_chain l hl hj]
  · simp only [typeDDiagDeriv_apply, typeDDiagonalValue_inr, SetLike.val_smul, Matrix.smul_apply,
      smul_eq_mul, TypeDStd.val_rootGenerator_inl, TypeDStd.raisingMatrix_of_chain l hl hj,
      Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.transpose_apply, Matrix.single_apply]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; ring
    · simp

private lemma typeDDiagDeriv_rootGenerator_fork {l : ℕ} (hl : 4 ≤ l) (d : Fin l → K)
    {j : Fin l} (hj : ¬ j.1 + 1 < l) :
    typeDDiagDeriv K d (TypeDStd.rootGenerator (K := K) l hl (.inl j)) =
      (d (TypeDStd.forkLeft l hl) + d (TypeDStd.forkRight l hl)) •
        TypeDStd.rootGenerator (K := K) l hl (.inl j) := by
  have hne := TypeDStd.forkLeft_ne_forkRight l hl
  apply Subtype.ext; ext (a | a) (b | b)
  · simp [typeDDiagDeriv_apply, TypeDStd.raisingMatrix_of_fork l hl hj]
  · simp only [typeDDiagDeriv_apply, typeDDiagonalValue_inl, typeDDiagonalValue_inr,
      SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, TypeDStd.val_rootGenerator_inl,
      TypeDStd.raisingMatrix_of_fork l hl hj, Matrix.fromBlocks_apply₁₂, Matrix.sub_apply,
      Matrix.single_apply]
    by_cases h1 : TypeDStd.forkLeft l hl = a ∧ TypeDStd.forkRight l hl = b
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [true_and, ↓reduceIte, Ne.symm hne, false_and, sub_zero, mul_one]
      ring
    · by_cases h2 : TypeDStd.forkRight l hl = a ∧ TypeDStd.forkLeft l hl = b
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [h1, ↓reduceIte, true_and, zero_sub, mul_neg, mul_one]
        ring
      · simp only [h1, h2, ↓reduceIte, sub_self, mul_zero]
  · simp [typeDDiagDeriv_apply, TypeDStd.raisingMatrix_of_fork l hl hj]
  · simp [typeDDiagDeriv_apply, TypeDStd.raisingMatrix_of_fork l hl hj]

private lemma typeDDiagDeriv_rootGenerator_inr_of_inl {l : ℕ} (hl : 4 ≤ l) (d : Fin l → K)
    (j : Fin l) (c : K)
    (h : typeDDiagDeriv K d (TypeDStd.rootGenerator (K := K) l hl (.inl j)) =
      c • TypeDStd.rootGenerator (K := K) l hl (.inl j)) :
    typeDDiagDeriv K d (TypeDStd.rootGenerator (K := K) l hl (.inr j)) =
      (-c) • TypeDStd.rootGenerator (K := K) l hl (.inr j) := by
  apply Subtype.ext; ext a b
  have hba := congrArg (fun M : TypeDMat l K ↦ M.1 b a) h
  simp only [typeDDiagDeriv_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul,
    TypeDStd.val_rootGenerator_inl, TypeDStd.val_rootGenerator_inr,
    TypeDStd.loweringMatrix_eq_transpose, Matrix.transpose_apply] at hba ⊢
  linear_combination -hba

private lemma typeDLieEquiv_map_add3 [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (a b c : K ⊗[ℚ] (DynkinType.D l).lieAlgebra ht) :
    typeDLieEquiv K l ht (a + b + c) =
      typeDLieEquiv K l ht a + typeDLieEquiv K l ht b + typeDLieEquiv K l ht c := by
  have h1 : typeDLieEquiv K l ht (a + b + c) =
      typeDLieEquiv K l ht (a + b) + typeDLieEquiv K l ht c := map_add _ _ _
  have h2 : typeDLieEquiv K l ht (a + b) =
      typeDLieEquiv K l ht a + typeDLieEquiv K l ht b := map_add _ _ _
  rw [h1, h2]

end TypeDDiagDeriv

/-! ### Chain-Node Gradings ($i < l - 2$) -/

section ChainGrading

variable (K : Type u) [Field K]

private def typeDChainVec {l : ℕ} (p : ℕ) : Fin l → K :=
  fun k ↦ if k.1 < p then 1 else 0

private lemma typeDDiagonalValue_chain_eq_weight {l : ℕ} (p : ℕ) (a : Fin l ⊕ Fin l) :
    typeDDiagonalValue (typeDChainVec K p) a = (typeDWeight p a : K) := by
  rcases a with k | k
  · simp only [typeDDiagonalValue_inl, typeDChainVec, typeDWeight_inl]
    split_ifs <;> simp
  · simp only [typeDDiagonalValue_inr, typeDChainVec, typeDWeight_inr]
    split_ifs <;> simp

private lemma typeDChainDeriv_e [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (i : Fin (DynkinType.D l).rank) (hi : i.1 < l - 2)
    (j : Fin (DynkinType.D l).rank) :
    typeDDiagDeriv K (typeDChainVec K (i.1 + 1))
        (typeDLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis ht).e j)) =
      (if j = i then (1 : K) else 0) •
        typeDLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis ht).e j) := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  rw [typeDLieEquiv_e]
  by_cases hj : j.1 + 1 < l
  · rw [typeDDiagDeriv_rootGenerator_chain K hl _ hj]
    congr 1
    have hcn : (TypeDStd.chainNext l j hj).1 = j.1 + 1 := TypeDStd.chainNext_val l j hj
    simp only [typeDChainVec, hcn]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, Nat.lt_succ_self, lt_irrefl, sub_zero]
    · have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
      have hiff : j.1 < i.1 + 1 ↔ j.1 + 1 < i.1 + 1 := by omega
      simp only [hji, ↓reduceIte, hiff, sub_self]
  · rw [typeDDiagDeriv_rootGenerator_fork K hl _ hj]
    congr 1
    have hji : j ≠ i := fun h ↦ by have := congrArg Fin.val h; omega
    simp only [typeDChainVec, TypeDStd.forkLeft_val, TypeDStd.forkRight_val, hji, ↓reduceIte,
      show ¬ (l - 2 < i.1 + 1) by omega, show ¬ (l - 1 < i.1 + 1) by omega, add_zero]

private lemma typeDChainDeriv_f [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (i : Fin (DynkinType.D l).rank) (hi : i.1 < l - 2)
    (j : Fin (DynkinType.D l).rank) :
    typeDDiagDeriv K (typeDChainVec K (i.1 + 1))
        (typeDLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis ht).f j)) =
      (if j = i then (-1 : K) else 0) •
        typeDLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis ht).f j) := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  have he := typeDChainDeriv_e K ht i hi j
  rw [typeDLieEquiv_e] at he
  rw [typeDLieEquiv_f, typeDDiagDeriv_rootGenerator_inr_of_inl K hl _ j _ he]
  congr 1; split_ifs <;> simp

private lemma typeDWeight_abs_le_one {l : ℕ} (p : ℕ) (a : Fin l ⊕ Fin l) :
    |typeDWeight p a| ≤ 1 := by
  rcases a with k | k
  · simp only [typeDWeight_inl]; split_ifs <;> norm_num
  · simp only [typeDWeight_inr]; split_ifs <;> norm_num

/-- Every chain node $i < l - 2$ of $D_l$ induces a 5-grading ($|c_i(\gamma)| \le 2$).
Takes an auxiliary algebraically closed characteristic-zero field `K` (used internally via
`typeDLieEquiv` and retained in the signature for reverse-cone compatibility). -/
theorem typeD_fiveGrading [IsAlgClosed K] [CharZero K] {l : ℕ} (ht : (DynkinType.D l).Valid)
    (i : Fin (DynkinType.D l).rank) (hi : i.1 < l - 2) (γ : Fin (DynkinType.D l).numRoots) :
    |rootCoord (.D l) ht γ i| ≤ 2 := by
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_ne_zero_deriv_eq_rootCoord K (typeDLieEquiv K l ht) i
    (typeDDiagDeriv K (typeDChainVec K (i.1 + 1))) (typeDDiagDeriv_lie K _)
    (typeDChainDeriv_e K ht i hi) (typeDChainDeriv_f K ht i hi) γ
  have hnz : ∃ a b, v.1 a b ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (Subtype.ext (Matrix.ext hall))
  obtain ⟨a, b, hab⟩ := hnz
  have hval := congrArg (fun M : TypeDMat l K ↦ M.1 a b) hv_eig
  rw [typeDDiagDeriv_apply, typeDDiagonalValue_chain_eq_weight, typeDDiagonalValue_chain_eq_weight,
    ← Int.cast_sub, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at hval
  have heq : typeDWeight (i.1 + 1) a - typeDWeight (i.1 + 1) b = rootCoord (.D l) ht γ i := by
    exact_mod_cast mul_right_cancel₀ hab hval
  have ha := typeDWeight_abs_le_one (i.1 + 1) a
  have hb := typeDWeight_abs_le_one (i.1 + 1) b
  rw [← heq, abs_le]; rw [abs_le] at ha hb; omega

private lemma typeDWeight_one_abs_sub_le_one [CharZero K] {l : ℕ}
    (v : TypeDMat l K) {a b : Fin l ⊕ Fin l} (hab : v.1 a b ≠ 0) :
    |typeDWeight 1 a - typeDWeight 1 b| ≤ 1 := by
  rw [abs_le]
  rcases a with ka | ka <;> rcases b with kb | kb
  · simp only [typeDWeight_inl]; split_ifs <;> omega
  · simp only [typeDWeight_inl, typeDWeight_inr]
    split_ifs with h1 h2
    · exfalso
      have hkeq : kb = ka := Fin.ext (by omega)
      have hskew := LieAlgebra.Orthogonal.typeD.apply_inl_inr v ka kb
      rw [hkeq] at hskew hab
      have h2z : (2 : K) * v.1 (.inl ka) (.inr ka) = 0 := by
        rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hskew
      exact hab ((mul_eq_zero.mp h2z).resolve_left two_ne_zero)
    · omega
    · omega
    · omega
  · simp only [typeDWeight_inl, typeDWeight_inr]
    split_ifs with h1 h2
    · exfalso
      have hkeq : kb = ka := Fin.ext (by omega)
      have hskew := LieAlgebra.Orthogonal.typeD.apply_inr_inl v ka kb
      rw [hkeq] at hskew hab
      have h2z : (2 : K) * v.1 (.inr ka) (.inl ka) = 0 := by
        rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hskew
      exact hab ((mul_eq_zero.mp h2z).resolve_left two_ne_zero)
    · omega
    · omega
    · omega
  · simp only [typeDWeight_inr]; split_ifs <;> omega

/-- Node $1$ ($i = 0$) of $D_l$ induces a 3-grading ($|c_0(\gamma)| \le 1$).
Takes an auxiliary algebraically closed characteristic-zero field `K` (used internally via
`typeDLieEquiv` and retained in the signature for reverse-cone compatibility). -/
theorem typeD_threeGrading_zero [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (γ : Fin (DynkinType.D l).numRoots) :
    |rootCoord (.D l) ht γ ⟨0, (DynkinType.D l).rank_pos ht⟩| ≤ 1 := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  let i0 : Fin (DynkinType.D l).rank := ⟨0, (DynkinType.D l).rank_pos ht⟩
  have hi : i0.1 < l - 2 := by dsimp [i0]; omega
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_ne_zero_deriv_eq_rootCoord K (typeDLieEquiv K l ht) i0
    (typeDDiagDeriv K (typeDChainVec K 1)) (typeDDiagDeriv_lie K _)
    (typeDChainDeriv_e K ht i0 hi) (typeDChainDeriv_f K ht i0 hi) γ
  have hnz : ∃ a b, v.1 a b ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (Subtype.ext (Matrix.ext hall))
  obtain ⟨a, b, hab⟩ := hnz
  have hval := congrArg (fun M : TypeDMat l K ↦ M.1 a b) hv_eig
  rw [typeDDiagDeriv_apply, typeDDiagonalValue_chain_eq_weight, typeDDiagonalValue_chain_eq_weight,
    ← Int.cast_sub, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at hval
  have heq : typeDWeight 1 a - typeDWeight 1 b = rootCoord (.D l) ht γ i0 := by
    exact_mod_cast mul_right_cancel₀ hab hval
  rw [← heq]
  exact typeDWeight_one_abs_sub_le_one K v hab

/-- Entrywise characterization of $\mathfrak{g}_k$ for a chain node $i < l - 2$ of $D_l$. -/
theorem typeD_mem_gradeSubmodule_iff [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (i : Fin (DynkinType.D l).rank) (hi : i.1 < l - 2) (k : ℤ)
    (x : K ⊗[ℚ] (DynkinType.D l).lieAlgebra ht) :
    x ∈ gradeSubmodule (.D l) ht i k K ↔
      ∀ a b, typeDWeight (i.1 + 1) a - typeDWeight (i.1 + 1) b ≠ k →
        (typeDLieEquiv K l ht x).1 a b = 0 := by
  rw [mem_gradeSubmodule_iff_deriv K (typeDLieEquiv K l ht) i
    (typeDDiagDeriv K (typeDChainVec K (i.1 + 1))) (typeDDiagDeriv_lie K _)
    (typeDChainDeriv_e K ht i hi) (typeDChainDeriv_f K ht i hi)]
  constructor
  · intro h a b hne
    have hval := congrArg (fun M : TypeDMat l K ↦ M.1 a b) h
    rw [typeDDiagDeriv_apply, typeDDiagonalValue_chain_eq_weight,
      typeDDiagonalValue_chain_eq_weight, ← Int.cast_sub, SetLike.val_smul, Matrix.smul_apply,
      smul_eq_mul] at hval
    have hsub : (((typeDWeight (i.1 + 1) a - typeDWeight (i.1 + 1) b : ℤ) : K) - (k : K)) *
        (typeDLieEquiv K l ht x).1 a b = 0 := by linear_combination hval
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))
  · intro hall
    apply Subtype.ext; ext a b
    rw [typeDDiagDeriv_apply, typeDDiagonalValue_chain_eq_weight,
      typeDDiagonalValue_chain_eq_weight, ← Int.cast_sub, SetLike.val_smul, Matrix.smul_apply,
      smul_eq_mul]
    by_cases h : typeDWeight (i.1 + 1) a - typeDWeight (i.1 + 1) b = k
    · rw [h]
    · rw [hall a b h, mul_zero, mul_zero]

/-- Entrywise characterization of the Levi subalgebra $\mathfrak{l}_i$ for $i < l - 2$ of $D_l$. -/
theorem typeD_mem_levi_iff [IsAlgClosed K] [CharZero K] {l : ℕ} (ht : (DynkinType.D l).Valid)
    (i : Fin (DynkinType.D l).rank) (hi : i.1 < l - 2)
    (x : K ⊗[ℚ] (DynkinType.D l).lieAlgebra ht) :
    x ∈ leviSubalgebra (.D l) ht i K ↔
      ∀ a b, typeDWeight (i.1 + 1) a ≠ typeDWeight (i.1 + 1) b →
        (typeDLieEquiv K l ht x).1 a b = 0 := by
  rw [mem_leviSubalgebra_iff_mem_gradeSubmodule_zero, typeD_mem_gradeSubmodule_iff K ht i hi]
  exact ⟨fun h a b hne ↦ h a b (sub_ne_zero.mpr hne), fun h a b hne ↦ h a b (sub_ne_zero.mp hne)⟩

private def typeDChainFilter {l : ℕ} (p : ℕ) (k : ℤ) (X : TypeDMat l K) : TypeDMat l K :=
  mkTypeD K
    (Matrix.of fun a b ↦ if typeDWeight p (.inl a) - typeDWeight p (.inl b) = k
      then X.1 (.inl a) (.inl b) else 0)
    (Matrix.of fun a b ↦ if typeDWeight p (.inl a) - typeDWeight p (.inr b) = k
      then X.1 (.inl a) (.inr b) else 0)
    (Matrix.of fun a b ↦ if typeDWeight p (.inr a) - typeDWeight p (.inl b) = k
      then X.1 (.inr a) (.inl b) else 0)
    (fun a b ↦ by
      simp only [Matrix.of_apply, typeDWeight_inl, typeDWeight_inr]
      split_ifs <;> first
        | exact LieAlgebra.Orthogonal.typeD.apply_inl_inr X a b
        | (exfalso; omega) | simp only [neg_zero])
    (fun a b ↦ by
      simp only [Matrix.of_apply, typeDWeight_inl, typeDWeight_inr]
      split_ifs <;> first
        | exact LieAlgebra.Orthogonal.typeD.apply_inr_inl X a b
        | (exfalso; omega) | simp only [neg_zero])

private lemma typeDChainFilter_apply {l : ℕ} (p : ℕ) (k : ℤ) (X : TypeDMat l K)
    (a b : Fin l ⊕ Fin l) :
    (typeDChainFilter K p k X).1 a b =
      if typeDWeight p a - typeDWeight p b = k then X.1 a b else 0 := by
  rcases a with a | a <;> rcases b with b | b
  · simp only [typeDChainFilter, mkTypeD_val, mkTypeDMatrix_inl_inl, Matrix.of_apply]
  · simp only [typeDChainFilter, mkTypeD_val, mkTypeDMatrix_inl_inr, Matrix.of_apply]
  · simp only [typeDChainFilter, mkTypeD_val, mkTypeDMatrix_inr_inl, Matrix.of_apply]
  · simp only [typeDChainFilter, mkTypeD_val, mkTypeDMatrix_inr_inr, Matrix.of_apply,
      typeDWeight_inl, typeDWeight_inr]
    have hskew := LieAlgebra.Orthogonal.typeD.apply_inr_inr X a b
    split_ifs <;> first | exact hskew.symm | (exfalso; omega) | simp only [neg_zero]

/-- Entrywise characterization of $\mathfrak{u}_i^-$ for a chain node $i < l - 2$ of $D_l$. -/
theorem typeD_mem_negUnipotent_iff [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (i : Fin (DynkinType.D l).rank) (hi : i.1 < l - 2)
    (x : K ⊗[ℚ] (DynkinType.D l).lieAlgebra ht) :
    x ∈ negUnipotentSubmodule (.D l) ht ({i}ᶜ) K ↔
      ∀ a b, 0 ≤ typeDWeight (i.1 + 1) a - typeDWeight (i.1 + 1) b →
        (typeDLieEquiv K l ht x).1 a b = 0 := by
  let φ := typeDLieEquiv K l ht
  constructor
  · intro hx a b hge
    let b0 := (chevalleyLieBasis (.D l) ht).baseChange K
    obtain ⟨hinl, hinr⟩ := (mem_negUnipotentSubmodule_iff K ({i}ᶜ) x).mp hx
    have hmap : φ x = ∑ idx, b0.repr x idx • φ (b0 idx) := by
      conv_lhs => rw [← b0.sum_repr x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun idx _ ↦ map_smul φ _ _
    let ev : TypeDMat l K →ₗ[K] K :=
      { toFun := fun M ↦ M.1 a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [show (φ x).1 a b = ∑ idx, b0.repr x idx * (φ (b0 idx)).1 a b by
      change ev (φ x) = _; rw [hmap, map_sum]
      exact Finset.sum_congr rfl fun idx _ ↦ by rw [map_smul]; rfl]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    cases idx with
    | inl j => rw [hinl j, zero_mul]
    | inr γ =>
      by_cases hγ : γ ∈ parabolicRoots (.D l) ht ({i}ᶜ)
      · rw [hinr γ hγ, zero_mul]
      · have hlt : rootCoord (.D l) ht γ i < 0 := by
          by_contra hge'; push Not at hge'
          apply hγ; rw [mem_parabolicRoots]; intro j hj
          have hji : j = i := Set.mem_singleton_iff.mp (Set.notMem_compl_iff.mp hj)
          rwa [hji]
        have hmem : b0 (.inr γ) ∈ gradeSubmodule (.D l) ht i (rootCoord (.D l) ht γ i) K := by
          have hbe : b0 (.inr γ) = (1 : K) ⊗ₜ[ℚ] (DynkinType.D l).chevalleySystem ht γ := by
            rw [Module.Basis.baseChange_apply, chevalleyLieBasis_inr]
          rw [hbe]; exact one_tmul_chevalleySystem_mem_gradeSubmodule K rfl
        rw [((typeD_mem_gradeSubmodule_iff K ht i hi _ _).mp hmem) a b (by omega), mul_zero]
  · intro hzero
    let X := φ x
    let x1 := φ.symm (typeDChainFilter K (i.1 + 1) (-1) X)
    let x2 := φ.symm (typeDChainFilter K (i.1 + 1) (-2) X)
    have hx1 : x1 ∈ gradeSubmodule (.D l) ht i (-1) K := by
      rw [typeD_mem_gradeSubmodule_iff K ht i hi (-1)]
      intro a b hne
      have heq : φ x1 = typeDChainFilter K (i.1 + 1) (-1) X := φ.apply_symm_apply _
      rw [show (typeDLieEquiv K l ht x1).1 = (typeDChainFilter K (i.1 + 1) (-1) X).1 from
        congrArg Subtype.val heq, typeDChainFilter_apply]
      simp only [hne, ↓reduceIte]
    have hx2 : x2 ∈ gradeSubmodule (.D l) ht i (-2) K := by
      rw [typeD_mem_gradeSubmodule_iff K ht i hi (-2)]
      intro a b hne
      have heq : φ x2 = typeDChainFilter K (i.1 + 1) (-2) X := φ.apply_symm_apply _
      rw [show (typeDLieEquiv K l ht x2).1 = (typeDChainFilter K (i.1 + 1) (-2) X).1 from
        congrArg Subtype.val heq, typeDChainFilter_apply]
      simp only [hne, ↓reduceIte]
    have hsum : x = x1 + x2 := EquivLike.injective φ (by
      have hadd : φ (x1 + x2) =
          typeDChainFilter K (i.1 + 1) (-1) X + typeDChainFilter K (i.1 + 1) (-2) X := by
        have h : φ (x1 + x2) = φ x1 + φ x2 := map_add φ x1 x2
        rw [h, φ.apply_symm_apply, φ.apply_symm_apply]
      rw [hadd]
      apply Subtype.ext; ext a b
      rw [typeD_add_val, Matrix.add_apply, typeDChainFilter_apply, typeDChainFilter_apply]
      have ha := typeDWeight_abs_le_one (i.1 + 1) a
      have hb := typeDWeight_abs_le_one (i.1 + 1) b
      rw [abs_le] at ha hb
      by_cases hge : 0 ≤ typeDWeight (i.1 + 1) a - typeDWeight (i.1 + 1) b
      · have hne1 : typeDWeight (i.1 + 1) a - typeDWeight (i.1 + 1) b ≠ -1 := by omega
        have hne2 : typeDWeight (i.1 + 1) a - typeDWeight (i.1 + 1) b ≠ -2 := by omega
        simp only [hne1, hne2, ↓reduceIte, add_zero]
        exact hzero a b hge
      · have hcases : typeDWeight (i.1 + 1) a - typeDWeight (i.1 + 1) b = -1 ∨
            typeDWeight (i.1 + 1) a - typeDWeight (i.1 + 1) b = -2 := by omega
        rcases hcases with h1 | h2
        · simp [h1, X]
        · simp [h2, X])
    rw [hsum]
    exact Submodule.add_mem _ (gradeSubmodule_le_negUnipotent K (by omega) hx1)
      (gradeSubmodule_le_negUnipotent K (by omega) hx2)

end ChainGrading

/-! ### Spinor-Endpoint Gradings ($l - 1$, $l - 2$) and Odd-$l$ $\mathfrak{q}_{l-1}$ -/

section SpinorGrading

variable (K : Type u) [Field K]

private def dLast (l : ℕ) (ht : (DynkinType.D l).Valid) : Fin (DynkinType.D l).rank :=
  ⟨l - 1, by have := DynkinType.valid_D.mp ht; simp; omega⟩

private def dPenult (l : ℕ) (ht : (DynkinType.D l).Valid) : Fin (DynkinType.D l).rank :=
  ⟨l - 2, by have := DynkinType.valid_D.mp ht; simp; omega⟩

private def typeDSpinVec {l : ℕ} : Fin l → K :=
  fun _ ↦ (2 : K)⁻¹

private lemma typeDSpinDeriv_e [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (j : Fin (DynkinType.D l).rank) :
    typeDDiagDeriv K (typeDSpinVec K (l := l))
        (typeDLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis ht).e j)) =
      (if j = dLast l ht then (1 : K) else 0) •
        typeDLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis ht).e j) := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  rw [typeDLieEquiv_e]
  by_cases hj : j.1 + 1 < l
  · rw [typeDDiagDeriv_rootGenerator_chain K hl _ hj]
    congr 1
    have hne : j ≠ dLast l ht := fun h ↦ by
      have := congrArg Fin.val h; dsimp [dLast] at this; omega
    simp only [typeDSpinVec, hne, ↓reduceIte, sub_self]
  · rw [typeDDiagDeriv_rootGenerator_fork K hl _ hj]
    have hjlt : j.1 < l := by simpa only [DynkinType.rank_D] using j.2
    have heq : j = dLast l ht := Fin.ext (by dsimp [dLast]; omega)
    simp only [heq, ↓reduceIte, typeDSpinVec]
    congr 1; field_simp; ring

private lemma typeDSpinDeriv_f [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (j : Fin (DynkinType.D l).rank) :
    typeDDiagDeriv K (typeDSpinVec K (l := l))
        (typeDLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis ht).f j)) =
      (if j = dLast l ht then (-1 : K) else 0) •
        typeDLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis ht).f j) := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  have he := typeDSpinDeriv_e K ht j
  rw [typeDLieEquiv_e] at he
  rw [typeDLieEquiv_f, typeDDiagDeriv_rootGenerator_inr_of_inl K hl _ j _ he]
  congr 1; split_ifs <;> simp

private lemma typeDDiagDeriv_spin_block [CharZero K] {l : ℕ} (X : TypeDMat l K) (a b : Fin l) :
    (typeDDiagDeriv K (typeDSpinVec K (l := l)) X).1 (.inl a) (.inl b) = 0 ∧
    (typeDDiagDeriv K (typeDSpinVec K (l := l)) X).1 (.inl a) (.inr b) = X.1 (.inl a) (.inr b) ∧
    (typeDDiagDeriv K (typeDSpinVec K (l := l)) X).1 (.inr a) (.inl b) = -X.1 (.inr a) (.inl b) ∧
    (typeDDiagDeriv K (typeDSpinVec K (l := l)) X).1 (.inr a) (.inr b) = 0 := by
  have h2 : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [typeDDiagDeriv_apply, typeDSpinVec]
  · simp only [typeDDiagDeriv_apply, typeDDiagonalValue_inl, typeDDiagonalValue_inr,
      typeDSpinVec, sub_neg_eq_add, h2, one_mul]
  · simp only [typeDDiagDeriv_apply, typeDDiagonalValue_inl, typeDDiagonalValue_inr,
      typeDSpinVec]
    have hneg : -(2 : K)⁻¹ - (2 : K)⁻¹ = -1 := by linear_combination -h2
    rw [hneg, neg_one_mul]
  · simp [typeDDiagDeriv_apply, typeDSpinVec]

/-- The spinor node $i = l - 1$ of $D_l$ induces an exact 3-grading ($|c_{l-1}(\gamma)| \le 1$).
Takes an auxiliary algebraically closed characteristic-zero field `K` (used internally via
`typeDLieEquiv` and retained in the signature for reverse-cone compatibility). -/
theorem typeD_threeGrading_last [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (γ : Fin (DynkinType.D l).numRoots) :
    |rootCoord (.D l) ht γ ⟨l - 1, by have := DynkinType.valid_D.mp ht; simp; omega⟩| ≤ 1 := by
  change |rootCoord (.D l) ht γ (dLast l ht)| ≤ 1
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_ne_zero_deriv_eq_rootCoord K (typeDLieEquiv K l ht)
    (dLast l ht) (typeDDiagDeriv K (typeDSpinVec K (l := l))) (typeDDiagDeriv_lie K _)
    (typeDSpinDeriv_e K ht) (typeDSpinDeriv_f K ht) γ
  have hnz : ∃ a b, v.1 a b ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (Subtype.ext (Matrix.ext hall))
  obtain ⟨a, b, hab⟩ := hnz
  have hval := congrArg (fun M : TypeDMat l K ↦ M.1 a b) hv_eig
  rw [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at hval
  rcases a with a | a <;> rcases b with b | b
  · rw [(typeDDiagDeriv_spin_block K v a b).1] at hval
    have hc : (rootCoord (.D l) ht γ (dLast l ht) : K) = 0 :=
      (mul_eq_zero.mp hval.symm).resolve_right hab
    have hcZ : rootCoord (.D l) ht γ (dLast l ht) = 0 := by exact_mod_cast hc
    rw [hcZ]; norm_num
  · rw [(typeDDiagDeriv_spin_block K v a b).2.1] at hval
    have hc : (rootCoord (.D l) ht γ (dLast l ht) : K) = 1 :=
      mul_right_cancel₀ hab (by linear_combination -hval)
    have hcZ : rootCoord (.D l) ht γ (dLast l ht) = 1 := by exact_mod_cast hc
    rw [hcZ]; norm_num
  · rw [(typeDDiagDeriv_spin_block K v a b).2.2.1] at hval
    have hc : (rootCoord (.D l) ht γ (dLast l ht) : K) = -1 :=
      mul_right_cancel₀ hab (by linear_combination -hval)
    have hcZ : rootCoord (.D l) ht γ (dLast l ht) = -1 := by exact_mod_cast hc
    rw [hcZ]; norm_num
  · rw [(typeDDiagDeriv_spin_block K v a b).2.2.2] at hval
    have hc : (rootCoord (.D l) ht γ (dLast l ht) : K) = 0 :=
      (mul_eq_zero.mp hval.symm).resolve_right hab
    have hcZ : rootCoord (.D l) ht γ (dLast l ht) = 0 := by exact_mod_cast hc
    rw [hcZ]; norm_num

/-- Block characterization of grade $0$ (Levi $\mathfrak{l}_{l-1}$) at the spinor node $l - 1$. -/
theorem typeD_last_mem_grade_zero_iff [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (x : K ⊗[ℚ] (DynkinType.D l).lieAlgebra ht) :
    x ∈ gradeSubmodule (.D l) ht
        ⟨l - 1, by have := DynkinType.valid_D.mp ht; simp; omega⟩ 0 K ↔
      (∀ a b, (typeDLieEquiv K l ht x).1 (.inl a) (.inr b) = 0) ∧
      (∀ a b, (typeDLieEquiv K l ht x).1 (.inr a) (.inl b) = 0) := by
  change x ∈ gradeSubmodule (.D l) ht (dLast l ht) 0 K ↔ _
  rw [mem_gradeSubmodule_iff_deriv K (typeDLieEquiv K l ht) (dLast l ht)
    (typeDDiagDeriv K (typeDSpinVec K (l := l))) (typeDDiagDeriv_lie K _)
    (typeDSpinDeriv_e K ht) (typeDSpinDeriv_f K ht), Int.cast_zero, zero_smul]
  constructor
  · intro h
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
    · have := congrArg (fun M : TypeDMat l K ↦ M.1 (.inl a) (.inr b)) h
      rwa [(typeDDiagDeriv_spin_block K _ a b).2.1] at this
    · have := congrArg (fun M : TypeDMat l K ↦ M.1 (.inr a) (.inl b)) h
      rw [(typeDDiagDeriv_spin_block K _ a b).2.2.1] at this
      exact neg_eq_zero.mp this
  · rintro ⟨hB, hC⟩
    apply Subtype.ext; ext (a | a) (b | b)
    · exact (typeDDiagDeriv_spin_block K _ a b).1
    · rw [(typeDDiagDeriv_spin_block K _ a b).2.1, hB]; rfl
    · rw [(typeDDiagDeriv_spin_block K _ a b).2.2.1, hC, neg_zero]; rfl
    · exact (typeDDiagDeriv_spin_block K _ a b).2.2.2

/-- Block characterization of grade $+1$ at the spinor node $l - 1$. -/
theorem typeD_last_mem_grade_one_iff [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (x : K ⊗[ℚ] (DynkinType.D l).lieAlgebra ht) :
    x ∈ gradeSubmodule (.D l) ht
        ⟨l - 1, by have := DynkinType.valid_D.mp ht; simp; omega⟩ 1 K ↔
      (∀ a b, (typeDLieEquiv K l ht x).1 (.inl a) (.inl b) = 0) ∧
      (∀ a b, (typeDLieEquiv K l ht x).1 (.inr a) (.inl b) = 0) := by
  change x ∈ gradeSubmodule (.D l) ht (dLast l ht) 1 K ↔ _
  rw [mem_gradeSubmodule_iff_deriv K (typeDLieEquiv K l ht) (dLast l ht)
    (typeDDiagDeriv K (typeDSpinVec K (l := l))) (typeDDiagDeriv_lie K _)
    (typeDSpinDeriv_e K ht) (typeDSpinDeriv_f K ht), Int.cast_one, one_smul]
  constructor
  · intro h
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
    · have := congrArg (fun M : TypeDMat l K ↦ M.1 (.inl a) (.inl b)) h
      rw [(typeDDiagDeriv_spin_block K _ a b).1] at this; exact this.symm
    · have := congrArg (fun M : TypeDMat l K ↦ M.1 (.inr a) (.inl b)) h
      rw [(typeDDiagDeriv_spin_block K _ a b).2.2.1] at this
      have h2 : (2 : K) * (typeDLieEquiv K l ht x).1 (.inr a) (.inl b) = 0 := by
        linear_combination -this
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · rintro ⟨hA, hC⟩
    apply Subtype.ext; ext (a | a) (b | b)
    · rw [(typeDDiagDeriv_spin_block K _ a b).1, hA]
    · exact (typeDDiagDeriv_spin_block K _ a b).2.1
    · rw [(typeDDiagDeriv_spin_block K _ a b).2.2.1, hC, neg_zero]
    · rw [(typeDDiagDeriv_spin_block K _ a b).2.2.2,
        LieAlgebra.Orthogonal.typeD.apply_inr_inr, hA, neg_zero]

/-- Block characterization of grade $-1$ at the spinor node $l - 1$. -/
theorem typeD_last_mem_grade_negOne_iff [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (x : K ⊗[ℚ] (DynkinType.D l).lieAlgebra ht) :
    x ∈ gradeSubmodule (.D l) ht
        ⟨l - 1, by have := DynkinType.valid_D.mp ht; simp; omega⟩ (-1) K ↔
      (∀ a b, (typeDLieEquiv K l ht x).1 (.inl a) (.inl b) = 0) ∧
      (∀ a b, (typeDLieEquiv K l ht x).1 (.inl a) (.inr b) = 0) := by
  change x ∈ gradeSubmodule (.D l) ht (dLast l ht) (-1) K ↔ _
  rw [mem_gradeSubmodule_iff_deriv K (typeDLieEquiv K l ht) (dLast l ht)
    (typeDDiagDeriv K (typeDSpinVec K (l := l))) (typeDDiagDeriv_lie K _)
    (typeDSpinDeriv_e K ht) (typeDSpinDeriv_f K ht), Int.cast_neg, Int.cast_one, neg_one_smul]
  constructor
  · intro h
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
    · have := congrArg (fun M : TypeDMat l K ↦ M.1 (.inl a) (.inl b)) h
      rw [(typeDDiagDeriv_spin_block K _ a b).1, typeD_neg_val, Matrix.neg_apply] at this
      exact neg_eq_zero.mp this.symm
    · have := congrArg (fun M : TypeDMat l K ↦ M.1 (.inl a) (.inr b)) h
      rw [(typeDDiagDeriv_spin_block K _ a b).2.1, typeD_neg_val, Matrix.neg_apply] at this
      have h2 : (2 : K) * (typeDLieEquiv K l ht x).1 (.inl a) (.inr b) = 0 := by
        linear_combination this
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · rintro ⟨hA, hB⟩
    apply Subtype.ext; ext (a | a) (b | b)
    · rw [(typeDDiagDeriv_spin_block K _ a b).1, typeD_neg_val, Matrix.neg_apply, hA, neg_zero]
    · rw [(typeDDiagDeriv_spin_block K _ a b).2.1, typeD_neg_val, Matrix.neg_apply, hB, neg_zero]
    · rw [(typeDDiagDeriv_spin_block K _ a b).2.2.1, typeD_neg_val, Matrix.neg_apply]
    · rw [(typeDDiagDeriv_spin_block K _ a b).2.2.2, typeD_neg_val, Matrix.neg_apply,
        LieAlgebra.Orthogonal.typeD.apply_inr_inr, hA, neg_zero, neg_zero]

/-- Block characterization of $\mathfrak{u}_{l-1}^-$ at the spinor node $l - 1$. -/
theorem typeD_last_mem_negUnipotent_iff [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (x : K ⊗[ℚ] (DynkinType.D l).lieAlgebra ht) :
    x ∈ negUnipotentSubmodule (.D l) ht
        ({⟨l - 1, by have := DynkinType.valid_D.mp ht; simp; omega⟩}ᶜ) K ↔
      (∀ a b, (typeDLieEquiv K l ht x).1 (.inl a) (.inl b) = 0) ∧
      (∀ a b, (typeDLieEquiv K l ht x).1 (.inl a) (.inr b) = 0) := by
  change x ∈ negUnipotentSubmodule (.D l) ht ({dLast l ht}ᶜ) K ↔ _
  rw [← typeD_last_mem_grade_negOne_iff K ht]
  change x ∈ negUnipotentSubmodule (.D l) ht ({dLast l ht}ᶜ) K ↔
    x ∈ gradeSubmodule (.D l) ht (dLast l ht) (-1) K
  constructor
  · intro hx
    obtain ⟨hinl, hinr⟩ := (mem_negUnipotentSubmodule_iff K _ x).mp hx
    rw [mem_gradeSubmodule_iff]
    refine ⟨fun _ ↦ hinl, fun γ hγ ↦ hinr γ ?_⟩
    rw [mem_parabolicRoots]
    intro j hj
    have hji : j = dLast l ht := Set.mem_singleton_iff.mp (Set.notMem_compl_iff.mp hj)
    have hle : |rootCoord (.D l) ht γ (dLast l ht)| ≤ 1 := typeD_threeGrading_last K ht γ
    rw [abs_le] at hle
    rw [hji]; omega
  · exact fun hx ↦ gradeSubmodule_le_negUnipotent K (show (-1 : ℤ) < 0 by decide) hx

private lemma gradeProj_three_eq_single [CharZero K] {t : DynkinType} {ht : t.Valid}
    (i : Fin t.rank) {a b c : ℤ} (hba : b ≠ a) (hca : c ≠ a)
    {x xa xb xc : K ⊗[ℚ] t.lieAlgebra ht} (hsum : x = xa + xb + xc)
    (hxa : xa ∈ gradeSubmodule t ht i a K) (hxb : xb ∈ gradeSubmodule t ht i b K)
    (hxc : xc ∈ gradeSubmodule t ht i c K) :
    gradeProj t ht i a K x = ⟨xa, hxa⟩ := by
  rw [hsum, LinearMap.map_add, LinearMap.map_add,
    gradeProj_apply_mem K i a ⟨xa, hxa⟩,
    gradeProj_apply_mem_ne K i hba hxb,
    gradeProj_apply_mem_ne K i hca hxc, add_zero, add_zero]

private lemma gradeProj_three_eq [CharZero K] {t : DynkinType} {ht : t.Valid}
    (i : Fin t.rank) {x x0 x1 xm : K ⊗[ℚ] t.lieAlgebra ht} (hsum : x = x0 + x1 + xm)
    (hx0 : x0 ∈ gradeSubmodule t ht i 0 K) (hx1 : x1 ∈ gradeSubmodule t ht i 1 K)
    (hxm : xm ∈ gradeSubmodule t ht i (-1) K) :
    gradeProj t ht i 0 K x = ⟨x0, hx0⟩ ∧
    gradeProj t ht i 1 K x = ⟨x1, hx1⟩ ∧
    gradeProj t ht i (-1) K x = ⟨xm, hxm⟩ :=
  ⟨gradeProj_three_eq_single K i (by decide) (by decide) hsum hx0 hx1 hxm,
   gradeProj_three_eq_single K i (by decide) (by decide) (by rw [hsum]; abel) hx1 hx0 hxm,
   gradeProj_three_eq_single K i (by decide) (by decide) (by rw [hsum]; abel) hxm hx0 hx1⟩

/-- Block projections of `gradeProj` at grades $0, 1, -1$ for the spinor node $l - 1$. -/
theorem typeD_last_gradeProj_blocks [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (x : K ⊗[ℚ] (DynkinType.D l).lieAlgebra ht) :
    let X := typeDLieEquiv K l ht x
    let i := (⟨l - 1, by have := DynkinType.valid_D.mp ht; simp; omega⟩ :
      Fin (DynkinType.D l).rank)
    (typeDLieEquiv K l ht (gradeProj (.D l) ht i 0 K x).1).1 =
      mkTypeDMatrix K (Matrix.of fun a b ↦ X.1 (.inl a) (.inl b)) 0 0 ∧
    (typeDLieEquiv K l ht (gradeProj (.D l) ht i 1 K x).1).1 =
      mkTypeDMatrix K 0 (Matrix.of fun a b ↦ X.1 (.inl a) (.inr b)) 0 ∧
    (typeDLieEquiv K l ht (gradeProj (.D l) ht i (-1) K x).1).1 =
      mkTypeDMatrix K 0 0 (Matrix.of fun a b ↦ X.1 (.inr a) (.inl b)) := by
  intro X
  change (typeDLieEquiv K l ht (gradeProj (.D l) ht (dLast l ht) 0 K x).1).1 = _ ∧
    (typeDLieEquiv K l ht (gradeProj (.D l) ht (dLast l ht) 1 K x).1).1 = _ ∧
    (typeDLieEquiv K l ht (gradeProj (.D l) ht (dLast l ht) (-1) K x).1).1 = _
  let φ := typeDLieEquiv K l ht
  let A : Matrix (Fin l) (Fin l) K := Matrix.of fun a b ↦ X.1 (.inl a) (.inl b)
  let B : Matrix (Fin l) (Fin l) K := Matrix.of fun a b ↦ X.1 (.inl a) (.inr b)
  let C : Matrix (Fin l) (Fin l) K := Matrix.of fun a b ↦ X.1 (.inr a) (.inl b)
  let X0 : TypeDMat l K := mkTypeD K A 0 0 (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  let X1 : TypeDMat l K := mkTypeD K 0 B 0
    (fun a b ↦ LieAlgebra.Orthogonal.typeD.apply_inl_inr X a b) (fun _ _ ↦ by simp)
  let Xm : TypeDMat l K := mkTypeD K 0 0 C
    (fun _ _ ↦ by simp) (fun a b ↦ LieAlgebra.Orthogonal.typeD.apply_inr_inl X a b)
  have hX0v : X0.1 = mkTypeDMatrix K A 0 0 := mkTypeD_val K A 0 0 _ _
  have hX1v : X1.1 = mkTypeDMatrix K 0 B 0 := mkTypeD_val K 0 B 0 _ _
  have hXmv : Xm.1 = mkTypeDMatrix K 0 0 C := mkTypeD_val K 0 0 C _ _
  let x0 := φ.symm X0
  let x1 := φ.symm X1
  let xm := φ.symm Xm
  have hφ0 : typeDLieEquiv K l ht x0 = X0 := φ.apply_symm_apply X0
  have hφ1 : typeDLieEquiv K l ht x1 = X1 := φ.apply_symm_apply X1
  have hφm : typeDLieEquiv K l ht xm = Xm := φ.apply_symm_apply Xm
  have hx0 : x0 ∈ gradeSubmodule (.D l) ht (dLast l ht) 0 K := by
    change x0 ∈ gradeSubmodule (.D l) ht ⟨l - 1, _⟩ 0 K
    rw [typeD_last_mem_grade_zero_iff K ht]
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
    · rw [hφ0, hX0v, mkTypeDMatrix_inl_inr, Matrix.zero_apply]
    · rw [hφ0, hX0v, mkTypeDMatrix_inr_inl, Matrix.zero_apply]
  have hx1 : x1 ∈ gradeSubmodule (.D l) ht (dLast l ht) 1 K := by
    change x1 ∈ gradeSubmodule (.D l) ht ⟨l - 1, _⟩ 1 K
    rw [typeD_last_mem_grade_one_iff K ht]
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
    · rw [hφ1, hX1v, mkTypeDMatrix_inl_inl, Matrix.zero_apply]
    · rw [hφ1, hX1v, mkTypeDMatrix_inr_inl, Matrix.zero_apply]
  have hxm : xm ∈ gradeSubmodule (.D l) ht (dLast l ht) (-1) K := by
    change xm ∈ gradeSubmodule (.D l) ht ⟨l - 1, _⟩ (-1) K
    rw [typeD_last_mem_grade_negOne_iff K ht]
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
    · rw [hφm, hXmv, mkTypeDMatrix_inl_inl, Matrix.zero_apply]
    · rw [hφm, hXmv, mkTypeDMatrix_inl_inr, Matrix.zero_apply]
  have hsum : x = x0 + x1 + xm := EquivLike.injective φ (by
    change typeDLieEquiv K l ht x = typeDLieEquiv K l ht (x0 + x1 + xm)
    rw [typeDLieEquiv_map_add3 K ht x0 x1 xm, hφ0, hφ1, hφm]
    apply Subtype.ext; ext (a | a) (b | b)
    · change X.1 (.inl a) (.inl b) = (X0 + X1 + Xm).1 (.inl a) (.inl b)
      rw [typeD_add_val, typeD_add_val, hX0v, hX1v, hXmv]
      simp only [Matrix.add_apply, mkTypeDMatrix_inl_inl, Matrix.zero_apply, add_zero, A,
        Matrix.of_apply]
    · change X.1 (.inl a) (.inr b) = (X0 + X1 + Xm).1 (.inl a) (.inr b)
      rw [typeD_add_val, typeD_add_val, hX0v, hX1v, hXmv]
      simp only [Matrix.add_apply, mkTypeDMatrix_inl_inr, Matrix.zero_apply, zero_add, add_zero, B,
        Matrix.of_apply]
    · change X.1 (.inr a) (.inl b) = (X0 + X1 + Xm).1 (.inr a) (.inl b)
      rw [typeD_add_val, typeD_add_val, hX0v, hX1v, hXmv]
      simp only [Matrix.add_apply, mkTypeDMatrix_inr_inl, Matrix.zero_apply, zero_add, C,
        Matrix.of_apply]
    · change X.1 (.inr a) (.inr b) = (X0 + X1 + Xm).1 (.inr a) (.inr b)
      rw [typeD_add_val, typeD_add_val, hX0v, hX1v, hXmv]
      simp only [Matrix.add_apply, mkTypeDMatrix_inr_inr, Matrix.zero_apply, neg_zero, add_zero, A,
        Matrix.of_apply]
      exact LieAlgebra.Orthogonal.typeD.apply_inr_inr X a b)
  obtain ⟨hp0, hp1, hpm⟩ := gradeProj_three_eq K (dLast l ht) hsum hx0 hx1 hxm
  refine ⟨?_, ?_, ?_⟩
  · rw [hp0, hφ0, hX0v]
  · rw [hp1, hφ1, hX1v]
  · rw [hpm, hφm, hXmv]

private def typeDForkLeftVec {l : ℕ} : Fin l → K :=
  fun k ↦ if k.1 = l - 1 then -(2 : K)⁻¹ else (2 : K)⁻¹

private def typeDForkLeftSign {l : ℕ} : Fin l ⊕ Fin l → ℤ
  | .inl k => if k.1 = l - 1 then -1 else 1
  | .inr k => if k.1 = l - 1 then 1 else -1

private lemma typeDForkLeftDeriv_e [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (j : Fin (DynkinType.D l).rank) :
    typeDDiagDeriv K (typeDForkLeftVec K (l := l))
        (typeDLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis ht).e j)) =
      (if j = dPenult l ht then (1 : K) else 0) •
        typeDLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis ht).e j) := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  rw [typeDLieEquiv_e]
  by_cases hj : j.1 + 1 < l
  · rw [typeDDiagDeriv_rootGenerator_chain K hl _ hj]
    congr 1
    have hcn : (TypeDStd.chainNext l j hj).1 = j.1 + 1 := TypeDStd.chainNext_val l j hj
    simp only [typeDForkLeftVec, hcn]
    by_cases hjp : j = dPenult l ht
    · subst hjp
      simp only [↓reduceIte, dPenult, show l - 2 ≠ l - 1 by omega, show l - 2 + 1 = l - 1 by omega]
      field_simp; ring
    · have hne : j.1 ≠ l - 2 := fun h ↦ hjp (Fin.ext h)
      simp only [hjp, ↓reduceIte, show j.1 ≠ l - 1 by omega, show j.1 + 1 ≠ l - 1 by omega,
        sub_self]
  · rw [typeDDiagDeriv_rootGenerator_fork K hl _ hj]
    congr 1
    have hjp : j ≠ dPenult l ht := fun h ↦ by
      have := congrArg Fin.val h; dsimp [dPenult] at this; omega
    simp only [typeDForkLeftVec, TypeDStd.forkLeft_val, TypeDStd.forkRight_val, hjp, ↓reduceIte,
      show l - 2 ≠ l - 1 by omega, add_neg_cancel]

private lemma typeDForkLeftDeriv_f [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (j : Fin (DynkinType.D l).rank) :
    typeDDiagDeriv K (typeDForkLeftVec K (l := l))
        (typeDLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis ht).f j)) =
      (if j = dPenult l ht then (-1 : K) else 0) •
        typeDLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.D l).lieBasis ht).f j) := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  have he := typeDForkLeftDeriv_e K ht j
  rw [typeDLieEquiv_e] at he
  rw [typeDLieEquiv_f, typeDDiagDeriv_rootGenerator_inr_of_inl K hl _ j _ he]
  congr 1; split_ifs <;> simp

private lemma typeDDiagDeriv_forkLeft_apply {l : ℕ} (X : TypeDMat l K) (a b : Fin l ⊕ Fin l) :
    (typeDDiagDeriv K (typeDForkLeftVec K (l := l)) X).1 a b =
      ((typeDForkLeftSign a - typeDForkLeftSign b : ℤ) : K) * (2 : K)⁻¹ * X.1 a b := by
  rw [typeDDiagDeriv_apply]
  have hval (c : Fin l ⊕ Fin l) :
      typeDDiagonalValue (typeDForkLeftVec K (l := l)) c =
        (typeDForkLeftSign c : K) * (2 : K)⁻¹ := by
    rcases c with k | k
    · simp only [typeDDiagonalValue_inl, typeDForkLeftVec, typeDForkLeftSign]
      split_ifs <;> simp
    · simp only [typeDDiagonalValue_inr, typeDForkLeftVec, typeDForkLeftSign]
      split_ifs <;> simp
  rw [hval a, hval b, Int.cast_sub]; ring

private lemma typeD_threeGrading_penult [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (γ : Fin (DynkinType.D l).numRoots) :
    |rootCoord (.D l) ht γ (dPenult l ht)| ≤ 1 := by
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_ne_zero_deriv_eq_rootCoord K (typeDLieEquiv K l ht)
    (dPenult l ht) (typeDDiagDeriv K (typeDForkLeftVec K (l := l))) (typeDDiagDeriv_lie K _)
    (typeDForkLeftDeriv_e K ht) (typeDForkLeftDeriv_f K ht) γ
  have hnz : ∃ a b, v.1 a b ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (Subtype.ext (Matrix.ext hall))
  obtain ⟨a, b, hab⟩ := hnz
  have hval := congrArg (fun M : TypeDMat l K ↦ M.1 a b) hv_eig
  rw [typeDDiagDeriv_forkLeft_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at hval
  have heqK : (2 : K) * (rootCoord (.D l) ht γ (dPenult l ht) : K) =
      ((typeDForkLeftSign a - typeDForkLeftSign b : ℤ) : K) := by
    have h1 := mul_right_cancel₀ hab hval
    have h2 : (2 : K) * (((typeDForkLeftSign a - typeDForkLeftSign b : ℤ) : K) * (2 : K)⁻¹) =
        ((typeDForkLeftSign a - typeDForkLeftSign b : ℤ) : K) := by field_simp
    linear_combination -h2 - 2 * h1
  have heqZ : 2 * rootCoord (.D l) ht γ (dPenult l ht) =
      typeDForkLeftSign a - typeDForkLeftSign b := by exact_mod_cast heqK
  have hba (c : Fin l ⊕ Fin l) : |typeDForkLeftSign c| = 1 := by
    rcases c with k | k <;> simp only [typeDForkLeftSign] <;> split_ifs <;> norm_num
  have ha := hba a; have hb := hba b
  rw [abs_le]
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp ha with ha1 | ha1 <;>
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hb with hb1 | hb1 <;> omega

private def typeDForkLeftFilter {l : ℕ} (k : ℤ) (X : TypeDMat l K) : TypeDMat l K :=
  mkTypeD K
    (Matrix.of fun a b ↦ if typeDForkLeftSign (.inl a) - typeDForkLeftSign (.inl b) = 2 * k
      then X.1 (.inl a) (.inl b) else 0)
    (Matrix.of fun a b ↦ if typeDForkLeftSign (.inl a) - typeDForkLeftSign (.inr b) = 2 * k
      then X.1 (.inl a) (.inr b) else 0)
    (Matrix.of fun a b ↦ if typeDForkLeftSign (.inr a) - typeDForkLeftSign (.inl b) = 2 * k
      then X.1 (.inr a) (.inl b) else 0)
    (fun a b ↦ by
      simp only [Matrix.of_apply, typeDForkLeftSign]
      split_ifs <;> first
        | exact LieAlgebra.Orthogonal.typeD.apply_inl_inr X a b
        | (exfalso; omega) | simp only [neg_zero])
    (fun a b ↦ by
      simp only [Matrix.of_apply, typeDForkLeftSign]
      split_ifs <;> first
        | exact LieAlgebra.Orthogonal.typeD.apply_inr_inl X a b
        | (exfalso; omega) | simp only [neg_zero])

private lemma typeDForkLeftFilter_apply {l : ℕ} (k : ℤ) (X : TypeDMat l K)
    (a b : Fin l ⊕ Fin l) :
    (typeDForkLeftFilter K k X).1 a b =
      if typeDForkLeftSign a - typeDForkLeftSign b = 2 * k then X.1 a b else 0 := by
  rcases a with a | a <;> rcases b with b | b
  · simp only [typeDForkLeftFilter, mkTypeD_val, mkTypeDMatrix_inl_inl, Matrix.of_apply]
  · simp only [typeDForkLeftFilter, mkTypeD_val, mkTypeDMatrix_inl_inr, Matrix.of_apply]
  · simp only [typeDForkLeftFilter, mkTypeD_val, mkTypeDMatrix_inr_inl, Matrix.of_apply]
  · simp only [typeDForkLeftFilter, mkTypeD_val, mkTypeDMatrix_inr_inr, Matrix.of_apply,
      typeDForkLeftSign]
    have hskew := LieAlgebra.Orthogonal.typeD.apply_inr_inr X a b
    split_ifs <;> first | exact hskew.symm | (exfalso; omega) | simp only [neg_zero]

private lemma typeDForkLeftFilter_mem_grade [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (k : ℤ) (X : TypeDMat l K) :
    (typeDLieEquiv K l ht).symm (typeDForkLeftFilter K k X) ∈
      gradeSubmodule (.D l) ht (dPenult l ht) k K := by
  rw [mem_gradeSubmodule_iff_deriv K (typeDLieEquiv K l ht) (dPenult l ht)
    (typeDDiagDeriv K (typeDForkLeftVec K (l := l))) (typeDDiagDeriv_lie K _)
    (typeDForkLeftDeriv_e K ht) (typeDForkLeftDeriv_f K ht), LieEquiv.apply_symm_apply]
  apply Subtype.ext; ext a b
  rw [typeDDiagDeriv_forkLeft_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul,
    typeDForkLeftFilter_apply]
  split_ifs with h
  · rw [h, Int.cast_mul, Int.cast_ofNat]; field_simp
  · simp

private lemma typeD_penult_gradeProj_one_val [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (x : K ⊗[ℚ] (DynkinType.D l).lieAlgebra ht) :
    typeDLieEquiv K l ht (gradeProj (.D l) ht (dPenult l ht) 1 K x).1 =
      typeDForkLeftFilter K 1 (typeDLieEquiv K l ht x) := by
  let φ := typeDLieEquiv K l ht
  let X := φ x
  let X0 := typeDForkLeftFilter K 0 X
  let X1 := typeDForkLeftFilter K 1 X
  let Xm := typeDForkLeftFilter K (-1) X
  let x0 := φ.symm X0
  let x1 := φ.symm X1
  let xm := φ.symm Xm
  have hsum : x = x0 + x1 + xm := EquivLike.injective φ (by
    change typeDLieEquiv K l ht x = typeDLieEquiv K l ht (x0 + x1 + xm)
    rw [typeDLieEquiv_map_add3 K ht x0 x1 xm,
      show typeDLieEquiv K l ht x0 = X0 from φ.apply_symm_apply X0,
      show typeDLieEquiv K l ht x1 = X1 from φ.apply_symm_apply X1,
      show typeDLieEquiv K l ht xm = Xm from φ.apply_symm_apply Xm]
    apply Subtype.ext; ext a b
    rw [typeD_add_val, typeD_add_val, Matrix.add_apply, Matrix.add_apply,
      typeDForkLeftFilter_apply, typeDForkLeftFilter_apply, typeDForkLeftFilter_apply]
    have hsign (c : Fin l ⊕ Fin l) : typeDForkLeftSign c = 1 ∨ typeDForkLeftSign c = -1 := by
      rcases c with k | k <;> simp only [typeDForkLeftSign] <;> split_ifs <;> simp
    rcases hsign a with ha | ha <;> rcases hsign b with hb | hb <;> simp [ha, hb, X, φ])
  have hp1 : gradeProj (.D l) ht (dPenult l ht) 1 K x =
      ⟨x1, typeDForkLeftFilter_mem_grade K ht 1 X⟩ := by
    rw [hsum, map_add, map_add,
      gradeProj_apply_mem_ne K (dPenult l ht) (by decide : (0 : ℤ) ≠ 1)
        (typeDForkLeftFilter_mem_grade K ht 0 X),
      gradeProj_apply_mem K (dPenult l ht) 1 ⟨x1, typeDForkLeftFilter_mem_grade K ht 1 X⟩,
      gradeProj_apply_mem_ne K (dPenult l ht) (by decide : (-1 : ℤ) ≠ 1)
        (typeDForkLeftFilter_mem_grade K ht (-1) X),
      zero_add, add_zero]
  rw [hp1]; exact φ.apply_symm_apply X1

private lemma gradeProj_eq_zero_iff_ne [CharZero K] {t : DynkinType} {ht : t.Valid}
    (i : Fin t.rank) {k : ℤ} (hk : k ≠ 0) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    gradeProj t ht i k K x = 0 ↔
      ∀ γ : Fin t.numRoots, rootCoord t ht γ i = k →
        ((chevalleyLieBasis t ht).baseChange K).repr x (.inr γ) = 0 := by
  let b := (chevalleyLieBasis t ht).baseChange K
  constructor
  · intro h γ hγ
    have h0 := congrArg (fun z : gradeSubmodule t ht i k K ↦ b.repr z.1 (.inr γ)) h
    rw [gradeProj_repr_apply, ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply] at h0
    have hp : gradePred t ht i k (.inr γ) := (gradePred_inr t ht i k γ).mpr hγ
    simpa only [hp, ↓reduceIte] using h0
  · intro hall
    apply Subtype.ext; apply b.repr.injective; ext idx
    rw [gradeProj_repr_apply, ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply]
    cases idx with
    | inl j =>
      have hp : ¬ gradePred t ht i k (.inl j) := by
        rw [gradePred_inl]; exact hk
      simp only [hp, ↓reduceIte]
    | inr γ =>
      by_cases hp : gradePred t ht i k (.inr γ)
      · simp only [hp, ↓reduceIte]
        exact hall γ ((gradePred_inr t ht i k γ).mp hp)
      · simp only [hp, ↓reduceIte]

/-- Exact block characterization of $\mathfrak{q}_{l-1} = \mathfrak{p}_{l-1} \cap
\mathrm{Ad}(w_0)(\mathfrak{p}_{l-1})$ inside $\mathfrak{so}_{2l}(K)$ for odd $l \ge 5$:
$C = 0$, the last column of $A$ vanishes above row $l - 1$, and the leading $(l-1) \times (l-1)$
block of $B$ vanishes. -/
theorem typeD_last_mem_parabolicIntersectOpp_odd_iff [IsAlgClosed K] [CharZero K] {l : ℕ}
    (ht : (DynkinType.D l).Valid) (hodd : Odd l) (D : DynkinType.ChevalleyDatum (.D l) ht)
    (x : K ⊗[ℚ] (DynkinType.D l).lieAlgebra ht) :
    x ∈ parabolicIntersectOpp D K
        ({⟨l - 1, by have := DynkinType.valid_D.mp ht; simp; omega⟩}ᶜ) ↔
      (∀ a b, (typeDLieEquiv K l ht x).1 (.inr a) (.inl b) = 0) ∧
      (∀ a : Fin l, a.1 < l - 1 →
        (typeDLieEquiv K l ht x).1 (.inl a) (.inl ⟨l - 1, by
          have := DynkinType.valid_D.mp ht; omega⟩) = 0) ∧
      (∀ a b : Fin l, a.1 < l - 1 → b.1 < l - 1 →
        (typeDLieEquiv K l ht x).1 (.inl a) (.inr b) = 0) := by
  have hl : 4 ≤ l := DynkinType.valid_D.mp ht
  have h3r : ∀ γ, |rootCoord (.D l) ht γ (dLast l ht)| ≤ 1 := typeD_threeGrading_last K ht
  have h3l := typeD_threeGrading_penult K ht
  have hopp : ∀ γ, rootCoord (.D l) ht (longestRootPerm (.D l) ht γ) (dLast l ht) =
      -rootCoord (.D l) ht γ (dPenult l ht) := typeD_hopp_last_of_odd ht hodd
  have hiff : x ∈ parabolicIntersectOpp D K ({dLast l ht}ᶜ) ↔
      gradeProj (.D l) ht (dLast l ht) (-1) K x = 0 ∧
      gradeProj (.D l) ht (dPenult l ht) 1 K x = 0 := by
    rw [mem_parabolicIntersectOpp_iff_of_opp K D hopp,
      gradeProj_eq_zero_iff_ne K (dLast l ht) (by decide : (-1 : ℤ) ≠ 0),
      gradeProj_eq_zero_iff_ne K (dPenult l ht) (by decide : (1 : ℤ) ≠ 0)]
    constructor
    · intro h
      exact ⟨fun γ hγ ↦ h γ (Or.inl (by omega)), fun γ hγ ↦ h γ (Or.inr (by omega))⟩
    · rintro ⟨h1, h2⟩ γ (hneg | hpos)
      · have hle := h3r γ; rw [abs_le] at hle; exact h1 γ (by omega)
      · have hle := h3l γ; rw [abs_le] at hle; exact h2 γ (by omega)
  change x ∈ parabolicIntersectOpp D K ({dLast l ht}ᶜ) ↔ _
  rw [hiff]
  have hlast_iff : gradeProj (.D l) ht (dLast l ht) (-1) K x = 0 ↔
      ∀ a b, (typeDLieEquiv K l ht x).1 (.inr a) (.inl b) = 0 := by
    have hblk : (typeDLieEquiv K l ht (gradeProj (.D l) ht (dLast l ht) (-1) K x).1).1 =
        mkTypeDMatrix K 0 0 (Matrix.of fun a b ↦ (typeDLieEquiv K l ht x).1 (.inr a) (.inl b)) :=
      (typeD_last_gradeProj_blocks K ht x).2.2
    constructor
    · intro h0 a b
      have hval := congrArg (fun M : Matrix (Fin l ⊕ Fin l) (Fin l ⊕ Fin l) K ↦
        M (.inr a) (.inl b)) hblk
      rw [h0, ZeroMemClass.coe_zero, map_zero, ZeroMemClass.coe_zero, Matrix.zero_apply,
        mkTypeDMatrix_inr_inl, Matrix.of_apply] at hval
      exact hval.symm
    · intro hC
      apply Subtype.ext; apply EquivLike.injective (typeDLieEquiv K l ht)
      apply Subtype.ext; rw [hblk, ZeroMemClass.coe_zero, map_zero, ZeroMemClass.coe_zero]
      ext (a | a) (b | b) <;> simp [hC]
  have hpen_iff : gradeProj (.D l) ht (dPenult l ht) 1 K x = 0 ↔
      (∀ a : Fin l, a.1 < l - 1 →
        (typeDLieEquiv K l ht x).1 (.inl a) (.inl ⟨l - 1, by omega⟩) = 0) ∧
      (∀ a b : Fin l, a.1 < l - 1 → b.1 < l - 1 →
        (typeDLieEquiv K l ht x).1 (.inl a) (.inr b) = 0) := by
    have hblk := typeD_penult_gradeProj_one_val K ht x
    constructor
    · intro h0
      have hflt : typeDForkLeftFilter K 1 (typeDLieEquiv K l ht x) = 0 := by
        rw [← hblk, h0, ZeroMemClass.coe_zero, map_zero]
      refine ⟨fun a ha ↦ ?_, fun a b ha hb ↦ ?_⟩
      · have hval := congrArg (fun M : TypeDMat l K ↦
          M.1 (.inl a) (.inl ⟨l - 1, by omega⟩)) hflt
        rw [typeDForkLeftFilter_apply] at hval
        simp only [typeDForkLeftSign, show a.1 ≠ l - 1 by omega, ↓reduceIte,
          ZeroMemClass.coe_zero, Matrix.zero_apply] at hval
        simpa using hval
      · have hval := congrArg (fun M : TypeDMat l K ↦ M.1 (.inl a) (.inr b)) hflt
        rw [typeDForkLeftFilter_apply] at hval
        simp only [typeDForkLeftSign, show a.1 ≠ l - 1 by omega, show b.1 ≠ l - 1 by omega,
          ↓reduceIte, ZeroMemClass.coe_zero, Matrix.zero_apply] at hval
        simpa using hval
    · rintro ⟨hA, hB⟩
      apply Subtype.ext; apply EquivLike.injective (typeDLieEquiv K l ht)
      rw [hblk, ZeroMemClass.coe_zero, map_zero]
      apply Subtype.ext; ext (a | a) (b | b) <;>
        rw [typeDForkLeftFilter_apply, ZeroMemClass.coe_zero, Matrix.zero_apply] <;>
        simp only [typeDForkLeftSign]
      · by_cases ha : a.1 = l - 1 <;> by_cases hb : b.1 = l - 1 <;>
          simp only [ha, hb, ↓reduceIte]
        · simp
        · simp
        · simp only [show (1 : ℤ) - -1 = 2 * 1 by decide, ↓reduceIte]
          have hb' : b = ⟨l - 1, by omega⟩ := Fin.ext hb
          rw [hb']; exact hA a (by have := a.2; omega)
        · simp
      · by_cases ha : a.1 = l - 1 <;> by_cases hb : b.1 = l - 1 <;>
          simp only [ha, hb, ↓reduceIte]
        · simp
        · simp
        · simp
        · simp only [show (1 : ℤ) - -1 = 2 * 1 by decide, ↓reduceIte]
          exact hB a b (by have := a.2; omega) (by have := b.2; omega)
      · by_cases ha : a.1 = l - 1 <;> by_cases hb : b.1 = l - 1 <;>
          simp only [ha, hb, ↓reduceIte]
        · simp only [show (1 : ℤ) - -1 = 2 * 1 by decide, ↓reduceIte]
          have hkeq : b = a := Fin.ext (by omega)
          have hskew := LieAlgebra.Orthogonal.typeD.apply_inr_inl (typeDLieEquiv K l ht x) a b
          rw [hkeq] at hskew ⊢
          have h2z : (2 : K) * (typeDLieEquiv K l ht x).1 (.inr a) (.inl a) = 0 := by
            linear_combination hskew
          exact (mul_eq_zero.mp h2z).resolve_left two_ne_zero
        · simp
        · simp
        · simp
      · by_cases ha : a.1 = l - 1 <;> by_cases hb : b.1 = l - 1 <;>
          simp only [ha, hb, ↓reduceIte]
        · simp
        · simp only [show (1 : ℤ) - -1 = 2 * 1 by decide, ↓reduceIte]
          have ha' : a = ⟨l - 1, by omega⟩ := Fin.ext ha
          rw [ha', LieAlgebra.Orthogonal.typeD.apply_inr_inr, hA b (by have := b.2; omega),
            neg_zero]
        · simp
        · simp
  rw [hlast_iff, hpen_iff]

end SpinorGrading

end TauCeti.PopovProof
