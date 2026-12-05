/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovPencil
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTable
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovSkew
import TauCeti.Algebra.Lie.Orthogonal.TypeB.Serre.Relations
import TauCeti.LinearAlgebra.Matrix.Cartan.Classical

/-!
# Type $B_l$ Maximal-Parabolic Generic Multi-Transitivity Classification

This module classifies generic $n$-transitivity of a Chevalley group of type $B_l$ ($l \ge 2$) on
maximal-parabolic flag varieties $G_D(K) / P_{\{i\}^c}(K)$ over an algebraically closed field $K$
of characteristic zero, for 0-indexed `i : Fin (DynkinType.B l).rank` (Bourbaki node $p = i + 1$):
`IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔`
`n ≤ 2 ∨ (DynkinType.B l).InPopovMaximalParabolicTable n (i.1 + 1)`.

The proof splits into four self-contained parts:
1. **Diagram symmetry & Serre realization**: `diagramSymmetry_B_eq_id` gives $p^* = p$. Via
   `isSerreSystem_typeBSimpleRootGenerator` and a coordinate basis of `typeB (Fin l) K` (dim
   $2l^2 + l$), we identify $K \otimes_{\mathbb{Q}} \mathfrak{g}(B_l) \cong \mathfrak{so}_{2l+1}(K)$
   with diagonal grading $\mathrm{ad}(H_p)$ (5-grading for all $p$, 3-grading for $p = 1$).
2. **Endpoint $p = 1$ (quadric $Q^{2l-1}$)**: 3-grading Levi surjectivity at
   `typeBShortNegativeRootGenerator 0` yields $n = 3$, and
   `not_isGenericallyTransitiveOnFlag_four_of_threeGrading_injective` rules out $n \ge 4$.
3. **Spinor endpoint $p = l$**: 5-grading Levi surjectivity
   (`isGenericallyTransitiveOnFlag_of_fiveGrading_levi_surjective`) with explicit right inverses
   yields $n = 3$, and `dim_bound_of_isGenericallyTransitiveOnFlag` rules out $n \ge 4$ since
   $4 \cdot \frac{l(l+1)}{2} = 2l^2 + 2l > 2l^2 + l$.
4. **Interior nodes $2 \le p \le l - 1$**: $P = \det(W + V V')$ and $Q = \det(W + 2 V V')$ are
   Levi semi-invariants of identical character on $\mathfrak{u}_p^-$, separated by integer
   monomial-matrix witnesses (`skewEven_witness_dets` and `skewOdd_witness_dets`).

## Main declarations

- `TauCeti.PopovProof.popov_typeB_iff`: classification of generic $n$-transitivity for type $B_l$.
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic
open scoped TensorProduct _root_.Matrix

/-! ### Section 1: `typeB` Carrier, Dimension, Serre Identification, and Master Key Grading -/

private abbrev StrictPair (l : ℕ) := {p : Fin l × Fin l // p.1 < p.2}

private abbrev TypeBMat (l : ℕ) (K : Type u) [Field K] :=
  LieAlgebra.Orthogonal.typeB (Fin l) K

section TypeBCarrier

variable (K : Type u) [Field K]

private abbrev bZero (m : ℕ) : Fin (DynkinType.B (m + 1)).rank := ⟨0, by simp⟩

private abbrev bLast (m : ℕ) : Fin (DynkinType.B (m + 1)).rank := ⟨m, by simp⟩

private lemma typeB_hself {l : ℕ} (ht : (DynkinType.B l).Valid)
    (i : Fin (DynkinType.B l).rank) (γ : Fin (DynkinType.B l).numRoots) :
    rootCoord (.B l) ht (longestRootPerm (.B l) ht γ) i = -rootCoord (.B l) ht γ i := by
  have hl : 2 ≤ l := DynkinType.valid_B.mp ht
  exact rootCoord_longestRootPerm_self_of_forall_diagramSymmetry (.B l) ht
    (fun σ hσ ↦ by rw [diagramSymmetry_B_eq_id hl σ hσ]; rfl) γ

private def mkTypeBMatrix {l : ℕ} (u v : Fin l → K)
    (M U W : Matrix (Fin l) (Fin l) K) :
    Matrix (Unit ⊕ Fin l ⊕ Fin l) (Unit ⊕ Fin l ⊕ Fin l) K
  | .inl (), .inl () => 0
  | .inl (), .inr (.inl j) => u j
  | .inl (), .inr (.inr j) => v j
  | .inr (.inl i), .inl () => -(2 * v i)
  | .inr (.inr i), .inl () => -(2 * u i)
  | .inr (.inl i), .inr (.inl j) => M i j
  | .inr (.inl i), .inr (.inr j) => U i j
  | .inr (.inr i), .inr (.inl j) => W i j
  | .inr (.inr i), .inr (.inr j) => -M j i

private lemma mkTypeBMatrix_mem {l : ℕ} (u v : Fin l → K)
    (M U W : Matrix (Fin l) (Fin l) K)
    (hU : ∀ a b, U a b = -U b a) (hW : ∀ a b, W a b = -W b a) :
    mkTypeBMatrix K u v M U W ∈ TypeBMat l K := by
  rw [TypeBMat, LieAlgebra.Orthogonal.typeB, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  ext (a | (a | a)) (b | (b | b)) <;>
    simp only [mkTypeBMatrix, LieAlgebra.Orthogonal.JB, LieAlgebra.Orthogonal.JD,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_sum_type, Fintype.sum_unique, mul_zero, zero_mul, add_zero, zero_add,
      Finset.sum_const_zero, mul_ite, ite_mul, mul_one, one_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_zero] <;>
    first | exact hW _ _ | exact hU _ _ | ring

private def mkTypeB {l : ℕ} (u v : Fin l → K)
    (M U W : Matrix (Fin l) (Fin l) K)
    (hU : ∀ a b, U a b = -U b a) (hW : ∀ a b, W a b = -W b a) : TypeBMat l K :=
  ⟨mkTypeBMatrix K u v M U W, mkTypeBMatrix_mem K u v M U W hU hW⟩

private lemma typeB_eq_mkTypeBMatrix [CharZero K] {l : ℕ} (A : TypeBMat l K) :
    A.1 = mkTypeBMatrix K
      (fun j ↦ A.1 (.inl ()) (.inr (.inl j)))
      (fun j ↦ A.1 (.inl ()) (.inr (.inr j)))
      (fun a b ↦ A.1 (.inr (.inl a)) (.inr (.inl b)))
      (fun a b ↦ A.1 (.inr (.inl a)) (.inr (.inr b)))
      (fun a b ↦ A.1 (.inr (.inr a)) (.inr (.inl b))) := by
  ext (a | (a | a)) (b | (b | b))
  · exact LieAlgebra.Orthogonal.typeB.apply_inl_inl A (isRegular_iff_ne_zero.mpr two_ne_zero) ()
  · rfl
  · rfl
  · exact LieAlgebra.Orthogonal.typeB.apply_inr_inl_inl A a ()
  · rfl
  · rfl
  · exact LieAlgebra.Orthogonal.typeB.apply_inr_inr_inl A a ()
  · rfl
  · exact LieAlgebra.Orthogonal.typeB.apply_inr_inr_inr_inr A a b

private def typeBCoordEquiv [CharZero K] (l : ℕ) :
    TypeBMat l K ≃ₗ[K]
      (Fin l → K) × (Fin l → K) × Matrix (Fin l) (Fin l) K ×
        (StrictPair l → K) × (StrictPair l → K) where
  toFun A :=
    (fun j ↦ A.1 (.inl ()) (.inr (.inl j)),
     fun j ↦ A.1 (.inl ()) (.inr (.inr j)),
     Matrix.of fun a b ↦ A.1 (.inr (.inl a)) (.inr (.inl b)),
     fun p ↦ A.1 (.inr (.inl p.1.1)) (.inr (.inr p.1.2)),
     fun p ↦ A.1 (.inr (.inr p.1.1)) (.inr (.inl p.1.2)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := mkTypeB K t.1 t.2.1 t.2.2.1
    (skewOfStrict K t.2.2.2.1) (skewOfStrict K t.2.2.2.2)
    (skewOfStrict_skew K _) (skewOfStrict_skew K _)
  left_inv A := by
    apply Subtype.ext
    change mkTypeBMatrix K _ _ _ _ _ = A.1
    rw [skewOfStrict_of_skew K (fun a b ↦ A.1 (.inr (.inl a)) (.inr (.inr b)))
        (LieAlgebra.Orthogonal.typeB.apply_inr_inl_inr_inr A),
      skewOfStrict_of_skew K (fun a b ↦ A.1 (.inr (.inr a)) (.inr (.inl b)))
        (LieAlgebra.Orthogonal.typeB.apply_inr_inr_inr_inl A)]
    exact (typeB_eq_mkTypeBMatrix K A).symm
  right_inv t := by
    rcases t with ⟨u, v, M, U, W⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
    · funext ⟨⟨a, b⟩, hab⟩
      simp [mkTypeB, mkTypeBMatrix, skewOfStrict_apply_lt K _ hab]
    · funext ⟨⟨a, b⟩, hab⟩
      simp [mkTypeB, mkTypeBMatrix, skewOfStrict_apply_lt K _ hab]

private lemma finrank_typeB_eq [CharZero K] (l : ℕ) :
    Module.finrank K (TypeBMat l K) =
      (DynkinType.B l).rank + (DynkinType.B l).numRoots := by
  rw [(typeBCoordEquiv K l).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_prod, Module.finrank_pi,
    Module.finrank_matrix, Module.finrank_self, Module.finrank_pi,
    Fintype.card_fin, DynkinType.rank_B, DynkinType.numRoots_B]
  have hsp := two_mul_card_strictPair l
  nlinarith

private lemma isSerreSystem_typeB (m : ℕ) :
    IsSerreSystem K (DynkinType.B (m + 1)).cartanMatrixᵀ
      (typeBSimpleCorootGenerator (K := K) (n := m))
      (typeBSimpleRootGenerator (K := K) (n := m))
      (typeBSimpleNegativeRootGenerator (K := K) (n := m)) := by
  have hcm : (DynkinType.B (m + 1)).cartanMatrixᵀ = (CartanMatrix.B (m + 1))ᵀ := by
    rw [DynkinType.cartanMatrix_B]; rfl
  rw [hcm]
  exact isSerreSystem_typeBSimpleRootGenerator

private lemma typeBSimpleRootGenerator_zero_ne_zero (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid) :
    typeBSimpleRootGenerator (K := K) (n := m) ⟨0, (DynkinType.B (m + 1)).rank_pos ht⟩ ≠ 0 := by
  have hm : 1 ≤ m := by have := DynkinType.valid_B.mp ht; omega
  let r0 : Fin m := ⟨0, by omega⟩
  have h0 : (⟨0, (DynkinType.B (m + 1)).rank_pos ht⟩ : Fin (m + 1)) = r0.castSucc := rfl
  intro h
  rw [h0, typeBSimpleRootGenerator_castSucc] at h
  have hval := congrArg
    (fun M : TypeBMat (m + 1) K ↦ M.1 (.inr (.inl r0.castSucc)) (.inr (.inl r0.succ))) h
  rw [coe_typeBDifferenceRootGenerator, typeBDifferenceRootMatrix_def] at hval
  simp at hval

private noncomputable def typeBLieEquiv [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid) :
    (K ⊗[ℚ] (DynkinType.B (m + 1)).lieAlgebra ht) ≃ₗ⁅K⁆ TypeBMat (m + 1) K :=
  lieEquivBaseChangeOfIsSerreSystem K (isSerreSystem_typeB K m)
    (typeBSimpleRootGenerator_zero_ne_zero K m ht) (finrank_typeB_eq K (m + 1))

private lemma typeBLieEquiv_e [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid) (j : Fin (DynkinType.B (m + 1)).rank) :
    typeBLieEquiv K m ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.B (m + 1)).lieBasis ht).e j) =
      typeBSimpleRootGenerator (K := K) j :=
  lieEquivBaseChangeOfIsSerreSystem_e K (isSerreSystem_typeB K m)
    (typeBSimpleRootGenerator_zero_ne_zero K m ht) (finrank_typeB_eq K (m + 1)) j

private lemma typeBLieEquiv_f [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid) (j : Fin (DynkinType.B (m + 1)).rank) :
    typeBLieEquiv K m ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.B (m + 1)).lieBasis ht).f j) =
      typeBSimpleNegativeRootGenerator (K := K) j :=
  lieEquivBaseChangeOfIsSerreSystem_f K (isSerreSystem_typeB K m)
    (typeBSimpleRootGenerator_zero_ne_zero K m ht) (finrank_typeB_eq K (m + 1)) j

private def typeBWeight {l : ℕ} (p : ℕ) : Unit ⊕ Fin l ⊕ Fin l → ℤ
  | .inl () => 0
  | .inr (.inl k) => if k.1 < p then 1 else 0
  | .inr (.inr k) => if k.1 < p then -1 else 0

private def typeBDiagVec {l : ℕ} (p : ℕ) : Fin l → K :=
  fun k ↦ if k.1 < p then 1 else 0

private lemma typeBDiagonalValue_eq_weight {l : ℕ} (p : ℕ) (a : Unit ⊕ Fin l ⊕ Fin l) :
    typeBDiagonalValue (typeBDiagVec K p) a = (typeBWeight p a : K) := by
  rcases a with ⟨⟩ | (k | k)
  · simp [typeBDiagonalValue_inl, typeBWeight]
  · simp only [typeBDiagonalValue_inr_inl, typeBDiagVec, typeBWeight]
    split_ifs <;> simp
  · simp only [typeBDiagonalValue_inr_inr, typeBDiagVec, typeBWeight]
    split_ifs <;> simp

private def typeBGradeElem {l : ℕ} (p : ℕ) : TypeBMat l K :=
  ⟨typeBDiagonalMatrix (typeBDiagVec K p), typeBDiagonalMatrix_mem_typeB _⟩

private def typeBGradeDeriv {l : ℕ} (p : ℕ) : TypeBMat l K →ₗ[K] TypeBMat l K :=
  LieAlgebra.ad K (TypeBMat l K) (typeBGradeElem K p)

private lemma typeBGradeDeriv_lie {l : ℕ} (p : ℕ) (X Y : TypeBMat l K) :
    typeBGradeDeriv K p ⁅X, Y⁆ =
      ⁅typeBGradeDeriv K p X, Y⁆ + ⁅X, typeBGradeDeriv K p Y⁆ := by
  simp only [typeBGradeDeriv, LieAlgebra.ad_apply, lie_lie]
  abel

private lemma typeBGradeDeriv_apply {l : ℕ} (p : ℕ) (X : TypeBMat l K)
    (a b : Unit ⊕ Fin l ⊕ Fin l) :
    (typeBGradeDeriv K p X).1 a b =
      ((typeBWeight p a - typeBWeight p b : ℤ) : K) * X.1 a b := by
  have hmul : (typeBGradeDeriv K p X).1 =
      (typeBGradeElem K p).1 * X.1 - X.1 * (typeBGradeElem K p).1 := rfl
  rw [hmul, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : (∑ c, typeBDiagonalMatrix (typeBDiagVec K p) a c * X.1 c b) =
      (typeBWeight p a : K) * X.1 a b := by
    rw [Finset.sum_eq_single a]
    · simp only [typeBDiagonalMatrix_apply, ↓reduceIte, typeBDiagonalValue_eq_weight]
    · intro c _ hca; simp only [typeBDiagonalMatrix_apply, hca.symm, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ c, X.1 a c * typeBDiagonalMatrix (typeBDiagVec K p) c b) =
      X.1 a b * (typeBWeight p b : K) := by
    rw [Finset.sum_eq_single b]
    · simp only [typeBDiagonalMatrix_apply, ↓reduceIte, typeBDiagonalValue_eq_weight]
    · intro c _ hcb; simp only [typeBDiagonalMatrix_apply, hcb, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  change (∑ c, typeBDiagonalMatrix (typeBDiagVec K p) a c * X.1 c b) -
      (∑ c, X.1 a c * typeBDiagonalMatrix (typeBDiagVec K p) c b) = _
  rw [h1, h2, Int.cast_sub]
  ring

private lemma typeBGradeDeriv_e_img [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid) (i j : Fin (DynkinType.B (m + 1)).rank) :
    typeBGradeDeriv K (i.1 + 1)
        (typeBLieEquiv K m ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.B (m + 1)).lieBasis ht).e j)) =
      (if j = i then (1 : K) else 0) •
        typeBLieEquiv K m ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.B (m + 1)).lieBasis ht).e j) := by
  rw [typeBLieEquiv_e]
  refine Fin.lastCases ?_ (fun r ↦ ?_) j
  · simp only [typeBSimpleRootGenerator_last, typeBGradeDeriv, LieAlgebra.ad_apply,
      typeBGradeElem, typeBDiagonalMatrix_lie_shortRootGenerator, typeBDiagVec, Fin.val_last]
    congr 1
    by_cases hi : Fin.last m = i
    · subst hi; simp
    · have hlt : i.1 < m :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h ↦ hi (Fin.ext h.symm))
      simp [hi, show ¬ m < i.1 + 1 by omega]
  · simp only [typeBSimpleRootGenerator_castSucc, typeBGradeDeriv, LieAlgebra.ad_apply,
      typeBGradeElem, typeBDiagonalMatrix_lie_differenceRootGenerator, typeBDiagVec,
      Fin.val_castSucc, Fin.val_succ]
    congr 1
    by_cases hr : r.castSucc = i
    · subst hr; simp
    · have hne : r.1 ≠ i.1 := fun h ↦ hr (Fin.ext h)
      have hiff : r.1 < i.1 + 1 ↔ r.1 + 1 < i.1 + 1 := by omega
      simp [hr, hiff]

private lemma typeBGradeDeriv_f_img [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid) (i j : Fin (DynkinType.B (m + 1)).rank) :
    typeBGradeDeriv K (i.1 + 1)
        (typeBLieEquiv K m ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.B (m + 1)).lieBasis ht).f j)) =
      (if j = i then (-1 : K) else 0) •
        typeBLieEquiv K m ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.B (m + 1)).lieBasis ht).f j) := by
  rw [typeBLieEquiv_f]
  refine Fin.lastCases ?_ (fun r ↦ ?_) j
  · simp only [typeBSimpleNegativeRootGenerator_last, typeBGradeDeriv, LieAlgebra.ad_apply,
      typeBGradeElem, typeBDiagonalMatrix_lie_shortNegativeRootGenerator, typeBDiagVec,
      Fin.val_last]
    congr 1
    by_cases hi : Fin.last m = i
    · subst hi; simp
    · have hlt : i.1 < m :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h ↦ hi (Fin.ext h.symm))
      simp [hi, show ¬ m < i.1 + 1 by omega]
  · simp only [typeBSimpleNegativeRootGenerator_castSucc, typeBGradeDeriv, LieAlgebra.ad_apply,
      typeBGradeElem, typeBDiagonalMatrix_lie_differenceRootGenerator, typeBDiagVec,
      Fin.val_castSucc, Fin.val_succ]
    congr 1
    by_cases hr : r.castSucc = i
    · subst hr; simp
    · have hne : r.1 ≠ i.1 := fun h ↦ hr (Fin.ext h)
      have hiff : r.1 + 1 < i.1 + 1 ↔ r.1 < i.1 + 1 := by omega
      simp [hr, hiff]

private lemma typeBWeight_abs_le_one {l : ℕ} (p : ℕ) (a : Unit ⊕ Fin l ⊕ Fin l) :
    |typeBWeight p a| ≤ 1 := by
  rcases a with ⟨⟩ | (k | k)
  · simp [typeBWeight]
  · simp only [typeBWeight]; split_ifs <;> norm_num
  · simp only [typeBWeight]; split_ifs <;> norm_num

private lemma typeB_fiveGrading [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid)
    (i : Fin (DynkinType.B (m + 1)).rank) (γ : Fin (DynkinType.B (m + 1)).numRoots) :
    |rootCoord (.B (m + 1)) ht γ i| ≤ 2 := by
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_ne_zero_deriv_eq_rootCoord K (typeBLieEquiv K m ht) i
    (typeBGradeDeriv K (i.1 + 1)) (typeBGradeDeriv_lie K _)
    (typeBGradeDeriv_e_img K m ht i) (typeBGradeDeriv_f_img K m ht i) γ
  have hnz : ∃ a b, v.1 a b ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (Subtype.ext (Matrix.ext hall))
  obtain ⟨a, b, hab⟩ := hnz
  have hval := congrArg (fun M : TypeBMat (m + 1) K ↦ M.1 a b) hv_eig
  rw [typeBGradeDeriv_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at hval
  have heqK : ((typeBWeight (i.1 + 1) a - typeBWeight (i.1 + 1) b : ℤ) : K) =
      (rootCoord (.B (m + 1)) ht γ i : K) := mul_right_cancel₀ hab hval
  have heq : typeBWeight (i.1 + 1) a - typeBWeight (i.1 + 1) b = rootCoord (.B (m + 1)) ht γ i := by
    exact_mod_cast heqK
  have ha := typeBWeight_abs_le_one (i.1 + 1) a
  have hb := typeBWeight_abs_le_one (i.1 + 1) b
  rw [← heq, abs_le]; rw [abs_le] at ha hb; omega

private lemma typeB_threeGrading_zero [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid) (γ : Fin (DynkinType.B (m + 1)).numRoots) :
    |rootCoord (.B (m + 1)) ht γ (bZero m)| ≤ 1 := by
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_ne_zero_deriv_eq_rootCoord K (typeBLieEquiv K m ht) (bZero m)
    (typeBGradeDeriv K 1) (typeBGradeDeriv_lie K 1)
    (typeBGradeDeriv_e_img K m ht (bZero m)) (typeBGradeDeriv_f_img K m ht (bZero m)) γ
  have hnz : ∃ a b, v.1 a b ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (Subtype.ext (Matrix.ext hall))
  obtain ⟨a, b, hab⟩ := hnz
  have hval := congrArg (fun M : TypeBMat (m + 1) K ↦ M.1 a b) hv_eig
  rw [typeBGradeDeriv_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at hval
  have heqK : ((typeBWeight 1 a - typeBWeight 1 b : ℤ) : K) =
      (rootCoord (.B (m + 1)) ht γ (bZero m) : K) := mul_right_cancel₀ hab hval
  have heq : typeBWeight 1 a - typeBWeight 1 b = rootCoord (.B (m + 1)) ht γ (bZero m) := by
    exact_mod_cast heqK
  have hnot2 : |typeBWeight 1 a - typeBWeight 1 b| ≤ 1 := by
    by_contra hgt
    rw [abs_le] at hgt
    rcases a with ⟨⟩ | (ka | ka) <;> rcases b with ⟨⟩ | (kb | kb) <;>
      simp only [typeBWeight] at hgt
    all_goals try split_ifs at hgt
    all_goals try omega
    · have ha0 : ka = 0 := Fin.ext (by change ka.1 = 0; omega)
      have hb0 : kb = 0 := Fin.ext (by change kb.1 = 0; omega)
      subst ha0; subst hb0
      have hskew := LieAlgebra.Orthogonal.typeB.apply_inr_inl_inr_inr v 0 0
      have h2z : (2 : K) * v.1 (.inr (.inl 0)) (.inr (.inr 0)) = 0 := by linear_combination hskew
      exact hab ((mul_eq_zero.mp h2z).resolve_left two_ne_zero)
    · have ha0 : ka = 0 := Fin.ext (by change ka.1 = 0; omega)
      have hb0 : kb = 0 := Fin.ext (by change kb.1 = 0; omega)
      subst ha0; subst hb0
      have hskew := LieAlgebra.Orthogonal.typeB.apply_inr_inr_inr_inl v 0 0
      have h2z : (2 : K) * v.1 (.inr (.inr 0)) (.inr (.inl 0)) = 0 := by linear_combination hskew
      exact hab ((mul_eq_zero.mp h2z).resolve_left two_ne_zero)
  rwa [← heq]

private lemma typeB_mem_gradeSubmodule_iff [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid)
    (i : Fin (DynkinType.B (m + 1)).rank) (k : ℤ)
    (x : K ⊗[ℚ] (DynkinType.B (m + 1)).lieAlgebra ht) :
    x ∈ gradeSubmodule (.B (m + 1)) ht i k K ↔
      ∀ a b, typeBWeight (i.1 + 1) a - typeBWeight (i.1 + 1) b ≠ k →
        (typeBLieEquiv K m ht x).1 a b = 0 := by
  rw [mem_gradeSubmodule_iff_deriv K (typeBLieEquiv K m ht) i (typeBGradeDeriv K (i.1 + 1))
    (typeBGradeDeriv_lie K _) (typeBGradeDeriv_e_img K m ht i) (typeBGradeDeriv_f_img K m ht i)]
  constructor
  · intro h a b hne
    have hval := congrArg (fun M : TypeBMat (m + 1) K ↦ M.1 a b) h
    rw [typeBGradeDeriv_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at hval
    have hsub : (((typeBWeight (i.1 + 1) a - typeBWeight (i.1 + 1) b : ℤ) : K) - (k : K)) *
        (typeBLieEquiv K m ht x).1 a b = 0 := by linear_combination hval
    have hneK : ((typeBWeight (i.1 + 1) a - typeBWeight (i.1 + 1) b : ℤ) : K) - (k : K) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hne)
    exact (mul_eq_zero.mp hsub).resolve_left hneK
  · intro hall
    apply Subtype.ext; ext a b
    rw [typeBGradeDeriv_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
    by_cases h : typeBWeight (i.1 + 1) a - typeBWeight (i.1 + 1) b = k
    · rw [h]
    · rw [hall a b h, mul_zero, mul_zero]

private lemma typeB_mem_levi_iff [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid)
    (i : Fin (DynkinType.B (m + 1)).rank)
    (x : K ⊗[ℚ] (DynkinType.B (m + 1)).lieAlgebra ht) :
    x ∈ leviSubalgebra (.B (m + 1)) ht i K ↔
      ∀ a b, typeBWeight (i.1 + 1) a ≠ typeBWeight (i.1 + 1) b →
        (typeBLieEquiv K m ht x).1 a b = 0 := by
  rw [mem_leviSubalgebra_iff_mem_gradeSubmodule_zero, typeB_mem_gradeSubmodule_iff]
  exact ⟨fun h a b hne ↦ h a b (sub_ne_zero.mpr hne), fun h a b hne ↦ h a b (sub_ne_zero.mp hne)⟩

private def typeBGradeFilter {l : ℕ} (p : ℕ) (k : ℤ) (X : TypeBMat l K) : TypeBMat l K :=
  mkTypeB K
    (fun j ↦ if typeBWeight (l := l) p (.inl ()) - typeBWeight p (.inr (.inl j)) = k
      then X.1 (.inl ()) (.inr (.inl j)) else 0)
    (fun j ↦ if typeBWeight (l := l) p (.inl ()) - typeBWeight p (.inr (.inr j)) = k
      then X.1 (.inl ()) (.inr (.inr j)) else 0)
    (Matrix.of fun a b ↦ if typeBWeight p (.inr (.inl a)) - typeBWeight p (.inr (.inl b)) = k
      then X.1 (.inr (.inl a)) (.inr (.inl b)) else 0)
    (Matrix.of fun a b ↦ if typeBWeight p (.inr (.inl a)) - typeBWeight p (.inr (.inr b)) = k
      then X.1 (.inr (.inl a)) (.inr (.inr b)) else 0)
    (Matrix.of fun a b ↦ if typeBWeight p (.inr (.inr a)) - typeBWeight p (.inr (.inl b)) = k
      then X.1 (.inr (.inr a)) (.inr (.inl b)) else 0)
    (fun a b ↦ by
      simp only [Matrix.of_apply, typeBWeight]
      split_ifs <;> first
        | exact LieAlgebra.Orthogonal.typeB.apply_inr_inl_inr_inr X a b
        | (exfalso; omega) | simp only [neg_zero])
    (fun a b ↦ by
      simp only [Matrix.of_apply, typeBWeight]
      split_ifs <;> first
        | exact LieAlgebra.Orthogonal.typeB.apply_inr_inr_inr_inl X a b
        | (exfalso; omega) | simp only [neg_zero])

private lemma typeBGradeFilter_apply [CharZero K] {l : ℕ} (p : ℕ) (k : ℤ)
    (X : TypeBMat l K) (a b : Unit ⊕ Fin l ⊕ Fin l) :
    (typeBGradeFilter K p k X).1 a b =
      if typeBWeight p a - typeBWeight p b = k then X.1 a b else 0 := by
  rcases a with ⟨⟨⟩⟩ | (a | a) <;> rcases b with ⟨⟨⟩⟩ | (b | b)
  · have h0 := LieAlgebra.Orthogonal.typeB.apply_inl_inl X
      (isRegular_iff_ne_zero.mpr two_ne_zero) ()
    change (0 : K) = if typeBWeight p (.inl ()) - typeBWeight p (.inl ()) = k
      then X.1 (.inl ()) (.inl ()) else 0
    rw [h0]; simp
  · rfl
  · rfl
  · change -(2 * (if typeBWeight (l := l) p (.inl ()) - typeBWeight p (.inr (.inr a)) = k
        then X.1 (.inl ()) (.inr (.inr a)) else 0)) = _
    rw [LieAlgebra.Orthogonal.typeB.apply_inr_inl_inl X a ()]
    simp only [typeBWeight]
    split_ifs <;> first | (exfalso; omega) | ring
  · rfl
  · rfl
  · change -(2 * (if typeBWeight (l := l) p (.inl ()) - typeBWeight p (.inr (.inl a)) = k
        then X.1 (.inl ()) (.inr (.inl a)) else 0)) = _
    rw [LieAlgebra.Orthogonal.typeB.apply_inr_inr_inl X a ()]
    simp only [typeBWeight]
    split_ifs <;> first | (exfalso; omega) | ring
  · rfl
  · change -(if typeBWeight p (.inr (.inl b)) - typeBWeight p (.inr (.inl a)) = k
        then X.1 (.inr (.inl b)) (.inr (.inl a)) else 0) = _
    rw [LieAlgebra.Orthogonal.typeB.apply_inr_inr_inr_inr X a b]
    simp only [typeBWeight]
    split_ifs <;> first | (exfalso; omega) | ring

private lemma typeB_mem_negUnipotent_iff [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid)
    (i : Fin (DynkinType.B (m + 1)).rank)
    (x : K ⊗[ℚ] (DynkinType.B (m + 1)).lieAlgebra ht) :
    x ∈ negUnipotentSubmodule (.B (m + 1)) ht ({i}ᶜ) K ↔
      ∀ a b, 0 ≤ typeBWeight (i.1 + 1) a - typeBWeight (i.1 + 1) b →
        (typeBLieEquiv K m ht x).1 a b = 0 := by
  let φ := typeBLieEquiv K m ht
  constructor
  · intro hx a b hge
    let b0 := (chevalleyLieBasis (.B (m + 1)) ht).baseChange K
    obtain ⟨hinl, hinr⟩ := (mem_negUnipotentSubmodule_iff K ({i}ᶜ) x).mp hx
    have hmap : φ x = ∑ idx, b0.repr x idx • φ (b0 idx) := by
      conv_lhs => rw [← b0.sum_repr x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun idx _ ↦ map_smul φ _ _
    let ev : TypeBMat (m + 1) K →ₗ[K] K :=
      { toFun := fun M ↦ M.1 a b
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [show (φ x).1 a b = ∑ idx, b0.repr x idx * (φ (b0 idx)).1 a b by
      change ev (φ x) = _
      rw [hmap, map_sum]
      exact Finset.sum_congr rfl fun idx _ ↦ by rw [map_smul]; rfl]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    cases idx with
    | inl j => rw [hinl j, zero_mul]
    | inr γ =>
      by_cases hγ : γ ∈ parabolicRoots (.B (m + 1)) ht ({i}ᶜ)
      · rw [hinr γ hγ, zero_mul]
      · have hlt : rootCoord (.B (m + 1)) ht γ i < 0 := by
          by_contra hge'; push Not at hge'
          apply hγ; rw [mem_parabolicRoots]; intro j hj
          have hji : j = i := by
            simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] using hj
          rwa [hji]
        have hmem : b0 (.inr γ) ∈ gradeSubmodule (.B (m + 1)) ht i
            (rootCoord (.B (m + 1)) ht γ i) K := by
          have hbe : b0 (.inr γ) = (1 : K) ⊗ₜ[ℚ] (DynkinType.B (m + 1)).chevalleySystem ht γ := by
            rw [Module.Basis.baseChange_apply, chevalleyLieBasis_inr]
          rw [hbe]; exact one_tmul_chevalleySystem_mem_gradeSubmodule K rfl
        rw [((typeB_mem_gradeSubmodule_iff K m ht i _ _).mp hmem) a b (by omega), mul_zero]
  · intro hall
    let X := φ x
    let X1 := typeBGradeFilter K (i.1 + 1) (-1) X
    let X2 := typeBGradeFilter K (i.1 + 1) (-2) X
    have hXeq : X = X1 + X2 := by
      apply Subtype.ext; ext a b
      rw [Submodule.coe_add, Matrix.add_apply, typeBGradeFilter_apply,
        typeBGradeFilter_apply]
      have ha := typeBWeight_abs_le_one (i.1 + 1) a
      have hb := typeBWeight_abs_le_one (i.1 + 1) b
      rw [abs_le] at ha hb
      by_cases hneg : typeBWeight (i.1 + 1) a - typeBWeight (i.1 + 1) b < 0
      · split_ifs <;> first | (exfalso; omega) | simp
      · push Not at hneg
        have h0 : X.1 a b = 0 := hall a b hneg
        split_ifs <;> first | (exfalso; omega) | simp [h0]
    have hx_eq : x = φ.symm X1 + φ.symm X2 := by
      apply φ.injective
      change φ x = φ (φ.symm X1 + φ.symm X2)
      rw [map_add, φ.apply_symm_apply, φ.apply_symm_apply]
      exact hXeq
    have hmem1 : φ.symm X1 ∈ gradeSubmodule (.B (m + 1)) ht i (-1) K := by
      rw [typeB_mem_gradeSubmodule_iff]
      intro a b hne
      change (φ (φ.symm X1)).1 a b = 0
      rw [φ.apply_symm_apply, typeBGradeFilter_apply]; simp [hne]
    have hmem2 : φ.symm X2 ∈ gradeSubmodule (.B (m + 1)) ht i (-2) K := by
      rw [typeB_mem_gradeSubmodule_iff]
      intro a b hne
      change (φ (φ.symm X2)).1 a b = 0
      rw [φ.apply_symm_apply, typeBGradeFilter_apply]; simp [hne]
    rw [hx_eq]
    exact Submodule.add_mem _ (gradeSubmodule_le_negUnipotent K (by omega) hmem1)
      (gradeSubmodule_le_negUnipotent K (by omega) hmem2)

end TypeBCarrier

/-! ### Section 2: Endpoint `p = 1` (`i = 0`, 3-Grading) -/

section TypeBNodeOne

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

private lemma typeB_shortNegZero_mem_grade (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid) :
    (typeBLieEquiv K m ht).symm (typeBShortNegativeRootGenerator (K := K) (0 : Fin (m + 1))) ∈
      gradeSubmodule (.B (m + 1)) ht (bZero m) (-1) K := by
  rw [typeB_mem_gradeSubmodule_iff]
  intro a b hne
  rw [(typeBLieEquiv K m ht).apply_symm_apply, coe_typeBShortNegativeRootGenerator,
    typeBShortNegativeRootMatrix_def]
  rcases a with ⟨⟩ | (a | a) <;> rcases b with ⟨⟩ | (b | b) <;>
    simp only [Matrix.sub_apply, Matrix.single_apply, typeBWeight,
      zero_add, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, and_false,
      true_and, and_true, ↓reduceIte, sub_self, sub_zero, zero_sub] at hne ⊢
  · by_cases hb : b = 0
    · subst hb; simp at hne
    · simp [Ne.symm hb]
  · by_cases ha : a = 0
    · subst ha; simp at hne
    · simp [Ne.symm ha]

omit [IsAlgClosed K] [CharZero K] in
private lemma typeB_lie_shortNegZero_apply (m : ℕ) (M : TypeBMat (m + 1) K)
    (a b : Unit ⊕ Fin (m + 1) ⊕ Fin (m + 1)) :
    ⁅typeBShortNegativeRootGenerator (K := K) (0 : Fin (m + 1)), M⁆.1 a b =
      (if a = .inl () then M.1 (.inr (.inl 0)) b else 0) -
      (if a = .inr (.inr 0) then (2 : K) * M.1 (.inl ()) b else 0) -
      ((if b = .inr (.inl 0) then M.1 a (.inl ()) else 0) -
       (if b = .inl () then (2 : K) * M.1 a (.inr (.inr 0)) else 0)) := by
  change ((typeBShortNegativeRootGenerator (K := K) (0 : Fin (m + 1))).1 * M.1 -
    M.1 * (typeBShortNegativeRootGenerator (K := K) (0 : Fin (m + 1))).1) a b = _
  rw [coe_typeBShortNegativeRootGenerator, typeBShortNegativeRootMatrix_def,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  let p0 : Unit ⊕ Fin (m + 1) ⊕ Fin (m + 1) := .inl ()
  let p1 : Unit ⊕ Fin (m + 1) ⊕ Fin (m + 1) := .inr (.inl 0)
  let p2 : Unit ⊕ Fin (m + 1) ⊕ Fin (m + 1) := .inr (.inr 0)
  let S : Matrix (Unit ⊕ Fin (m + 1) ⊕ Fin (m + 1)) (Unit ⊕ Fin (m + 1) ⊕ Fin (m + 1)) K :=
    Matrix.single p0 p1 1 - Matrix.single p2 p0 2
  have hL : ∑ c, S a c * M.1 c b =
      (if a = p0 then M.1 p1 b else 0) - (if a = p2 then (2 : K) * M.1 p0 b else 0) := by
    simp only [S, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.single_apply]
    congr 1
    · rw [Finset.sum_eq_single p1]
      · rcases eq_or_ne a p0 with rfl | ha; · simp
        · simp [ha, ha.symm]
      · intro c _ hc; simp [hc.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single p0]
      · rcases eq_or_ne a p2 with rfl | ha; · simp
        · simp [ha, ha.symm]
      · intro c _ hc; simp [hc.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∑ c, M.1 a c * S c b =
      (if b = p1 then M.1 a p0 else 0) - (if b = p0 then (2 : K) * M.1 a p2 else 0) := by
    simp only [S, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, Matrix.single_apply]
    congr 1
    · rw [Finset.sum_eq_single p0]
      · rcases eq_or_ne b p1 with rfl | hb; · simp
        · simp [hb, hb.symm]
      · intro c _ hc; simp [hc.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single p2]
      · rcases eq_or_ne b p0 with rfl | hb; · simp [mul_comm]
        · simp [hb, hb.symm]
      · intro c _ hc; simp [hc.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  exact congrArg₂ (· - ·) hL hR

private lemma typeB_nodeOne_three (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid)
    (D : DynkinType.ChevalleyDatum (.B (m + 1)) ht) :
    IsGenericallyTransitiveOnFlag D K ({bZero m}ᶜ) 3 := by
  let φ := typeBLieEquiv K m ht
  let X0 : TypeBMat (m + 1) K := typeBShortNegativeRootGenerator (K := K) (0 : Fin (m + 1))
  have hX0_mem := typeB_shortNegZero_mem_grade K m ht
  refine isGenericallyTransitiveOnFlag_of_threeGrading_levi_surjective K D
    (typeB_threeGrading_zero K m ht) (typeB_hself ht (bZero m)) (r := 1)
    (fun _ ↦ ⟨φ.symm X0, hX0_mem⟩) ?_
  intro Y
  let M : TypeBMat (m + 1) K := φ (Y 0).1
  have hM_grade : ∀ a b, typeBWeight 1 a - typeBWeight 1 b ≠ -1 → M.1 a b = 0 :=
    (typeB_mem_gradeSubmodule_iff K m ht (bZero m) (-1) (Y 0).1).mp (Y 0).2
  let t : K := -M.1 (.inl ()) (.inr (.inl 0))
  let u' : Fin (m + 1) → K := fun k ↦
    if k = 0 then 0 else -(2⁻¹ : K) * M.1 (.inr (.inr k)) (.inr (.inl 0))
  let v' : Fin (m + 1) → K := fun k ↦
    if k = 0 then 0 else -(2⁻¹ : K) * M.1 (.inr (.inl k)) (.inr (.inl 0))
  let H : TypeBMat (m + 1) K := mkTypeB K u' v' (Matrix.single 0 0 t) 0 0
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hH_levi : φ.symm H ∈ leviSubalgebra (.B (m + 1)) ht (bZero m) K := by
    rw [typeB_mem_levi_iff]
    intro a b hne
    rw [φ.apply_symm_apply]
    rcases a with ⟨⟩ | (a | a) <;> rcases b with ⟨⟩ | (b | b) <;>
      simp only [H, mkTypeB, mkTypeBMatrix, Matrix.single_apply, Matrix.zero_apply,
        u', v', typeBWeight, zero_add] at hne ⊢
    all_goals split_ifs at hne ⊢
    all_goals try simp only [neg_zero, mul_zero]
    all_goals try (exfalso; omega)
    · exfalso; exact absurd (Fin.ext (by change b.1 = 0; omega) : b = 0) (by assumption)
    · exfalso; exact absurd (Fin.ext (by change b.1 = 0; omega) : b = 0) (by assumption)
    · exfalso; exact absurd (Fin.ext (by change a.1 = 0; omega) : a = 0) (by assumption)
    · exfalso; exact absurd (Fin.ext (by change a.1 = 0; omega) : a = 0) (by assumption)
  refine ⟨⟨φ.symm H, hH_levi⟩, funext fun k ↦ Subtype.ext ?_⟩
  rw [Fin.eq_zero k]
  apply φ.injective
  change φ ⁅φ.symm H, φ.symm X0⁆ = M
  rw [φ.map_lie, φ.apply_symm_apply, φ.apply_symm_apply]
  have hHX_grade : ∀ a b, typeBWeight 1 a - typeBWeight 1 b ≠ -1 → ⁅H, X0⁆.1 a b = 0 := by
    have hmem : ⁅φ.symm H, φ.symm X0⁆ ∈ gradeSubmodule (.B (m + 1)) ht (bZero m) (-1) K := by
      have hh0 := (mem_leviSubalgebra_iff_mem_gradeSubmodule_zero K (bZero m) _).mp hH_levi
      have hm := lie_gradeSubmodule_mem K (bZero m) hh0 hX0_mem
      rwa [zero_add] at hm
    intro a b hne
    have h0 := ((typeB_mem_gradeSubmodule_iff K m ht (bZero m) (-1) _).mp hmem) a b hne
    simpa only [φ, LieEquiv.map_lie, LieEquiv.apply_symm_apply] using h0
  have hHX_neg : ∀ a b, ⁅H, X0⁆.1 a b = -⁅X0, H⁆.1 a b := fun a b ↦ by
    rw [← lie_skew H X0, NegMemClass.coe_neg, Matrix.neg_apply]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  apply Subtype.ext
  ext a b
  by_cases hneg1 : typeBWeight 1 a - typeBWeight 1 b = -1
  · rcases a with ⟨⟨⟩⟩ | (a | a) <;> rcases b with ⟨⟨⟩⟩ | (b | b)
    all_goals simp only [typeBWeight] at hneg1
    all_goals try split_ifs at hneg1
    all_goals try omega
    · have hb0 : b = 0 := Fin.ext (by change b.1 = 0; omega)
      subst hb0
      rw [hHX_neg, typeB_lie_shortNegZero_apply]
      simp [H, mkTypeB, mkTypeBMatrix, t]
    · have hb0 : b = 0 := Fin.ext (by change b.1 = 0; omega)
      have ha_ne : a ≠ 0 := fun h ↦ by subst h; simp at *
      subst hb0
      rw [hHX_neg, typeB_lie_shortNegZero_apply]
      simp only [reduceCtorEq, Sum.inr.injEq, ↓reduceIte, sub_zero, zero_sub]
      simp only [H, mkTypeB, mkTypeBMatrix, v', ha_ne, ↓reduceIte]
      field_simp [h2]
    · have ha0 : a = 0 := Fin.ext (by change a.1 = 0; omega)
      subst ha0
      rw [hHX_neg, typeB_lie_shortNegZero_apply]
      simp only [reduceCtorEq, ↓reduceIte, zero_sub]
      simp only [H, mkTypeB, mkTypeBMatrix, Matrix.single_apply, and_self, ↓reduceIte, t]
      rw [LieAlgebra.Orthogonal.typeB.apply_inr_inr_inl M 0 ()]
      ring
    · have ha0 : a = 0 := Fin.ext (by change a.1 = 0; omega)
      have hb_ne : b ≠ 0 := fun h ↦ by subst h; simp at *
      subst ha0
      rw [hHX_neg, typeB_lie_shortNegZero_apply]
      simp only [reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, hb_ne, ↓reduceIte, zero_sub, sub_zero]
      simp only [H, mkTypeB, mkTypeBMatrix, u', hb_ne, ↓reduceIte]
      rw [LieAlgebra.Orthogonal.typeB.apply_inr_inr_inr_inl M 0 b]
      field_simp [h2]
    · have hb0 : b = 0 := Fin.ext (by change b.1 = 0; omega)
      have ha_ne : a ≠ 0 := fun h ↦ by subst h; simp at *
      subst hb0
      rw [hHX_neg, typeB_lie_shortNegZero_apply]
      simp only [reduceCtorEq, Sum.inr.injEq, ha_ne, ↓reduceIte, zero_sub, sub_zero, neg_neg]
      simp only [H, mkTypeB, mkTypeBMatrix, u', ha_ne, ↓reduceIte]
      field_simp [h2]
    · have ha0 : a = 0 := Fin.ext (by change a.1 = 0; omega)
      have hb_ne : b ≠ 0 := fun h ↦ by subst h; simp at *
      subst ha0
      rw [hHX_neg, typeB_lie_shortNegZero_apply]
      simp only [reduceCtorEq, Sum.inr.injEq, ↓reduceIte, zero_sub, sub_zero]
      simp only [H, mkTypeB, mkTypeBMatrix, v', hb_ne, ↓reduceIte]
      rw [LieAlgebra.Orthogonal.typeB.apply_inr_inr_inr_inr M 0 b]
      field_simp [h2]
  · rw [hHX_grade a b hneg1, hM_grade a b hneg1]

private lemma typeB_nodeOne_not_four (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid)
    (D : DynkinType.ChevalleyDatum (.B (m + 1)) ht) :
    ¬ IsGenericallyTransitiveOnFlag D K ({bZero m}ᶜ) 4 := by
  let φ := typeBLieEquiv K m ht
  let X0 : TypeBMat (m + 1) K := typeBShortNegativeRootGenerator (K := K) (0 : Fin (m + 1))
  refine not_isGenericallyTransitiveOnFlag_four_of_threeGrading_injective K D
    (typeB_threeGrading_zero K m ht) (typeB_hself ht (bZero m))
    ⟨φ.symm X0, typeB_shortNegZero_mem_grade K m ht⟩ ?_
  intro y hy
  let Y : TypeBMat (m + 1) K := φ y.1
  have hY_grade : ∀ a b, typeBWeight 1 a - typeBWeight 1 b ≠ 1 → Y.1 a b = 0 :=
    (typeB_mem_gradeSubmodule_iff K m ht (bZero m) 1 y.1).mp y.2
  have h0 : ⁅X0, ⁅X0, Y⁆⁆ = 0 := by
    have := congrArg φ hy
    simpa only [φ.map_lie, φ.apply_symm_apply, map_zero] using this
  have hv0 : Y.1 (.inl ()) (.inr (.inr 0)) = 0 := by
    have hval := congrArg (fun M : TypeBMat (m + 1) K ↦ M.1 (.inl ()) (.inr (.inl 0))) h0
    simp only [X0, ZeroMemClass.coe_zero, Matrix.zero_apply, typeB_lie_shortNegZero_apply,
      ↓reduceIte, reduceCtorEq, Sum.inr.injEq, sub_zero, zero_sub] at hval
    have h3 := LieAlgebra.Orthogonal.typeB.apply_inr_inl_inl Y 0 ()
    rw [h3] at hval
    have h2z : (2 : K) * Y.1 (.inl ()) (.inr (.inr 0)) = 0 := by linear_combination hval
    exact (mul_eq_zero.mp h2z).resolve_left two_ne_zero
  have hc (k : Fin (m + 1)) (hk : k ≠ 0) : Y.1 (.inr (.inl 0)) (.inr (.inl k)) = 0 := by
    have hval := congrArg (fun M : TypeBMat (m + 1) K ↦ M.1 (.inr (.inr k)) (.inr (.inl 0))) h0
    simp only [X0, ZeroMemClass.coe_zero, Matrix.zero_apply, typeB_lie_shortNegZero_apply,
      reduceCtorEq, Sum.inr.injEq, hk, ↓reduceIte, zero_sub, sub_zero] at hval
    have h2 := LieAlgebra.Orthogonal.typeB.apply_inr_inr_inr_inr Y k 0
    rw [h2] at hval
    have h2z : (2 : K) * Y.1 (.inr (.inl 0)) (.inr (.inl k)) = 0 := by linear_combination hval
    exact (mul_eq_zero.mp h2z).resolve_left two_ne_zero
  have hd (k : Fin (m + 1)) (hk : k ≠ 0) : Y.1 (.inr (.inl 0)) (.inr (.inr k)) = 0 := by
    have hval := congrArg (fun M : TypeBMat (m + 1) K ↦ M.1 (.inr (.inl k)) (.inr (.inl 0))) h0
    simp only [X0, ZeroMemClass.coe_zero, Matrix.zero_apply, typeB_lie_shortNegZero_apply,
      reduceCtorEq, Sum.inr.injEq, ↓reduceIte, zero_sub, sub_zero] at hval
    have h2 := LieAlgebra.Orthogonal.typeB.apply_inr_inl_inr_inr Y k 0
    rw [h2] at hval
    have h2z : (2 : K) * Y.1 (.inr (.inl 0)) (.inr (.inr k)) = 0 := by linear_combination hval
    exact (mul_eq_zero.mp h2z).resolve_left two_ne_zero
  apply Subtype.ext; apply φ.injective; rw [ZeroMemClass.coe_zero, map_zero]
  change Y = 0; apply Subtype.ext; ext a b
  rw [ZeroMemClass.coe_zero, Matrix.zero_apply]
  by_cases h1 : typeBWeight 1 a - typeBWeight 1 b = 1
  · rcases a with ⟨⟨⟩⟩ | (a | a) <;> rcases b with ⟨⟨⟩⟩ | (b | b)
    all_goals simp only [typeBWeight] at h1
    all_goals try split_ifs at h1
    all_goals try omega
    · have hb0 : b = 0 := Fin.ext (by change b.1 = 0; omega); subst hb0; exact hv0
    · have ha0 : a = 0 := Fin.ext (by change a.1 = 0; omega); subst ha0
      rw [LieAlgebra.Orthogonal.typeB.apply_inr_inl_inl Y 0 (), hv0, mul_zero, neg_zero]
    · have ha0 : a = 0 := Fin.ext (by change a.1 = 0; omega)
      have hb_ne : b ≠ 0 := fun h ↦ by subst h; simp at *
      subst ha0; exact hc b hb_ne
    · have ha0 : a = 0 := Fin.ext (by change a.1 = 0; omega)
      have hb_ne : b ≠ 0 := fun h ↦ by subst h; simp at *
      subst ha0; exact hd b hb_ne
    · have hb0 : b = 0 := Fin.ext (by change b.1 = 0; omega)
      have ha_ne : a ≠ 0 := fun h ↦ by subst h; simp at *
      subst hb0
      rw [LieAlgebra.Orthogonal.typeB.apply_inr_inl_inr_inr Y a 0, hd a ha_ne, neg_zero]
    · have hb0 : b = 0 := Fin.ext (by change b.1 = 0; omega)
      have ha_ne : a ≠ 0 := fun h ↦ by subst h; simp at *
      subst hb0
      rw [LieAlgebra.Orthogonal.typeB.apply_inr_inr_inr_inr Y a 0, hc a ha_ne, neg_zero]
  · exact hY_grade a b h1

end TypeBNodeOne

/-! ### Section 3: Spinor Endpoint `p = l` (`i = Fin.last m`, 5-Grading) -/

section TypeBNodeLast

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

private lemma typeB_nodeLast_not_four (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid)
    (D : DynkinType.ChevalleyDatum (.B (m + 1)) ht) :
    ¬ IsGenericallyTransitiveOnFlag D K ({bLast m}ᶜ) 4 := by
  intro hgen
  let φ := typeBLieEquiv K m ht
  let negSub : Submodule K (TypeBMat (m + 1) K) :=
    { carrier := {X | ∀ a b, 0 ≤ typeBWeight (m + 1) a - typeBWeight (m + 1) b → X.1 a b = 0}
      add_mem' := fun hx hy a b h ↦ by simp [hx a b h, hy a b h]
      zero_mem' := fun _ _ _ ↦ rfl
      smul_mem' := fun c _ hx a b h ↦ by simp [hx a b h] }
  have hcard := card_not_mem_parabolicRoots_eq_finrank_of_equiv K φ (bLast m) negSub
    (fun x ↦ typeB_mem_negUnipotent_iff K m ht (bLast m) x)
  let e : negSub ≃ₗ[K] (Fin (m + 1) → K) × (StrictPair (m + 1) → K) :=
    { toFun := fun X ↦
        (fun j ↦ X.1.1 (.inl ()) (.inr (.inl j)),
         fun p ↦ X.1.1 (.inr (.inr p.1.1)) (.inr (.inl p.1.2)))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun t ↦ ⟨mkTypeB K t.1 0 0 0 (skewOfStrict K t.2)
          (fun _ _ ↦ by simp) (skewOfStrict_skew K _), by
        intro a b hge
        rcases a with ⟨⟩ | (a | a) <;> rcases b with ⟨⟩ | (b | b) <;>
          simp only [mkTypeB, mkTypeBMatrix, Matrix.zero_apply, Pi.zero_apply,
            typeBWeight, Fin.is_lt, ↓reduceIte] at hge ⊢
        all_goals try omega
        all_goals simp⟩
      left_inv := fun X ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hX := X.2
        ext (⟨⟩ | (a | a)) (⟨⟩ | (b | b))
        · exact (hX (.inl ()) (.inl ()) (by simp [typeBWeight])).symm
        · rfl
        · exact (hX (.inl ()) (.inr (.inr b))
            (by simp only [typeBWeight]; split_ifs <;> omega)).symm
        · simp only [mkTypeB, mkTypeBMatrix, Pi.zero_apply, mul_zero, neg_zero]
          exact (hX (.inr (.inl a)) (.inl ())
            (by simp only [typeBWeight]; split_ifs <;> omega)).symm
        · exact (hX (.inr (.inl a)) (.inr (.inl b))
            (by simp only [typeBWeight]; split_ifs <;> omega)).symm
        · exact (hX (.inr (.inl a)) (.inr (.inr b))
            (by simp only [typeBWeight]; split_ifs <;> omega)).symm
        · exact (LieAlgebra.Orthogonal.typeB.apply_inr_inr_inl X.1 a ()).symm
        · change skewOfStrict K (fun p : StrictPair (m + 1) ↦
            X.1.1 (.inr (.inr p.1.1)) (.inr (.inl p.1.2))) a b = _
          rw [skewOfStrict_of_skew K (fun r s ↦ X.1.1 (.inr (.inr r)) (.inr (.inl s)))
            (LieAlgebra.Orthogonal.typeB.apply_inr_inr_inr_inl X.1)]
        · simp only [mkTypeB, mkTypeBMatrix, Matrix.zero_apply, neg_zero]
          exact (hX (.inr (.inr a)) (.inr (.inr b))
            (by simp only [typeBWeight]; split_ifs <;> omega)).symm
      right_inv := fun ⟨u, w⟩ ↦ by
        refine Prod.ext rfl ?_
        funext ⟨⟨a, b⟩, hab⟩
        simp [mkTypeB, mkTypeBMatrix, skewOfStrict_apply_lt K _ hab] }
  have hfin : Module.finrank K negSub = (m + 1) + Fintype.card (StrictPair (m + 1)) := by
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin]
  have hdim := dim_bound_of_isGenericallyTransitiveOnFlag D K ({bLast m}ᶜ) 4 hgen
  rw [hcard, hfin, DynkinType.rank_B, DynkinType.numRoots_B] at hdim
  have hsp := two_mul_card_strictPair (m + 1)
  nlinarith

private lemma typeB_nodeLast_three (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid)
    (D : DynkinType.ChevalleyDatum (.B (m + 1)) ht) :
    IsGenericallyTransitiveOnFlag D K ({bLast m}ᶜ) 3 := by
  have hm1 : 1 ≤ m := by have := DynkinType.valid_B.mp ht; omega
  let φ := typeBLieEquiv K m ht
  have hX_helper (W0 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hW0 : ∀ a b, W0 a b = -W0 b a)
      (hsolve : ∀ (y : Fin (m + 1) → K) (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) K),
        (∀ a b, Z a b = -Z b a) →
        ∃ A : Matrix (Fin (m + 1)) (Fin (m + 1)) K,
          (∀ j, A 0 j = y j) ∧ Aᵀ * W0 + W0 * A = Z) :
      IsGenericallyTransitiveOnFlag D K ({bLast m}ᶜ) 3 := by
    let u0 : Fin (m + 1) → K := Pi.single (0 : Fin (m + 1)) 1
    let X0 : TypeBMat (m + 1) K := mkTypeB K u0 0 0 0 W0 (fun _ _ ↦ by simp) hW0
    have hX0_mem : φ.symm X0 ∈ negUnipotentSubmodule (.B (m + 1)) ht ({bLast m}ᶜ) K := by
      rw [typeB_mem_negUnipotent_iff]
      intro a b hge
      rw [φ.apply_symm_apply]
      rcases a with ⟨⟩ | (a | a) <;> rcases b with ⟨⟩ | (b | b) <;>
        simp only [X0, mkTypeB, mkTypeBMatrix, Matrix.zero_apply, Pi.zero_apply,
          typeBWeight, Fin.is_lt, ↓reduceIte] at hge ⊢
      all_goals try omega
      all_goals simp
    refine isGenericallyTransitiveOnFlag_of_fiveGrading_levi_surjective K D
      (typeB_fiveGrading K m ht (bLast m)) (typeB_hself ht (bLast m)) (r := 1)
      (fun _ ↦ ⟨φ.symm X0, hX0_mem⟩) ?_
    intro Y
    let M : TypeBMat (m + 1) K := φ (Y 0).1
    have hM_nu : ∀ a b, 0 ≤ typeBWeight (m + 1) a - typeBWeight (m + 1) b → M.1 a b = 0 :=
      (typeB_mem_negUnipotent_iff K m ht (bLast m) (Y 0).1).mp (Y 0).2
    let y : Fin (m + 1) → K := fun j ↦ -M.1 (.inl ()) (.inr (.inl j))
    let Z : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      Matrix.of fun a b ↦ -M.1 (.inr (.inr a)) (.inr (.inl b))
    have hZ_skew : ∀ a b, Z a b = -Z b a := fun a b ↦ by
      simp only [Z, Matrix.of_apply]
      rw [LieAlgebra.Orthogonal.typeB.apply_inr_inr_inr_inl M a b]
    obtain ⟨A, hA_row, hA_skew⟩ := hsolve y Z hZ_skew
    let H : TypeBMat (m + 1) K := mkTypeB K 0 0 A 0 0 (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    have hH_levi : φ.symm H ∈ leviSubalgebra (.B (m + 1)) ht (bLast m) K := by
      rw [typeB_mem_levi_iff]
      intro a b hne
      rw [φ.apply_symm_apply]
      rcases a with ⟨⟩ | (a | a) <;> rcases b with ⟨⟩ | (b | b) <;>
        simp only [H, mkTypeB, mkTypeBMatrix, Matrix.zero_apply, Pi.zero_apply,
          typeBWeight, Fin.is_lt, ↓reduceIte] at hne ⊢
      all_goals try (exfalso; omega)
      all_goals simp
    refine ⟨⟨φ.symm H, hH_levi⟩, funext fun k ↦ Subtype.ext ?_⟩
    rw [Fin.eq_zero k]
    apply φ.injective
    change φ ⁅φ.symm H, φ.symm X0⁆ = M
    rw [φ.map_lie, φ.apply_symm_apply, φ.apply_symm_apply]
    have hHX_nu : ∀ a b, 0 ≤ typeBWeight (m + 1) a - typeBWeight (m + 1) b → ⁅H, X0⁆.1 a b = 0 := by
      have hm := lie_mem_negUnipotent_of_mem_levi K hH_levi hX0_mem
      intro a b hge
      have h0 := ((typeB_mem_negUnipotent_iff K m ht (bLast m) _).mp hm) a b hge
      simpa only [φ, LieEquiv.map_lie, LieEquiv.apply_symm_apply] using h0
    have hrow_u (b : Fin (m + 1)) :
        ⁅H, X0⁆.1 (.inl ()) (.inr (.inl b)) = M.1 (.inl ()) (.inr (.inl b)) := by
      change (H.1 * X0.1 - X0.1 * H.1) (.inl ()) (.inr (.inl b)) = _
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        H, X0, mkTypeB, mkTypeBMatrix, Pi.zero_apply, Matrix.zero_apply, u0,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, neg_zero]
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp only [Pi.single_eq_same, one_mul, hA_row b, y]; ring
      · intro c _ hc; simp [Pi.single_eq_of_ne hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    apply Subtype.ext
    ext (a | (a | a)) (b | (b | b))
    · rw [hHX_nu _ _ (by simp [typeBWeight]), hM_nu _ _ (by simp [typeBWeight])]
    · exact hrow_u b
    · rw [hHX_nu _ _ (by simp only [typeBWeight, Fin.is_lt, ↓reduceIte]; omega),
        hM_nu _ _ (by simp only [typeBWeight, Fin.is_lt, ↓reduceIte]; omega)]
    · rw [hHX_nu _ _ (by simp only [typeBWeight, Fin.is_lt, ↓reduceIte]; omega),
        hM_nu _ _ (by simp only [typeBWeight, Fin.is_lt, ↓reduceIte]; omega)]
    · rw [hHX_nu _ _ (by simp only [typeBWeight, Fin.is_lt, ↓reduceIte]; omega),
        hM_nu _ _ (by simp only [typeBWeight, Fin.is_lt, ↓reduceIte]; omega)]
    · rw [hHX_nu _ _ (by simp only [typeBWeight, Fin.is_lt, ↓reduceIte]; omega),
        hM_nu _ _ (by simp only [typeBWeight, Fin.is_lt, ↓reduceIte]; omega)]
    · rw [LieAlgebra.Orthogonal.typeB.apply_inr_inr_inl ⁅H, X0⁆ a (),
        LieAlgebra.Orthogonal.typeB.apply_inr_inr_inl M a (), hrow_u a]
    · change (H.1 * X0.1 - X0.1 * H.1) (.inr (.inr a)) (.inr (.inl b)) = _
      have hab := congrFun (congrFun hA_skew a) b
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Z, Matrix.of_apply] at hab
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        H, X0, mkTypeB, mkTypeBMatrix, Pi.zero_apply, Matrix.zero_apply,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, neg_zero, neg_mul,
        Finset.sum_neg_distrib]
      linear_combination -hab
    · rw [hHX_nu _ _ (by simp only [typeBWeight, Fin.is_lt, ↓reduceIte]; omega),
        hM_nu _ _ (by simp only [typeBWeight, Fin.is_lt, ↓reduceIte]; omega)]
  rcases Nat.even_or_odd (m + 1) with heven | hodd
  · refine hX_helper (skewEven K heven) (skewEven_skew K heven) fun y Z hZ ↦ ?_
    let W := skewEven K heven
    have hW_tr : Wᵀ = -W := by ext a b; exact skewEven_skew K heven b a
    have hZ_tr : Zᵀ = -Z := by ext a b; exact hZ b a
    let i1 : Fin (m + 1) := ⟨1, by omega⟩
    let r : Fin (m + 1) → K := fun j ↦ y j + (2⁻¹ : K) * Z i1 j
    let S : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      Matrix.of fun a b ↦ if a = i1 then r b else if b = i1 then r a else 0
    have hS_tr : Sᵀ = S := by
      ext a b
      simp only [Matrix.transpose_apply, S, Matrix.of_apply]
      by_cases ha : a = i1 <;> by_cases hb : b = i1
      · subst ha; subst hb; simp
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) K := (-(2⁻¹ : K)) • (W * Z) + W * S
    refine ⟨A, ?_, ?_⟩
    · intro j
      have hW0 (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : (W * M) 0 j = M i1 j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i1]
        · have hz := skewEven_apply_zero K heven (by omega) i1
          simpa [W, i1] using congrArg (· * M i1 j) hz
        · intro k _ hk
          have hz := skewEven_apply_zero K heven (by omega) k
          simp [i1, hk] at hz; simp [W, hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        hW0 Z, hW0 S, S, Matrix.of_apply, ↓reduceIte, r]
      ring
    · have hW2 : W * W = -(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) := skewEven_mul_self K heven
      have hWA : W * A = (2⁻¹ : K) • Z - S := by
        calc W * A
            = (-(2⁻¹ : K)) • ((W * W) * Z) + (W * W) * S := by
              simp only [A, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
          _ = (2⁻¹ : K) • Z - S := by
              rw [hW2]
              simp only [Matrix.neg_mul, Matrix.one_mul, smul_neg, neg_smul, neg_neg,
                sub_eq_add_neg]
      have hATW : Aᵀ * W = (2⁻¹ : K) • Z + S := by
        calc Aᵀ * W
            = (-(2⁻¹ : K)) • (Zᵀ * (Wᵀ * W)) + Sᵀ * (Wᵀ * W) := by
              simp only [A, Matrix.transpose_add, Matrix.transpose_smul,
                Matrix.transpose_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = (2⁻¹ : K) • Z + S := by
              rw [hW_tr, hZ_tr, hS_tr]
              simp only [Matrix.neg_mul, hW2, neg_neg, Matrix.mul_one, smul_neg, neg_smul]
      rw [hATW, hWA]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      field_simp [h2]; ring
  · refine hX_helper (skewOdd K hodd) (skewOdd_skew K hodd) fun y Z hZ ↦ ?_
    let W := skewOdd K hodd
    have hW0a : ∀ b, W 0 b = 0 := fun b ↦ skewOdd_apply_zero_left K hodd (by omega) b
    have hW0b : ∀ a, W a 0 = 0 := fun a ↦ skewOdd_apply_zero_right K hodd (by omega) a
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      Matrix.of fun a b ↦
        if a = 0 then y b
        else if b = 0 then -(W * Z) a 0
        else -(2⁻¹ : K) * (W * Z) a b
    refine ⟨A, fun j ↦ by simp [A], ?_⟩
    have hZ00 : Z 0 0 = 0 := by
      have h2z : (2 : K) * Z 0 0 = 0 := by linear_combination hZ 0 0
      exact (mul_eq_zero.mp h2z).resolve_left two_ne_zero
    have hWWZ (a b : Fin (m + 1)) (ha : a ≠ 0) : (W * (W * Z)) a b = -Z a b := by
      rw [← Matrix.mul_assoc, Matrix.mul_apply]
      have ha0 : a.1 ≠ 0 := Fin.val_ne_of_ne ha
      rw [Finset.sum_eq_single a]
      · simp only [W, skewOdd_mul_self_apply, ha0, ↓reduceIte]; ring
      · intro c _ hca
        simp only [W, skewOdd_mul_self_apply, ha0, Ne.symm hca, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hZWW (a b : Fin (m + 1)) (hb : b ≠ 0) : (Z * (W * W)) a b = -Z a b := by
      rw [Matrix.mul_apply]
      have hb0 : b.1 ≠ 0 := Fin.val_ne_of_ne hb
      rw [Finset.sum_eq_single b]
      · simp only [W, skewOdd_mul_self_apply, hb0, ↓reduceIte]; ring
      · intro c _ hcb
        by_cases hc0 : c.1 = 0
        · simp only [W, skewOdd_mul_self_apply, hc0, ↓reduceIte, mul_zero]
        · simp only [W, skewOdd_mul_self_apply, hc0, hcb, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hWZW (a b : Fin (m + 1)) (hb : b ≠ 0) : ((W * Z)ᵀ * W) a b = -Z a b := by
      have hW_tr : Wᵀ = -W := by ext r s; exact skewOdd_skew K hodd s r
      have hZ_tr : Zᵀ = -Z := by ext r s; exact hZ s r
      rw [Matrix.transpose_mul, hW_tr, hZ_tr, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.mul_assoc, hZWW a b hb]
    ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; simp [W, hW0a, hW0b, hZ00]
    · subst ha
      have hsum1 : ∑ k : Fin (m + 1), A k 0 * W k b = -((W * Z)ᵀ * W) 0 b := by
        rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = 0
        · subst hk; simp [hW0a]
        · simp [A, hk, Matrix.transpose_apply]
      have hsum2 : ∑ k : Fin (m + 1), W 0 k * A k b = 0 := by simp [hW0a]
      rw [hsum1, hsum2, add_zero, hWZW 0 b hb, neg_neg]
    · subst hb
      have hsum1 : ∑ k : Fin (m + 1), A k a * W k 0 = 0 := by simp [hW0b]
      have hsum2 : ∑ k : Fin (m + 1), W a k * A k 0 = -(W * (W * Z)) a 0 := by
        rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = 0
        · subst hk; simp [hW0b]
        · simp [A, hk]
      rw [hsum1, zero_add, hsum2, hWWZ a 0 ha, neg_neg]
    · have hsum1 : ∑ k : Fin (m + 1), A k a * W k b = -(2⁻¹ : K) * ((W * Z)ᵀ * W) a b := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = 0
        · subst hk; simp [hW0a]
        · simp [A, hk, ha, Matrix.transpose_apply]; ring
      have hsum2 : ∑ k : Fin (m + 1), W a k * A k b = -(2⁻¹ : K) * (W * (W * Z)) a b := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = 0
        · subst hk; simp [hW0b]
        · simp [A, hk, hb]; ring
      rw [hsum1, hsum2, hWZW a b hb, hWWZ a b ha]
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      field_simp [h2]; ring

end TypeBNodeLast

/-! ### Section 4: Interior Nodes `2 ≤ p ≤ l - 1` (`det(W + c • V * V')` Obstruction) -/

section TypeBInterior

variable (K : Type u) [Field K]

private abbrev TypeBZeroIdx (l p : ℕ) := Unit ⊕ Fin (l - p) ⊕ Fin (l - p)

private def typeBIotaP {l p : ℕ} (hpl : p < l) (k : Fin p) : Fin l := ⟨k.1, by omega⟩

private def typeBIotaQ {l p : ℕ} (hpl : p < l) :
    TypeBZeroIdx l p → Unit ⊕ Fin l ⊕ Fin l
  | .inl () => .inl ()
  | .inr (.inl r) => .inr (.inl ⟨p + r.1, by omega⟩)
  | .inr (.inr r) => .inr (.inr ⟨p + r.1, by omega⟩)

private lemma typeBWeight_sum_of_eq {l p : ℕ} (hpl : p < l)
    (f : Unit ⊕ Fin l ⊕ Fin l → K) :
    ((∀ c, typeBWeight p c ≠ -1 → f c = 0) →
        ∑ c, f c = ∑ k : Fin p, f (.inr (.inr (typeBIotaP hpl k)))) ∧
    ((∀ c, typeBWeight p c ≠ 1 → f c = 0) →
        ∑ c, f c = ∑ k : Fin p, f (.inr (.inl (typeBIotaP hpl k)))) ∧
    ((∀ c, typeBWeight p c ≠ 0 → f c = 0) →
        ∑ c, f c = ∑ q : TypeBZeroIdx l p, f (typeBIotaQ hpl q)) := by
  have hfin (g : Fin l → K) :
      ∑ k : Fin l, g k =
        (∑ k : Fin p, g (typeBIotaP hpl k)) + ∑ r : Fin (l - p), g ⟨p + r.1, by omega⟩ := by
    let e : Fin p ⊕ Fin (l - p) ≃ Fin l :=
      { toFun := Sum.elim (typeBIotaP hpl) fun r ↦ ⟨p + r.1, by omega⟩
        invFun := fun k ↦ if h : k.1 < p then .inl ⟨k.1, h⟩ else .inr ⟨k.1 - p, by omega⟩
        left_inv := fun x ↦ by
          rcases x with k | r
          · simp [typeBIotaP, k.2]
          · simp [show ¬ p + r.1 < p by omega]
        right_inv := fun k ↦ by
          by_cases h : k.1 < p
          · simp [h, typeBIotaP]
          · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]; rfl
  have hsplit : ∑ c, f c =
      (f (.inl ()) + ∑ r : Fin (l - p), f (.inr (.inl ⟨p + r.1, by omega⟩)) +
        ∑ r : Fin (l - p), f (.inr (.inr ⟨p + r.1, by omega⟩))) +
      (∑ k : Fin p, f (.inr (.inl (typeBIotaP hpl k)))) +
      (∑ k : Fin p, f (.inr (.inr (typeBIotaP hpl k)))) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, hfin]; ring
  have hq : ∑ q : TypeBZeroIdx l p, f (typeBIotaQ hpl q) =
      f (.inl ()) + ∑ r : Fin (l - p), f (.inr (.inl ⟨p + r.1, by omega⟩)) +
        ∑ r : Fin (l - p), f (.inr (.inr ⟨p + r.1, by omega⟩)) := by
    simp only [TypeBZeroIdx, typeBIotaQ, Fintype.sum_sum_type, Fintype.sum_unique]; ring
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have h1 : f (.inl ()) = 0 := hf _ (by simp [typeBWeight])
    have h2 : ∑ r : Fin (l - p), f (.inr (.inl ⟨p + r.1, by omega⟩)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ hf _ (by simp [typeBWeight])
    have h3 : ∑ r : Fin (l - p), f (.inr (.inr ⟨p + r.1, by omega⟩)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ hf _ (by simp [typeBWeight])
    have h4 : ∑ k : Fin p, f (.inr (.inl (typeBIotaP hpl k))) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hf _ (by simp [typeBWeight, typeBIotaP, k.2])
    rw [hsplit, h1, h2, h3, h4]; ring
  · have h1 : f (.inl ()) = 0 := hf _ (by simp [typeBWeight])
    have h2 : ∑ r : Fin (l - p), f (.inr (.inl ⟨p + r.1, by omega⟩)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ hf _ (by simp [typeBWeight])
    have h3 : ∑ r : Fin (l - p), f (.inr (.inr ⟨p + r.1, by omega⟩)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ hf _ (by simp [typeBWeight])
    have h4 : ∑ k : Fin p, f (.inr (.inr (typeBIotaP hpl k))) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hf _ (by simp [typeBWeight, typeBIotaP, k.2])
    rw [hsplit, h1, h2, h3, h4]; ring
  · have h1 : ∑ k : Fin p, f (.inr (.inl (typeBIotaP hpl k))) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hf _ (by simp [typeBWeight, typeBIotaP, k.2])
    have h2 : ∑ k : Fin p, f (.inr (.inr (typeBIotaP hpl k))) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hf _ (by simp [typeBWeight, typeBIotaP, k.2])
    rw [hsplit, hq, h1, h2]; ring

private lemma typeB_interior_mk_witness {l p : ℕ} (hpl : p < l)
    (u0 : Fin p → K) (Wsub : Matrix (Fin p) (Fin p) K)
    (hWsub : ∀ k r, Wsub k r = -Wsub r k) (α β : Fin p → K) :
    ∃ X0 : TypeBMat l K,
      (∀ a b, 0 ≤ typeBWeight p a - typeBWeight p b → X0.1 a b = 0) ∧
      (∀ k r : Fin p, X0.1 (.inr (.inr (typeBIotaP hpl k))) (.inr (.inl (typeBIotaP hpl r))) =
        Wsub k r) ∧
      (∀ k r : Fin p, ∑ q : TypeBZeroIdx l p,
        X0.1 (.inr (.inr (typeBIotaP hpl k))) (typeBIotaQ hpl q) *
          X0.1 (typeBIotaQ hpl q) (.inr (.inl (typeBIotaP hpl r))) =
        -2 * u0 k * u0 r + α k * β r + β k * α r) := by
  let s0 : Fin l := ⟨p, hpl⟩
  let uL : Fin l → K := fun a ↦ if h : a.1 < p then u0 ⟨a.1, h⟩ else 0
  let ML : Matrix (Fin l) (Fin l) K :=
    Matrix.of fun a b ↦
      if a = s0 then (if hb : b.1 < p then β ⟨b.1, hb⟩ else 0) else 0
  let WL : Matrix (Fin l) (Fin l) K :=
    Matrix.of fun a b ↦
      if ha : a.1 < p then
        if hb : b.1 < p then Wsub ⟨a.1, ha⟩ ⟨b.1, hb⟩
        else if b = s0 then α ⟨a.1, ha⟩ else 0
      else if a = s0 then
        if hb : b.1 < p then -α ⟨b.1, hb⟩ else 0
      else 0
  have hWL_skew : ∀ a b, WL a b = -WL b a := by
    intro a b
    simp only [WL, Matrix.of_apply]
    by_cases ha : a.1 < p <;> by_cases hb : b.1 < p
    · simp only [ha, hb, ↓reduceDIte]; exact hWsub ⟨a.1, ha⟩ ⟨b.1, hb⟩
    · simp only [ha, hb, ↓reduceDIte]; by_cases hb0 : b = s0 <;> simp [hb0]
    · simp only [ha, hb, ↓reduceDIte]; by_cases ha0 : a = s0 <;> simp [ha0]
    · simp only [ha, hb, ↓reduceDIte]
      by_cases ha0 : a = s0 <;> by_cases hb0 : b = s0 <;> simp [ha0, hb0]
  let X0 : TypeBMat l K := mkTypeB K uL 0 ML 0 WL (fun _ _ ↦ by simp) hWL_skew
  refine ⟨X0, ?_, ?_, ?_⟩
  · intro a b hge
    rcases a with ⟨⟩ | (a | a) <;> rcases b with ⟨⟩ | (b | b) <;>
      simp only [X0, mkTypeB, mkTypeBMatrix, uL, ML, WL, Matrix.of_apply, Matrix.zero_apply,
        Pi.zero_apply, typeBWeight] at hge ⊢
    all_goals split_ifs at hge ⊢
    all_goals try simp only [neg_zero, mul_zero]
    all_goals try (exfalso; omega)
    all_goals (
      exfalso
      have hs := congrArg Fin.val (by assumption : _ = s0)
      simp [s0] at hs; omega)
  · intro k r
    simp [X0, mkTypeB, mkTypeBMatrix, WL, typeBIotaP, k.2, r.2]
  · intro k r
    simp only [TypeBZeroIdx, Fintype.sum_sum_type, Fintype.sum_unique]
    have hterm0 : X0.1 (.inr (.inr (typeBIotaP hpl k))) (typeBIotaQ hpl (.inl ())) *
        X0.1 (typeBIotaQ hpl (.inl ())) (.inr (.inl (typeBIotaP hpl r))) =
        -2 * u0 k * u0 r := by
      simp only [typeBIotaQ, X0, mkTypeB, mkTypeBMatrix, uL, typeBIotaP, k.2, r.2, ↓reduceDIte]
      ring
    let q0 : Fin (l - p) := ⟨0, by omega⟩
    have hs0 : (⟨p + q0.1, by omega⟩ : Fin l) = s0 := Fin.ext (by simp [q0, s0])
    have hne (t : Fin (l - p)) (ht : t ≠ q0) : (⟨p + t.1, by omega⟩ : Fin l) ≠ s0 := by
      intro h; apply ht; ext; have := congrArg Fin.val h; simp [q0, s0] at this ⊢; omega
    have hterm1 : ∑ t : Fin (l - p),
        X0.1 (.inr (.inr (typeBIotaP hpl k))) (typeBIotaQ hpl (.inr (.inl t))) *
          X0.1 (typeBIotaQ hpl (.inr (.inl t))) (.inr (.inl (typeBIotaP hpl r))) = α k * β r := by
      refine (Finset.sum_eq_single q0 (fun t _ ht ↦ by
        simp [typeBIotaQ, X0, mkTypeB, mkTypeBMatrix, ML, hne t ht])
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      simp only [typeBIotaQ, hs0, X0, mkTypeB, mkTypeBMatrix, WL, ML, Matrix.of_apply,
        typeBIotaP, k.2, r.2, ↓reduceDIte, show ¬ s0.1 < p by simp [s0], ↓reduceIte]
    have hterm2 : ∑ t : Fin (l - p),
        X0.1 (.inr (.inr (typeBIotaP hpl k))) (typeBIotaQ hpl (.inr (.inr t))) *
          X0.1 (typeBIotaQ hpl (.inr (.inr t))) (.inr (.inl (typeBIotaP hpl r))) = β k * α r := by
      refine (Finset.sum_eq_single q0 (fun t _ ht ↦ by
        simp [typeBIotaQ, X0, mkTypeB, mkTypeBMatrix, ML, hne t ht])
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      simp only [typeBIotaQ, hs0, X0, mkTypeB, mkTypeBMatrix, WL, ML, Matrix.of_apply,
        typeBIotaP, k.2, r.2, ↓reduceDIte, show ¬ s0.1 < p by simp [s0], ↓reduceIte]; ring
    rw [hterm0, hterm1, hterm2]; ring

private lemma typeB_interior_semiInvariants [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid)
    (i : Fin (DynkinType.B (m + 1)).rank) (hlt : i.1 < m)
    {d : ℕ} (e : (Fin d → K) ≃ₗ[K] negUnipotentSubmodule (.B (m + 1)) ht ({i}ᶜ) K) :
    let l := m + 1; let p := i.1 + 1; let σ := Fin 1 × Fin d
    let vField (h : leviSubalgebra (.B l) ht i K) (x : σ → K) : σ → K :=
      fun q ↦ e.symm ⟨⁅h.1, (e (fun s ↦ x (0, s))).1⁆,
        lie_mem_negUnipotent_of_mem_levi K h.2 (e _).2⟩ q.2
    ∃ (Mc : K → MvPolynomial σ K) (χ : leviSubalgebra (.B l) ht i K → (σ → K) → K),
      (∀ c h x, dirDeriv (vField h x) x (Mc c) = χ h x * MvPolynomial.eval x (Mc c)) ∧
      (∀ (u0 : Fin p → K) (Wsub : Matrix (Fin p) (Fin p) K)
          (_ : ∀ k r, Wsub k r = -Wsub r k) (α β : Fin p → K),
        ∃ x : σ → K, ∀ c : K, MvPolynomial.eval x (Mc c) =
          (Wsub + c • Matrix.of fun k r : Fin p ↦
            -2 * u0 k * u0 r + α k * β r + β k * α r).det) := by
  let l := m + 1; let p := i.1 + 1; have hpl : p < l := by omega
  let φ := typeBLieEquiv K m ht; let σ := Fin 1 × Fin d
  let vField (h : leviSubalgebra (.B l) ht i K) (x : σ → K) : σ → K :=
    fun q ↦ e.symm ⟨⁅h.1, (e (fun s ↦ x (0, s))).1⁆,
      lie_mem_negUnipotent_of_mem_levi K h.2 (e _).2⟩ q.2
  let Xof (x : σ → K) : TypeBMat l K := φ (e (fun s ↦ x (0, s))).1
  let entryPoly (a b : Unit ⊕ Fin l ⊕ Fin l) : MvPolynomial σ K :=
    ∑ s : Fin d, MvPolynomial.C ((φ (e (Pi.single s 1)).1).1 a b) * MvPolynomial.X (0, s)
  have hlin_sum (c : Fin d → K) :
      φ (e c).1 = ∑ s : Fin d, c s • φ (e (Pi.single s 1)).1 := by
    have hc : c = ∑ s : Fin d, c s • Pi.single s (1 : K) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    let F : (Fin d → K) →ₗ[K] TypeBMat l K :=
      φ.toLinearEquiv.toLinearMap.comp ((Submodule.subtype _).comp e.toLinearMap)
    change F c = ∑ s : Fin d, c s • F (Pi.single s 1)
    refine (congrArg F hc).trans ((map_sum F _ _).trans
      (Finset.sum_congr rfl fun s _ ↦ map_smul F (c s) _))
  have heval_entry (a b : Unit ⊕ Fin l ⊕ Fin l) (x : σ → K) :
      MvPolynomial.eval x (entryPoly a b) = (Xof x).1 a b := by
    let ev : TypeBMat l K →ₗ[K] K :=
      { toFun := fun M ↦ M.1 a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    change MvPolynomial.eval x (entryPoly a b) = ev (φ (e (fun s ↦ x (0, s))).1)
    rw [hlin_sum, map_sum]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hderiv_entry (a b : Unit ⊕ Fin l ⊕ Fin l)
      (h : leviSubalgebra (.B l) ht i K) (x : σ → K) :
      dirDeriv (vField h x) x (entryPoly a b) = ⁅φ h.1, Xof x⁆.1 a b := by
    let ev : TypeBMat l K →ₗ[K] K :=
      { toFun := fun M ↦ M.1 a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hY : φ (e (fun s ↦ vField h x (0, s))).1 = ⁅φ h.1, Xof x⁆ := by
      have hev : e (fun s ↦ vField h x (0, s)) =
          ⟨⁅h.1, (e (fun s ↦ x (0, s))).1⁆, lie_mem_negUnipotent_of_mem_levi K h.2 (e _).2⟩ := by
        simpa only [vField] using e.apply_symm_apply _
      rw [hev]; exact φ.map_lie h.1 (e (fun s ↦ x (0, s))).1
    change dirDeriv (vField h x) x (entryPoly a b) = ev ⁅φ h.1, Xof x⁆
    rw [← hY, hlin_sum, map_sum]
    simp only [entryPoly, dirDeriv_sum, dirDeriv_C_mul, dirDeriv_X, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  let V : Matrix (Fin p) (TypeBZeroIdx l p) (MvPolynomial σ K) :=
    Matrix.of fun k q ↦ entryPoly (.inr (.inr (typeBIotaP hpl k))) (typeBIotaQ hpl q)
  let V' : Matrix (TypeBZeroIdx l p) (Fin p) (MvPolynomial σ K) :=
    Matrix.of fun q r ↦ entryPoly (typeBIotaQ hpl q) (.inr (.inl (typeBIotaP hpl r)))
  let W : Matrix (Fin p) (Fin p) (MvPolynomial σ K) :=
    Matrix.of fun k r ↦ entryPoly (.inr (.inr (typeBIotaP hpl k))) (.inr (.inl (typeBIotaP hpl r)))
  let HL (h : leviSubalgebra (.B l) ht i K) : Matrix (Fin p) (Fin p) K :=
    Matrix.of fun a b ↦ (φ h.1).1 (.inr (.inr (typeBIotaP hpl a))) (.inr (.inr (typeBIotaP hpl b)))
  let HQ (h : leviSubalgebra (.B l) ht i K) : Matrix (TypeBZeroIdx l p) (TypeBZeroIdx l p) K :=
    Matrix.of fun q₁ q₂ ↦ (φ h.1).1 (typeBIotaQ hpl q₁) (typeBIotaQ hpl q₂)
  let HR (h : leviSubalgebra (.B l) ht i K) : Matrix (Fin p) (Fin p) K :=
    Matrix.of fun a b ↦ (φ h.1).1 (.inr (.inl (typeBIotaP hpl a))) (.inr (.inl (typeBIotaP hpl b)))
  have hbr (A B : TypeBMat l K) : ⁅A, B⁆.1 = A.1 * B.1 - B.1 * A.1 := rfl
  have hW_neg (k : Fin p) : typeBWeight p (.inr (.inr (typeBIotaP hpl k))) = -1 := by
    simp [typeBWeight, typeBIotaP, k.2]
  have hW_pos (k : Fin p) : typeBWeight p (.inr (.inl (typeBIotaP hpl k))) = 1 := by
    simp [typeBWeight, typeBIotaP, k.2]
  have hW_zero (q : TypeBZeroIdx l p) : typeBWeight p (typeBIotaQ hpl q) = 0 := by
    rcases q with ⟨⟩ | (r | r) <;> simp [typeBIotaQ, typeBWeight]
  have hV_eq (h : leviSubalgebra (.B l) ht i K) (x : σ → K) :
      V.map (dirDeriv (vField h x) x) =
        HL h * V.map (MvPolynomial.eval x) - V.map (MvPolynomial.eval x) * HQ h := by
    have hlevi := (typeB_mem_levi_iff K m ht i h.1).mp h.2; ext k q
    simp only [Matrix.map_apply, V, Matrix.of_apply, hderiv_entry, hbr, Matrix.sub_apply,
      Matrix.mul_apply, HL, HQ, heval_entry]
    exact congrArg₂ (· - ·)
      ((typeBWeight_sum_of_eq K hpl _).1 fun c hc ↦ by
        rw [hlevi _ c (by rw [hW_neg]; exact Ne.symm hc), zero_mul])
      ((typeBWeight_sum_of_eq K hpl _).2.2 fun c hc ↦ by
        rw [hlevi c _ (by rw [hW_zero]; exact hc), mul_zero])
  have hV'_eq (h : leviSubalgebra (.B l) ht i K) (x : σ → K) :
      V'.map (dirDeriv (vField h x) x) =
        HQ h * V'.map (MvPolynomial.eval x) - V'.map (MvPolynomial.eval x) * HR h := by
    have hlevi := (typeB_mem_levi_iff K m ht i h.1).mp h.2; ext q r
    simp only [Matrix.map_apply, V', Matrix.of_apply, hderiv_entry, hbr, Matrix.sub_apply,
      Matrix.mul_apply, HQ, HR, heval_entry]
    exact congrArg₂ (· - ·)
      ((typeBWeight_sum_of_eq K hpl _).2.2 fun c hc ↦ by
        rw [hlevi _ c (by rw [hW_zero]; exact Ne.symm hc), zero_mul])
      ((typeBWeight_sum_of_eq K hpl _).2.1 fun c hc ↦ by
        rw [hlevi c _ (by rw [hW_pos]; exact hc), mul_zero])
  have hW_eq (h : leviSubalgebra (.B l) ht i K) (x : σ → K) :
      W.map (dirDeriv (vField h x) x) =
        HL h * W.map (MvPolynomial.eval x) - W.map (MvPolynomial.eval x) * HR h := by
    have hlevi := (typeB_mem_levi_iff K m ht i h.1).mp h.2; ext k r
    simp only [Matrix.map_apply, W, Matrix.of_apply, hderiv_entry, hbr, Matrix.sub_apply,
      Matrix.mul_apply, HL, HR, heval_entry]
    exact congrArg₂ (· - ·)
      ((typeBWeight_sum_of_eq K hpl _).1 fun c hc ↦ by
        rw [hlevi _ c (by rw [hW_neg]; exact Ne.symm hc), zero_mul])
      ((typeBWeight_sum_of_eq K hpl _).2.1 fun c hc ↦ by
        rw [hlevi c _ (by rw [hW_pos]; exact hc), mul_zero])
  let Mc (c : K) : Matrix (Fin p) (Fin p) (MvPolynomial σ K) :=
    W + (MvPolynomial.C c : MvPolynomial σ K) • (V * V')
  refine ⟨fun c ↦ (Mc c).det, fun h _ ↦ (HL h).trace + (-HR h).trace, fun c h x ↦ ?_,
    fun u0 Wsub hWsub α β ↦ ?_⟩
  · refine det_semiInvariant_of_equivariant (vField h x) x (Mc c) (HL h) (-HR h) ?_
    have hVV := map_dirDeriv_mul_of_equivariant (vField h x) x V V' (HL h) (HQ h) (HR h)
      (hV_eq h x) (hV'_eq h x)
    have hcomb := map_dirDeriv_add_smul_of_equivariant (vField h x) x c W (V * V')
      (HL h) (HR h) (hW_eq h x) hVV
    simpa only [Mc, Matrix.mul_neg, sub_eq_add_neg] using hcomb
  · obtain ⟨X0, hX0_neg, hX0_W, hX0_VV⟩ := typeB_interior_mk_witness K hpl u0 Wsub hWsub α β
    have hX0_mem : φ.symm X0 ∈ negUnipotentSubmodule (.B l) ht ({i}ᶜ) K := by
      rw [typeB_mem_negUnipotent_iff]
      intro a b hge; rw [φ.apply_symm_apply]; exact hX0_neg a b hge
    let x : σ → K := fun q ↦ e.symm ⟨φ.symm X0, hX0_mem⟩ q.2
    have hXof : Xof x = X0 := by
      have hx : (fun s ↦ x (0, s)) = e.symm ⟨φ.symm X0, hX0_mem⟩ := rfl
      change φ (e (fun s ↦ x (0, s))).1 = X0
      rw [hx, e.apply_symm_apply, φ.apply_symm_apply]
    refine ⟨x, fun c ↦ ?_⟩
    rw [RingHom.map_det (MvPolynomial.eval x) (Mc c)]
    congr 1; ext k r
    simp only [Mc, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, W, V, V', Matrix.of_apply, map_add, smul_eq_mul, map_mul,
      MvPolynomial.eval_C, map_sum, heval_entry, hXof, hX0_W, hX0_VV]

private lemma typeB_interior_not_three [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.B (m + 1)).Valid)
    (D : DynkinType.ChevalleyDatum (.B (m + 1)) ht)
    (i : Fin (DynkinType.B (m + 1)).rank) (hge : 1 ≤ i.1) (hlt : i.1 < m) :
    ¬ IsGenericallyTransitiveOnFlag D K ({i}ᶜ) 3 := by
  classical
  intro hgen
  let l := m + 1; let p := i.1 + 1; have hp2 : 2 ≤ p := by omega
  let d := Fintype.card {γ : Fin (DynkinType.B l).numRoots //
    γ ∉ parabolicRoots (.B l) ht ({i}ᶜ)}
  let ord : Fin d ≃ {γ : Fin (DynkinType.B l).numRoots //
    γ ∉ parabolicRoots (.B l) ht ({i}ᶜ)} := (Fintype.equivFin _).symm
  let e : (Fin d → K) ≃ₗ[K] negUnipotentSubmodule (.B l) ht ({i}ᶜ) K :=
    LinearEquiv.ofBijective
      { toFun := negUnipotentVec K ord
        map_add' := fun c₁ c₂ ↦ Subtype.ext (by
          simp only [negUnipotentVec_val, Submodule.coe_add, Pi.add_apply, add_smul,
            Finset.sum_add_distrib])
        map_smul' := fun a c ↦ Subtype.ext (by
          simp only [negUnipotentVec_val, Submodule.coe_smul_of_tower, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]) }
      (negUnipotentVec_bijective K ord)
  let σ := Fin 1 × Fin d
  let vField (h : leviSubalgebra (.B l) ht i K) (x : σ → K) : σ → K :=
    fun q ↦ e.symm ⟨⁅h.1, (e (fun s ↦ x (0, s))).1⁆,
      lie_mem_negUnipotent_of_mem_levi K h.2 (e _).2⟩ q.2
  have havoid : ∀ W : MvPolynomial σ K, W ≠ 0 →
      ∃ x : σ → K, MvPolynomial.eval x W ≠ 0 ∧
        Function.Surjective (fun h : leviSubalgebra (.B l) ht i K ↦ vField h x) := by
    intro W hW
    obtain ⟨coords, hW_ev, hsurj⟩ := exists_fiveGrading_levi_surjective_avoiding K D
      (typeB_fiveGrading K m ht i) (typeB_hself ht i) ord hgen W hW
    refine ⟨fun q ↦ coords q.1 q.2, hW_ev, fun target ↦ ?_⟩
    obtain ⟨h, hh⟩ := hsurj (fun _ ↦ e (fun s ↦ target (0, s)))
    refine ⟨h, funext fun q ↦ ?_⟩
    have hh0 : (⟨⁅h.1, (e (fun s ↦ coords 0 s)).1⁆,
        lie_mem_negUnipotent_of_mem_levi K h.2 (e _).2⟩ :
        negUnipotentSubmodule (.B l) ht ({i}ᶜ) K) = e (fun s ↦ target (0, s)) := congrFun hh 0
    change e.symm ⟨⁅h.1, (e (fun s ↦ coords 0 s)).1⁆, _⟩ q.2 = target q
    rw [hh0, e.symm_apply_apply]; exact congrArg target (Prod.ext (Fin.eq_zero q.1).symm rfl)
  obtain ⟨Mc, χ, hsemi, hmk_wit⟩ := typeB_interior_semiInvariants K m ht i hlt e
  rcases Nat.even_or_odd p with heven | hodd
  · obtain ⟨hdetA, hdetB1, hdetB2⟩ := skewEven_witness_dets K heven hp2
    obtain ⟨xa, hxa⟩ := hmk_wit 0 (skewEven K heven) (skewEven_skew K heven) 0 0
    obtain ⟨xb, hxb⟩ := hmk_wit 0 (skewEven K heven) (skewEven_skew K heven)
      (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ 1)
    have haP : MvPolynomial.eval xa (Mc 1) ≠ 0 := by
      rw [hxa 1]; convert hdetA using 2; ext k r; simp
    have hbP : MvPolynomial.eval xb (Mc 1) = 0 := by
      rw [hxb 1]; simpa only [Pi.zero_apply, mul_zero, zero_mul, zero_add] using hdetB1
    have hbQ : MvPolynomial.eval xb (Mc 2) ≠ 0 := by
      rw [hxb 2]; simpa only [Pi.zero_apply, mul_zero, zero_mul, zero_add] using hdetB2
    exact false_of_semiInvariant_pair_avoiding vField havoid (Mc 1) (Mc 2) χ
      (hsemi 1) (hsemi 2) xa xb (by rw [hbP, zero_mul]; exact mul_ne_zero haP hbQ)
  · have hp3 : 3 ≤ p := by rcases hodd with ⟨r, hr⟩; omega
    obtain ⟨hdetA, hdetB1, hdetB2⟩ :=
      skewOdd_witness_dets K hodd hp3 (show (-2 : K) ≠ 0 by norm_num)
    obtain ⟨xa, hxa⟩ := hmk_wit (Pi.single ⟨0, by omega⟩ 1) (skewOdd K hodd) (skewOdd_skew K hodd)
      0 0
    obtain ⟨xb, hxb⟩ := hmk_wit (Pi.single ⟨0, by omega⟩ 1) (skewOdd K hodd) (skewOdd_skew K hodd)
      (Pi.single ⟨1, by omega⟩ 1) (Pi.single ⟨2, by omega⟩ 1)
    have haP : MvPolynomial.eval xa (Mc 1) ≠ 0 := by
      rw [hxa 1]; simpa only [Pi.zero_apply, mul_zero, zero_mul, add_zero] using hdetA
    have hbP : MvPolynomial.eval xb (Mc 1) = 0 := by
      rw [hxb 1]; convert hdetB1 using 2; ext k r; simp [Matrix.add_apply]; ring
    have hbQ : MvPolynomial.eval xb (Mc 2) ≠ 0 := by
      rw [hxb 2]; convert hdetB2 using 2; ext k r; simp [Matrix.add_apply]; ring
    exact false_of_semiInvariant_pair_avoiding vField havoid (Mc 1) (Mc 2) χ
      (hsemi 1) (hsemi 2) xa xb (by rw [hbP, zero_mul]; exact mul_ne_zero haP hbQ)

end TypeBInterior

/-! ### Section 5: Complete Type $B_l$ Classification Theorem -/

section TypeBClassification

/-- **Popov's Type $B_l$ Maximal-Parabolic Generic Multi-Transitivity Classification**:
for every valid `DynkinType.B l` ($l \ge 2$), Chevalley datum `D`, algebraically closed field `K`
of characteristic zero, 0-indexed node `i : Fin (DynkinType.B l).rank` (Bourbaki node `i.1 + 1`),
and tuple length `n : ℕ`, `IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n` holds (i.e., $G_D(K)$ acts
generically $n$-transitively on $G_D(K) / P_{\{i\}^c}(K)$) if and only if `n ≤ 2` or
`(DynkinType.B l).InPopovMaximalParabolicTable n (i.1 + 1)`. -/
theorem popov_typeB_iff {l : ℕ} (ht : (DynkinType.B l).Valid)
    (D : DynkinType.ChevalleyDatum (.B l) ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin (DynkinType.B l).rank) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔
      n ≤ 2 ∨ (DynkinType.B l).InPopovMaximalParabolicTable n (i.1 + 1) := by
  have hl : 2 ≤ l := DynkinType.valid_B.mp ht
  cases l with
  | zero => omega
  | succ m =>
    have hi_lt : i.1 < m + 1 := by simpa [DynkinType.rank_B] using i.2
    rw [DynkinType.inPopovMaximalParabolicTable_B]
    constructor
    · intro hgen
      by_cases hn : n ≤ 2
      · exact Or.inl hn
      · by_cases hi0 : i.1 = 0
        · have hi : i = bZero m := Fin.ext hi0; subst hi
          have hn3 : n = 3 := by
            by_contra hne3
            exact typeB_nodeOne_not_four K m ht D
              (isGenericallyTransitiveOnFlag_mono_nat D (by omega) hgen)
          exact Or.inr ⟨hl, hn3, Or.inl (by simp)⟩
        · by_cases him : i.1 = m
          · have hi : i = bLast m := Fin.ext him; subst hi
            have hn3 : n = 3 := by
              by_contra hne3
              exact typeB_nodeLast_not_four K m ht D
                (isGenericallyTransitiveOnFlag_mono_nat D (by omega) hgen)
            exact Or.inr ⟨hl, hn3, Or.inr (by simp)⟩
          · exact absurd (isGenericallyTransitiveOnFlag_mono_nat D (by omega) hgen)
              (typeB_interior_not_three K m ht D i (by omega) (by omega))
    · rintro (hn | ⟨_, rfl, hi1 | him⟩)
      · exact isGenericallyTransitiveOnFlag_le_two D K ({i}ᶜ) hn
      · have hi : i = bZero m := Fin.ext (by change i.1 = 0; omega)
        subst hi; exact typeB_nodeOne_three K m ht D
      · have hi : i = bLast m := Fin.ext (by change i.1 = m; omega)
        subst hi; exact typeB_nodeLast_three K m ht D

end TypeBClassification

end TauCeti.PopovProof
