/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovPencil
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTable
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovSkew
import TauCeti.Algebra.Lie.Symplectic.Coordinates
import TauCeti.Algebra.Lie.Symplectic.StandardCarrier.Basic

/-!
# Type $C_l$ Maximal-Parabolic Generic Multi-Transitivity Classification

This module completely classifies generic $n$-transitivity of a Chevalley group of type $C_l$
($l \ge 3$) on maximal-parabolic flag varieties $G_D(K) / P_{\{i\}^c}(K)$ over an algebraically
closed field $K$ of characteristic zero (`i : Fin (DynkinType.C l).rank`, 0-indexed, corresponding
to Bourbaki node $p = i + 1 \in \{1, \dots, l\}$):
`IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔`
`n ≤ 2 ∨ (DynkinType.C l).InPopovMaximalParabolicTable n (i.1 + 1)`.

The proof is completely unconditional under standard Lean axioms and splits into four parts:
1. **Diagram symmetry & Serre realization**: `diagramSymmetry_C_eq_id` (via transposition to
   `CartanMatrix.B`) gives $p^* = p$ for every node. Base-changing TauCeti's
   `TauCeti.SpStd.isSerreSystem_rootGenerator` from $\mathbb{Q}$ to $K$ and computing
   $\dim_K \mathfrak{sp}_{2l}(K) = 2l^2 + l$ via `rootEntryEquiv` yields
   $K \otimes_{\mathbb{Q}} \mathfrak{g}(C_l) \cong \mathfrak{sp}_{2l}(K)$.
2. **Endpoint $p = l$ (Lagrangian Grassmannian)**: 3-grading via
   $\mathrm{ad}(\mathrm{diag}(\tfrac12 I_l, -\tfrac12 I_l))$ yields $n = 3$ at $X_0 = E_{21}(I_l)$,
   while `dim_bound_of_isGenericallyTransitiveOnFlag` rules out $n \ge 4$ since
   $4 \cdot \frac{l(l+1)}{2} = 2l^2 + 2l > 2l^2 + l$.
3. **Endpoint $p = 1$ ($\mathbb{P}^{2l-1}$)**: 5-grading via `typeCWeight 1` yields $n = 3$ via
   `isGenericallyTransitiveOnFlag_of_fiveGrading_levi_surjective`, while $n = 4$ is ruled out by
   the equal-character semi-invariant pair $(\det W_0, \det(V_0 V'_1))$ on $(\mathfrak{u}_1^-)^2$.
4. **Interior nodes $2 \le p \le l - 1$**: under the Levi action on $\mathfrak{u}_p^-$, the two
   polynomials $P = \det(W)$ and $Q = \det(W + V V')$ are equivariant semi-invariants of
   identical character, separated by pure-integer witnesses (using `det_monomial_ne_zero` on
   `Equiv.swap 0 1`, with no parity split).

## Main declarations

- `TauCeti.PopovProof.popov_typeC_iff`: complete classification of generic $n$-transitivity of
  $G_D(K)$ on maximal-parabolic flag varieties $G_D(K) / P_{\{i\}^c}(K)$ for valid `DynkinType.C l`
  (`l ≥ 3`), matching `n ≤ 2 ∨ (DynkinType.C l).InPopovMaximalParabolicTable n (i.1 + 1)`
  (equivalently, `n ≤ 2` or `n = 3` and `i.1 + 1 ∈ {1, l}`).
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic
open scoped TensorProduct _root_.Matrix

/-! ### Section 1: `sp` Carrier, Dimension, Serre Identification, and Gradings -/

private abbrev TypeCMat (l : ℕ) (K : Type u) [Field K] :=
  LieAlgebra.Symplectic.sp (Fin l) K

section TypeCCarrier

variable (K : Type u) [Field K]

private abbrev cZero (m : ℕ) : Fin (DynkinType.C (m + 1)).rank := ⟨0, by simp⟩

private abbrev cLast (m : ℕ) : Fin (DynkinType.C (m + 1)).rank := ⟨m, by simp⟩

private lemma diagramSymmetry_C_eq_id {l : ℕ} (hl : 3 ≤ l)
    (σ : Equiv.Perm (Fin (DynkinType.C l).rank))
    (hσ : σ ∈ (DynkinType.C l).diagramSymmetry) : σ = 1 := by
  have hl2 : 2 ≤ l := by omega
  refine cartanMatrix_B_perm_eq_id hl2 σ fun a b ↦ ?_
  have h := (DynkinType.mem_diagramSymmetry_iff.mp hσ) b a
  simp only [DynkinType.cartanMatrix_C, ← CartanMatrix.B_transpose, Matrix.transpose_apply] at h
  exact h

private lemma typeC_hself {l : ℕ} (ht : (DynkinType.C l).Valid)
    (i : Fin (DynkinType.C l).rank) (γ : Fin (DynkinType.C l).numRoots) :
    rootCoord (.C l) ht (longestRootPerm (.C l) ht γ) i = -rootCoord (.C l) ht γ i :=
  rootCoord_longestRootPerm_self_of_forall_diagramSymmetry (.C l) ht
    (fun σ hσ ↦ by rw [diagramSymmetry_C_eq_id (DynkinType.valid_C.mp ht) σ hσ]; rfl) γ

private def mkTypeCMatrix {l : ℕ} (M U W : Matrix (Fin l) (Fin l) K) :
    Matrix (Fin l ⊕ Fin l) (Fin l ⊕ Fin l) K
  | .inl i, .inl j => M i j
  | .inl i, .inr j => U i j
  | .inr i, .inl j => W i j
  | .inr i, .inr j => -M j i

private lemma mkTypeCMatrix_mem {l : ℕ} (M U W : Matrix (Fin l) (Fin l) K)
    (hU : ∀ a b, U a b = U b a) (hW : ∀ a b, W a b = W b a) :
    mkTypeCMatrix K M U W ∈ TypeCMat l K := by
  rw [TypeCMat, Matrix.mem_symplecticLieAlgebra_iff]
  exact ⟨hU, hW, fun _ _ ↦ rfl⟩

private def mkTypeC {l : ℕ} (M U W : Matrix (Fin l) (Fin l) K)
    (hU : ∀ a b, U a b = U b a) (hW : ∀ a b, W a b = W b a) : TypeCMat l K :=
  ⟨mkTypeCMatrix K M U W, mkTypeCMatrix_mem K M U W hU hW⟩

private lemma finrank_typeC_eq (l : ℕ) :
    Module.finrank K (TypeCMat l K) =
      (DynkinType.C l).rank + (DynkinType.C l).numRoots := by
  rw [(TauCeti.LieAlgebra.Symplectic.rootEntryEquiv (Fin l) K).finrank_eq,
    Module.finrank_pi, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
    Sym2.card, Fintype.card_fin, DynkinType.rank_C, DynkinType.numRoots_C]
  have hdvd : 2 ∣ (l + 1) * l := by simpa [mul_comm] using (Nat.even_mul_succ_self l).two_dvd
  have hch : 2 * Nat.choose (l + 1) 2 = (l + 1) * l := by
    rw [Nat.choose_two_right]; simpa only [Nat.add_sub_cancel] using Nat.mul_div_cancel' hdvd
  nlinarith

private def spCast [CharZero K] {l : ℕ} (X : LieAlgebra.Symplectic.sp (Fin l) ℚ) : TypeCMat l K :=
  ⟨X.1.map (algebraMap ℚ K), by
    rw [TypeCMat, Matrix.mem_symplecticLieAlgebra_iff]
    have hX := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
    exact ⟨fun i j ↦ by simp only [Matrix.map_apply, hX.1 i j],
      fun i j ↦ by simp only [Matrix.map_apply, hX.2.1 i j],
      fun i j ↦ by simp only [Matrix.map_apply, hX.2.2 i j, map_neg]⟩⟩

private lemma spCast_zero [CharZero K] {l : ℕ} : spCast K (l := l) 0 = 0 := by
  apply Subtype.ext; ext a b; simp [spCast]

private lemma spCast_lie [CharZero K] {l : ℕ} (X Y : LieAlgebra.Symplectic.sp (Fin l) ℚ) :
    spCast K ⁅X, Y⁆ = ⁅spCast K X, spCast K Y⁆ := by
  apply Subtype.ext; ext a b
  change algebraMap ℚ K ((X.1 * Y.1 - Y.1 * X.1) a b) =
    (X.1.map (algebraMap ℚ K) * Y.1.map (algebraMap ℚ K) -
      Y.1.map (algebraMap ℚ K) * X.1.map (algebraMap ℚ K)) a b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, map_sub, map_sum, map_mul]

private lemma spCast_neg [CharZero K] {l : ℕ} (X : LieAlgebra.Symplectic.sp (Fin l) ℚ) :
    spCast K (-X) = -spCast K X := by
  apply Subtype.ext; ext a b; exact map_neg (algebraMap ℚ K) (X.1 a b)

private lemma spCast_zsmul [CharZero K] {l : ℕ} (z : ℤ)
    (X : LieAlgebra.Symplectic.sp (Fin l) ℚ) : spCast K (z • X) = z • spCast K X := by
  apply Subtype.ext; ext a b
  change algebraMap ℚ K (z • X.1 a b) = z • algebraMap ℚ K (X.1 a b)
  rw [zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast]

private lemma spCast_ad_pow [CharZero K] {l : ℕ} (k : ℕ)
    (X Y : LieAlgebra.Symplectic.sp (Fin l) ℚ) :
    ((LieAlgebra.ad K (TypeCMat l K) (spCast K X)) ^ k) (spCast K Y) =
      spCast K (((LieAlgebra.ad ℚ (LieAlgebra.Symplectic.sp (Fin l) ℚ) X) ^ k) Y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
      LieAlgebra.ad_apply, LieAlgebra.ad_apply, spCast_lie]

private lemma isSerreSystem_typeC [CharZero K] (m : ℕ) :
    IsSerreSystem K (DynkinType.C (m + 1)).cartanMatrixᵀ
      (fun i ↦ spCast K (TauCeti.SpStd.cartanGenerator m i))
      (fun i ↦ spCast K (TauCeti.SpStd.rootGenerator m (.inl i)))
      (fun i ↦ spCast K (TauCeti.SpStd.rootGenerator m (.inr i))) := by
  have hS := TauCeti.SpStd.isSerreSystem_rootGenerator m
  have hc (i j : Fin (m + 1)) : (DynkinType.C (m + 1)).cartanMatrixᵀ i j =
      (CartanMatrix.C (m + 1))ᵀ i j :=
    congrFun (congrFun (congrArg Matrix.transpose (DynkinType.cartanMatrix_C (m + 1))) i) j
  exact
    { lie_H_H := fun i j ↦ by rw [← spCast_lie, hS.lie_H_H i j, spCast_zero]
      lie_E_F_self := fun i ↦ by rw [← spCast_lie, hS.lie_E_F_self i]
      lie_E_F_of_ne := fun i j hij ↦ by rw [← spCast_lie, hS.lie_E_F_of_ne i j hij, spCast_zero]
      lie_H_E := fun i j ↦ by
        rw [hc i j, ← spCast_lie, ← spCast_zsmul]; exact congrArg (spCast K) (hS.lie_H_E i j)
      lie_H_F := fun i j ↦ by
        rw [hc i j, ← spCast_lie, ← spCast_zsmul, ← spCast_neg]
        exact congrArg (spCast K) (hS.lie_H_F i j)
      ad_pow_lie_E_E := fun i j ↦ by
        let i' : Fin (m + 1) := i; let j' : Fin (m + 1) := j; rw [hc i' j']
        have h := congrArg (spCast K) (hS.ad_pow_lie_E_E i' j')
        rwa [← spCast_ad_pow, spCast_lie, spCast_zero] at h
      ad_pow_lie_F_F := fun i j ↦ by
        let i' : Fin (m + 1) := i; let j' : Fin (m + 1) := j; rw [hc i' j']
        have h := congrArg (spCast K) (hS.ad_pow_lie_F_F i' j')
        rwa [← spCast_ad_pow, spCast_lie, spCast_zero] at h }

private lemma typeCSimpleE_zero_ne_zero [CharZero K]
    (m : ℕ) (ht : (DynkinType.C (m + 1)).Valid) :
    spCast K (TauCeti.SpStd.rootGenerator m
      (.inl ⟨0, (DynkinType.C (m + 1)).rank_pos ht⟩)) ≠ 0 := by
  have hm : 2 ≤ m := by have := DynkinType.valid_C.mp ht; omega
  let i0 : Fin (m + 1) := ⟨0, by omega⟩
  have hi0_ne : i0 ≠ Fin.last m := fun h ↦ by
    have := congrArg Fin.val h; simp [i0] at this; omega
  intro h
  have hval := congrArg (fun M : TypeCMat (m + 1) K ↦ M.1 (.inl i0) (.inl (Order.succ i0))) h
  simp only [spCast, Matrix.map_apply, TauCeti.SpStd.val_rootGenerator_inl, ZeroMemClass.coe_zero,
    Matrix.zero_apply] at hval
  rw [TauCeti.SpStd.positiveRootMatrix_of_ne_last m i0 hi0_ne] at hval
  simp only [Matrix.sub_apply, Matrix.single_apply, true_and, ↓reduceIte,
    reduceCtorEq, false_and, sub_zero, map_one, one_ne_zero] at hval

private noncomputable def typeCLieEquiv [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.C (m + 1)).Valid) :
    (K ⊗[ℚ] (DynkinType.C (m + 1)).lieAlgebra ht) ≃ₗ⁅K⁆ TypeCMat (m + 1) K :=
  lieEquivBaseChangeOfIsSerreSystem K (isSerreSystem_typeC K m)
    (typeCSimpleE_zero_ne_zero K m ht) (finrank_typeC_eq K (m + 1))

private lemma typeCLieEquiv_e [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.C (m + 1)).Valid) (j : Fin (DynkinType.C (m + 1)).rank) :
    typeCLieEquiv K m ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.C (m + 1)).lieBasis ht).e j) =
      spCast K (TauCeti.SpStd.rootGenerator m (.inl j)) :=
  lieEquivBaseChangeOfIsSerreSystem_e K (isSerreSystem_typeC K m)
    (typeCSimpleE_zero_ne_zero K m ht) (finrank_typeC_eq K (m + 1)) j

private lemma typeCLieEquiv_f [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.C (m + 1)).Valid) (j : Fin (DynkinType.C (m + 1)).rank) :
    typeCLieEquiv K m ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.C (m + 1)).lieBasis ht).f j) =
      spCast K (TauCeti.SpStd.rootGenerator m (.inr j)) :=
  lieEquivBaseChangeOfIsSerreSystem_f K (isSerreSystem_typeC K m)
    (typeCSimpleE_zero_ne_zero K m ht) (finrank_typeC_eq K (m + 1)) j

/-! #### Diagonal grading derivations on `sp` -/

private lemma diag_lie_apply {l : ℕ} (w : Fin l ⊕ Fin l → K)
    (D : TypeCMat l K) (hD : ∀ a b, D.1 a b = if a = b then w a else 0)
    (X : TypeCMat l K) (a b : Fin l ⊕ Fin l) :
    ⁅D, X⁆.1 a b = (w a - w b) * X.1 a b := by
  have hbr : ⁅D, X⁆.1 = D.1 * X.1 - X.1 * D.1 := rfl
  rw [hbr, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∑ c, D.1 a c * X.1 c b = w a * X.1 a b :=
    (Finset.sum_eq_single a (fun c _ hc ↦ by simp [hD, hc.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [hD])
  have hR : ∑ c, X.1 a c * D.1 c b = X.1 a b * w b :=
    (Finset.sum_eq_single b (fun c _ hc ↦ by simp [hD, hc])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [hD])
  rw [hL, hR]; ring

private def typeCWeight {l : ℕ} (p : ℕ) : Fin l ⊕ Fin l → ℤ
  | .inl k => if k.1 < p then 1 else 0
  | .inr k => if k.1 < p then -1 else 0

private def typeCGradeElem {l : ℕ} (p : ℕ) : TypeCMat l K :=
  mkTypeC K (Matrix.diagonal fun k : Fin l ↦ if k.1 < p then (1 : K) else 0) 0 0
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private def typeCGradeDeriv {l : ℕ} (p : ℕ) : TypeCMat l K →ₗ[K] TypeCMat l K :=
  LieAlgebra.ad K (TypeCMat l K) (typeCGradeElem K p)

private lemma typeCGradeDeriv_lie {l : ℕ} (p : ℕ) (X Y : TypeCMat l K) :
    typeCGradeDeriv K p ⁅X, Y⁆ =
      ⁅typeCGradeDeriv K p X, Y⁆ + ⁅X, typeCGradeDeriv K p Y⁆ := by
  simp only [typeCGradeDeriv, LieAlgebra.ad_apply, lie_lie]; abel

private lemma typeCGradeDeriv_apply {l : ℕ} (p : ℕ) (X : TypeCMat l K)
    (a b : Fin l ⊕ Fin l) :
    (typeCGradeDeriv K p X).1 a b =
      ((typeCWeight p a - typeCWeight p b : ℤ) : K) * X.1 a b := by
  have h := diag_lie_apply K (fun c ↦ (typeCWeight p c : K)) (typeCGradeElem K p) ?_ X a b
  · simpa only [typeCGradeDeriv, LieAlgebra.ad_apply, Int.cast_sub] using h
  · intro c d
    rcases c with c | c <;> rcases d with d | d <;>
      simp only [typeCGradeElem, mkTypeC, mkTypeCMatrix, Matrix.diagonal_apply, Matrix.zero_apply,
        typeCWeight, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
    · split_ifs <;> simp
    · by_cases hcd : c = d
      · subst hcd; split_ifs <;> simp
      · simp [hcd, Ne.symm hcd]

private lemma typeCGradeDeriv_simpleE [CharZero K] (m : ℕ)
    (i j : Fin (m + 1)) (hi : i.1 < m) :
    typeCGradeDeriv K (i.1 + 1) (spCast K (TauCeti.SpStd.rootGenerator m (.inl j))) =
      (if j = i then (1 : K) else 0) • spCast K (TauCeti.SpStd.rootGenerator m (.inl j)) := by
  apply Subtype.ext; ext a b
  rw [typeCGradeDeriv_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
  simp only [spCast, Matrix.map_apply, TauCeti.SpStd.val_rootGenerator_inl]
  by_cases hj : j = Fin.last m
  · subst hj
    have hne : Fin.last m ≠ i := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    rw [TauCeti.SpStd.positiveRootMatrix_last]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [Matrix.single_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
        and_false, ↓reduceIte, map_zero, mul_zero, hne]
    by_cases hcond : Fin.last m = a ∧ Fin.last m = b
    · rcases hcond with ⟨rfl, rfl⟩; simp [typeCWeight, show ¬ m < i.1 + 1 by omega]
    · simp [hcond]
  · rw [TauCeti.SpStd.positiveRootMatrix_of_ne_last m j hj]
    have hsucc : (Order.succ j).1 = j.1 + 1 :=
      Fin.val_orderSucc_of_lt (by have := Fin.val_lt_last hj; omega)
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [Matrix.sub_apply, Matrix.single_apply, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, false_and, and_false, ↓reduceIte, sub_zero, zero_sub, map_zero, mul_zero]
    · by_cases hcond : j = a ∧ Order.succ j = b
      · rcases hcond with ⟨rfl, rfl⟩; simp only [typeCWeight, hsucc, Fin.ext_iff]
        split_ifs <;> first | (exfalso; omega) | simp
      · simp [hcond]
    · by_cases hcond : Order.succ j = a ∧ j = b
      · rcases hcond with ⟨rfl, rfl⟩; simp only [typeCWeight, hsucc, Fin.ext_iff]
        split_ifs <;> first | (exfalso; omega) | simp
      · simp [hcond]

private lemma typeCGradeDeriv_simpleF [CharZero K] (m : ℕ)
    (i j : Fin (m + 1)) (hi : i.1 < m) :
    typeCGradeDeriv K (i.1 + 1) (spCast K (TauCeti.SpStd.rootGenerator m (.inr j))) =
      (if j = i then (-1 : K) else 0) • spCast K (TauCeti.SpStd.rootGenerator m (.inr j)) := by
  apply Subtype.ext; ext a b
  rw [typeCGradeDeriv_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
  simp only [spCast, Matrix.map_apply, TauCeti.SpStd.val_rootGenerator_inr]
  by_cases hj : j = Fin.last m
  · subst hj
    have hne : Fin.last m ≠ i := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    rw [TauCeti.SpStd.negativeRootMatrix_last]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [Matrix.single_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
        and_false, ↓reduceIte, map_zero, mul_zero, hne]
    by_cases hcond : Fin.last m = a ∧ Fin.last m = b
    · rcases hcond with ⟨rfl, rfl⟩; simp [typeCWeight, show ¬ m < i.1 + 1 by omega]
    · simp [hcond]
  · rw [TauCeti.SpStd.negativeRootMatrix_of_ne_last m j hj]
    have hsucc : (Order.succ j).1 = j.1 + 1 :=
      Fin.val_orderSucc_of_lt (by have := Fin.val_lt_last hj; omega)
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [Matrix.sub_apply, Matrix.single_apply, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, false_and, and_false, ↓reduceIte, sub_zero, zero_sub, map_zero, mul_zero]
    · by_cases hcond : Order.succ j = a ∧ j = b
      · rcases hcond with ⟨rfl, rfl⟩; simp only [typeCWeight, hsucc, Fin.ext_iff]
        split_ifs <;> first | (exfalso; omega) | simp
      · simp [hcond]
    · by_cases hcond : j = a ∧ Order.succ j = b
      · rcases hcond with ⟨rfl, rfl⟩; simp only [typeCWeight, hsucc, Fin.ext_iff]
        split_ifs <;> first | (exfalso; omega) | simp
      · simp [hcond]

private lemma typeC_mem_gradeSubmodule_iff [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.C (m + 1)).Valid)
    (i : Fin (DynkinType.C (m + 1)).rank) (hi : i.1 < m) (k : ℤ)
    (x : K ⊗[ℚ] (DynkinType.C (m + 1)).lieAlgebra ht) :
    x ∈ gradeSubmodule (.C (m + 1)) ht i k K ↔
      ∀ a b, typeCWeight (i.1 + 1) a - typeCWeight (i.1 + 1) b ≠ k →
        (typeCLieEquiv K m ht x).1 a b = 0 := by
  have hder := mem_gradeSubmodule_iff_deriv K (typeCLieEquiv K m ht) i
    (typeCGradeDeriv K (i.1 + 1)) (typeCGradeDeriv_lie K (i.1 + 1))
    (fun j ↦ by rw [typeCLieEquiv_e]; exact typeCGradeDeriv_simpleE K m i j hi)
    (fun j ↦ by rw [typeCLieEquiv_f]; exact typeCGradeDeriv_simpleF K m i j hi) k x
  rw [hder]
  constructor
  · intro h a b hne
    have hab := congrArg (fun M : TypeCMat (m + 1) K ↦ M.1 a b) h
    rw [typeCGradeDeriv_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at hab
    have hsub : (((typeCWeight (i.1 + 1) a - typeCWeight (i.1 + 1) b : ℤ) : K) - (k : K)) *
        (typeCLieEquiv K m ht x).1 a b = 0 := by linear_combination hab
    have hcz : ((typeCWeight (i.1 + 1) a - typeCWeight (i.1 + 1) b : ℤ) : K) - (k : K) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hne)
    exact (mul_eq_zero.mp hsub).resolve_left hcz
  · intro h
    apply Subtype.ext; ext a b
    rw [typeCGradeDeriv_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
    by_cases hEq : typeCWeight (i.1 + 1) a - typeCWeight (i.1 + 1) b = k
    · rw [hEq]
    · rw [h a b hEq, mul_zero, mul_zero]

private lemma typeC_mem_levi_iff [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.C (m + 1)).Valid)
    (i : Fin (DynkinType.C (m + 1)).rank) (hi : i.1 < m)
    (x : K ⊗[ℚ] (DynkinType.C (m + 1)).lieAlgebra ht) :
    x ∈ leviSubalgebra (.C (m + 1)) ht i K ↔
      ∀ a b, typeCWeight (i.1 + 1) a ≠ typeCWeight (i.1 + 1) b →
        (typeCLieEquiv K m ht x).1 a b = 0 := by
  rw [mem_leviSubalgebra_iff_mem_gradeSubmodule_zero, typeC_mem_gradeSubmodule_iff K m ht i hi 0]
  simp only [sub_ne_zero]

private lemma typeC_fiveGrading [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.C (m + 1)).Valid)
    (i : Fin (DynkinType.C (m + 1)).rank) (hi : i.1 < m)
    (γ : Fin (DynkinType.C (m + 1)).numRoots) :
    |rootCoord (.C (m + 1)) ht γ i| ≤ 2 := by
  obtain ⟨v, hv_ne, hv_ev⟩ := exists_ne_zero_deriv_eq_rootCoord K (typeCLieEquiv K m ht) i
    (typeCGradeDeriv K (i.1 + 1)) (typeCGradeDeriv_lie K (i.1 + 1))
    (fun j ↦ by rw [typeCLieEquiv_e]; exact typeCGradeDeriv_simpleE K m i j hi)
    (fun j ↦ by rw [typeCLieEquiv_f]; exact typeCGradeDeriv_simpleF K m i j hi) γ
  obtain ⟨a, b, hab⟩ : ∃ a b, v.1 a b ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (Subtype.ext (Matrix.ext hall))
  have heq := congrArg (fun M : TypeCMat (m + 1) K ↦ M.1 a b) hv_ev
  rw [typeCGradeDeriv_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at heq
  have hc : ((typeCWeight (i.1 + 1) a - typeCWeight (i.1 + 1) b : ℤ) : K) =
      (rootCoord (.C (m + 1)) ht γ i : K) := mul_right_cancel₀ hab heq
  have hcz : typeCWeight (i.1 + 1) a - typeCWeight (i.1 + 1) b =
      rootCoord (.C (m + 1)) ht γ i := by exact_mod_cast hc
  rw [← hcz]
  have hwa : |typeCWeight (i.1 + 1) a| ≤ 1 := by
    rcases a with a | a <;> simp only [typeCWeight] <;> split_ifs <;> norm_num
  have hwb : |typeCWeight (i.1 + 1) b| ≤ 1 := by
    rcases b with b | b <;> simp only [typeCWeight] <;> split_ifs <;> norm_num
  rw [abs_le] at hwa hwb ⊢; omega

private lemma typeCLieEquiv_apply_sum [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.C (m + 1)).Valid)
    (x : K ⊗[ℚ] (DynkinType.C (m + 1)).lieAlgebra ht) (a b : Fin (m + 1) ⊕ Fin (m + 1)) :
    (typeCLieEquiv K m ht x).1 a b =
      ∑ idx, ((chevalleyLieBasis (.C (m + 1)) ht).baseChange K).repr x idx *
        (typeCLieEquiv K m ht (((chevalleyLieBasis (.C (m + 1)) ht).baseChange K) idx)).1 a b := by
  let b0 := (chevalleyLieBasis (.C (m + 1)) ht).baseChange K
  let ev : TypeCMat (m + 1) K →ₗ[K] K :=
    { toFun := fun M ↦ M.1 a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  change ev (typeCLieEquiv K m ht x) = _
  conv_lhs => rw [← b0.sum_repr x]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [map_smul, map_smul]; rfl

private lemma typeC_mem_negUnipotent_iff [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.C (m + 1)).Valid)
    (i : Fin (DynkinType.C (m + 1)).rank) (hi : i.1 < m)
    (x : K ⊗[ℚ] (DynkinType.C (m + 1)).lieAlgebra ht) :
    x ∈ negUnipotentSubmodule (.C (m + 1)) ht ({i}ᶜ) K ↔
      ∀ a b, 0 ≤ typeCWeight (i.1 + 1) a - typeCWeight (i.1 + 1) b →
        (typeCLieEquiv K m ht x).1 a b = 0 := by
  let φ := typeCLieEquiv K m ht
  constructor
  · intro hx a b hge
    let b0 := (chevalleyLieBasis (.C (m + 1)) ht).baseChange K
    obtain ⟨hinl, hinr⟩ := (mem_negUnipotentSubmodule_iff K ({i}ᶜ) x).mp hx
    rw [typeCLieEquiv_apply_sum K m ht x a b]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    cases idx with
    | inl j => rw [hinl j, zero_mul]
    | inr γ =>
      by_cases hγ : γ ∈ parabolicRoots (.C (m + 1)) ht ({i}ᶜ)
      · rw [hinr γ hγ, zero_mul]
      · have hlt : rootCoord (.C (m + 1)) ht γ i < 0 := by
          by_contra hge'; push Not at hge'; apply hγ; rw [mem_parabolicRoots]; intro j hj
          rwa [show j = i by
            simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] using hj]
        have hmem : b0 (.inr γ) ∈ gradeSubmodule (.C (m + 1)) ht i
            (rootCoord (.C (m + 1)) ht γ i) K := by
          rw [show b0 (.inr γ) = (1 : K) ⊗ₜ[ℚ] (DynkinType.C (m + 1)).chevalleySystem ht γ by
            rw [Module.Basis.baseChange_apply, chevalleyLieBasis_inr]]
          exact one_tmul_chevalleySystem_mem_gradeSubmodule K rfl
        rw [((typeC_mem_gradeSubmodule_iff K m ht i hi _ _).mp hmem) a b (by omega), mul_zero]
  · intro hneg
    let p := i.1 + 1
    let X : TypeCMat (m + 1) K := φ x
    have hXsp := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
    let fmat (k : ℤ) : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) K :=
      Matrix.of fun a b ↦ if typeCWeight p a - typeCWeight p b = k then X.1 a b else 0
    have hfmem (k : ℤ) : fmat k ∈ TypeCMat (m + 1) K := by
      rw [TypeCMat, Matrix.mem_symplecticLieAlgebra_iff]
      refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
      · simp only [fmat, Matrix.of_apply, typeCWeight]
        have hsym : (if a.1 < p then (1 : ℤ) else 0) - (if b.1 < p then -1 else 0) =
            (if b.1 < p then 1 else 0) - (if a.1 < p then -1 else 0) := by split_ifs <;> omega
        simp only [hsym, hXsp.1 a b]; rfl
      · simp only [fmat, Matrix.of_apply, typeCWeight]
        have hsym : (if a.1 < p then (-1 : ℤ) else 0) - (if b.1 < p then 1 else 0) =
            (if b.1 < p then -1 else 0) - (if a.1 < p then 1 else 0) := by split_ifs <;> omega
        simp only [hsym, hXsp.2.1 a b]; rfl
      · simp only [fmat, Matrix.of_apply, typeCWeight]
        have hsym : (if a.1 < p then (-1 : ℤ) else 0) - (if b.1 < p then -1 else 0) =
            (if b.1 < p then 1 else 0) - (if a.1 < p then 1 else 0) := by split_ifs <;> omega
        simp only [hsym, hXsp.2.2 a b]; split_ifs <;> simp
    let X1 : TypeCMat (m + 1) K := ⟨fmat (-1), hfmem (-1)⟩
    let X2 : TypeCMat (m + 1) K := ⟨fmat (-2), hfmem (-2)⟩
    have hx_eq : x = φ.symm X1 + φ.symm X2 := by
      apply φ.injective
      change φ x = φ (φ.symm X1 + φ.symm X2)
      rw [map_add, φ.apply_symm_apply, φ.apply_symm_apply]
      apply Subtype.ext; ext a b
      change X.1 a b = fmat (-1) a b + fmat (-2) a b
      have hwa : |typeCWeight p a| ≤ 1 := by
        rcases a with a | a <;> simp only [typeCWeight] <;> split_ifs <;> norm_num
      have hwb : |typeCWeight p b| ≤ 1 := by
        rcases b with b | b <;> simp only [typeCWeight] <;> split_ifs <;> norm_num
      rw [abs_le] at hwa hwb; simp only [fmat, Matrix.of_apply]
      split_ifs with h1 h2
      · exfalso; omega
      · rw [add_zero]
      · rw [zero_add]
      · rw [add_zero]; exact hneg a b (by change 0 ≤ typeCWeight p a - typeCWeight p b; omega)
    have hmem1 : φ.symm X1 ∈ gradeSubmodule (.C (m + 1)) ht i (-1) K :=
      (typeC_mem_gradeSubmodule_iff K m ht i hi (-1) _).mpr fun a b hne ↦ by
        change (φ (φ.symm X1)).1 a b = 0; rw [φ.apply_symm_apply]; simp [X1, fmat, p, hne]
    have hmem2 : φ.symm X2 ∈ gradeSubmodule (.C (m + 1)) ht i (-2) K :=
      (typeC_mem_gradeSubmodule_iff K m ht i hi (-2) _).mpr fun a b hne ↦ by
        change (φ (φ.symm X2)).1 a b = 0; rw [φ.apply_symm_apply]; simp [X2, fmat, p, hne]
    rw [hx_eq]
    exact Submodule.add_mem _ (gradeSubmodule_le_negUnipotent K (by omega) hmem1)
      (gradeSubmodule_le_negUnipotent K (by omega) hmem2)

end TypeCCarrier

/-! ### Section 2: Node $p = l$ (3-Grading, $n = 3$ Positive and $n \ge 4$ Dimension Bound) -/

section TypeCNodeLast

variable (K : Type u) [Field K]

private def typeCLastWt {l : ℕ} : Fin l ⊕ Fin l → K
  | .inl _ => (2⁻¹ : K)
  | .inr _ => -(2⁻¹ : K)

private def typeCLastDiff {l : ℕ} : Fin l ⊕ Fin l → Fin l ⊕ Fin l → ℤ
  | .inl _, .inl _ => 0
  | .inr _, .inr _ => 0
  | .inl _, .inr _ => 1
  | .inr _, .inl _ => -1

private lemma typeCLastWt_sub [CharZero K] {l : ℕ} (a b : Fin l ⊕ Fin l) :
    typeCLastWt K a - typeCLastWt K b = (typeCLastDiff a b : K) := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [typeCLastWt, typeCLastDiff, Int.cast_zero, Int.cast_one, Int.cast_neg] <;>
    norm_num

private def typeCLastElem (l : ℕ) : TypeCMat l K :=
  mkTypeC K ((2⁻¹ : K) • (1 : Matrix (Fin l) (Fin l) K)) 0 0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private def typeCLastDeriv (l : ℕ) : TypeCMat l K →ₗ[K] TypeCMat l K :=
  LieAlgebra.ad K (TypeCMat l K) (typeCLastElem K l)

private lemma typeCLastDeriv_lie (l : ℕ) (X Y : TypeCMat l K) :
    typeCLastDeriv K l ⁅X, Y⁆ = ⁅typeCLastDeriv K l X, Y⁆ + ⁅X, typeCLastDeriv K l Y⁆ := by
  simp only [typeCLastDeriv, LieAlgebra.ad_apply, lie_lie]; abel

private lemma typeCLastDeriv_apply [CharZero K] {l : ℕ} (X : TypeCMat l K)
    (a b : Fin l ⊕ Fin l) :
    (typeCLastDeriv K l X).1 a b = (typeCLastDiff a b : K) * X.1 a b := by
  have h := diag_lie_apply K (typeCLastWt K) (typeCLastElem K l) ?_ X a b
  · simpa only [typeCLastDeriv, LieAlgebra.ad_apply, typeCLastWt_sub] using h
  · intro c d
    rcases c with c | c <;> rcases d with d | d <;>
      simp only [typeCLastElem, mkTypeC, mkTypeCMatrix, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, smul_eq_mul, typeCLastWt, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        ↓reduceIte]
    · split_ifs <;> simp
    · by_cases hcd : c = d
      · subst hcd; simp
      · simp [hcd, Ne.symm hcd]

private lemma typeCLastDeriv_simpleE [CharZero K] (m : ℕ)
    (j : Fin (DynkinType.C (m + 1)).rank) :
    typeCLastDeriv K (m + 1) (spCast K (TauCeti.SpStd.rootGenerator m (.inl j))) =
      (if j = cLast m then (1 : K) else 0) •
        spCast K (TauCeti.SpStd.rootGenerator m (.inl j)) := by
  apply Subtype.ext; ext a b
  rw [typeCLastDeriv_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
  simp only [spCast, Matrix.map_apply]
  let j' : Fin (m + 1) := j
  rw [show (TauCeti.SpStd.rootGenerator m (.inl j)).1 = TauCeti.SpStd.positiveRootMatrix m j' from
    TauCeti.SpStd.val_rootGenerator_inl m j']
  by_cases hj : j' = Fin.last m
  · have hEq : j = cLast m := Fin.ext (by simpa [cLast, j'] using congrArg Fin.val hj)
    rw [hj, TauCeti.SpStd.positiveRootMatrix_last]; simp only [hEq, ↓reduceIte]
    rcases a with a | a <;> rcases b with b | b <;> simp [typeCLastDiff, Matrix.single_apply]
  · have hne : j ≠ cLast m := fun h ↦ hj (Fin.ext (by simpa [cLast, j'] using congrArg Fin.val h))
    rw [TauCeti.SpStd.positiveRootMatrix_of_ne_last m j' hj]; simp only [hne, ↓reduceIte]
    rcases a with a | a <;> rcases b with b | b <;> simp [typeCLastDiff, Matrix.single_apply]

private lemma typeCLastDeriv_simpleF [CharZero K] (m : ℕ)
    (j : Fin (DynkinType.C (m + 1)).rank) :
    typeCLastDeriv K (m + 1) (spCast K (TauCeti.SpStd.rootGenerator m (.inr j))) =
      (if j = cLast m then (-1 : K) else 0) •
        spCast K (TauCeti.SpStd.rootGenerator m (.inr j)) := by
  apply Subtype.ext; ext a b
  rw [typeCLastDeriv_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
  simp only [spCast, Matrix.map_apply]
  let j' : Fin (m + 1) := j
  rw [show (TauCeti.SpStd.rootGenerator m (.inr j)).1 = TauCeti.SpStd.negativeRootMatrix m j' from
    TauCeti.SpStd.val_rootGenerator_inr m j']
  by_cases hj : j' = Fin.last m
  · have hEq : j = cLast m := Fin.ext (by simpa [cLast, j'] using congrArg Fin.val hj)
    rw [hj, TauCeti.SpStd.negativeRootMatrix_last]; simp only [hEq, ↓reduceIte]
    rcases a with a | a <;> rcases b with b | b <;> simp [typeCLastDiff, Matrix.single_apply]
  · have hne : j ≠ cLast m := fun h ↦ hj (Fin.ext (by simpa [cLast, j'] using congrArg Fin.val h))
    rw [TauCeti.SpStd.negativeRootMatrix_of_ne_last m j' hj]; simp only [hne, ↓reduceIte]
    rcases a with a | a <;> rcases b with b | b <;> simp [typeCLastDiff, Matrix.single_apply]

private lemma typeC_last_mem_grade_iff [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.C (m + 1)).Valid)
    (k : ℤ) (x : K ⊗[ℚ] (DynkinType.C (m + 1)).lieAlgebra ht) :
    x ∈ gradeSubmodule (.C (m + 1)) ht (cLast m) k K ↔
      ∀ a b, typeCLastDiff a b ≠ k → (typeCLieEquiv K m ht x).1 a b = 0 := by
  have hder := mem_gradeSubmodule_iff_deriv K (typeCLieEquiv K m ht) (cLast m)
    (typeCLastDeriv K (m + 1)) (typeCLastDeriv_lie K (m + 1))
    (fun j ↦ by rw [typeCLieEquiv_e]; exact typeCLastDeriv_simpleE K m j)
    (fun j ↦ by rw [typeCLieEquiv_f]; exact typeCLastDeriv_simpleF K m j) k x
  rw [hder]
  constructor
  · intro h a b hne
    have hab := congrArg (fun M : TypeCMat (m + 1) K ↦ M.1 a b) h
    rw [typeCLastDeriv_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at hab
    have hsub : ((typeCLastDiff a b - k : ℤ) : K) * (typeCLieEquiv K m ht x).1 a b = 0 := by
      push_cast; linear_combination hab
    have hcz : ((typeCLastDiff a b - k : ℤ) : K) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    exact (mul_eq_zero.mp hsub).resolve_left hcz
  · intro h
    apply Subtype.ext; ext a b
    rw [typeCLastDeriv_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
    by_cases hEq : typeCLastDiff a b = k
    · rw [hEq]
    · rw [h a b hEq, mul_zero, mul_zero]

private lemma typeC_threeGrading_last [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.C (m + 1)).Valid)
    (γ : Fin (DynkinType.C (m + 1)).numRoots) :
    |rootCoord (.C (m + 1)) ht γ (cLast m)| ≤ 1 := by
  obtain ⟨v, hv_ne, hv_ev⟩ := exists_ne_zero_deriv_eq_rootCoord K (typeCLieEquiv K m ht) (cLast m)
    (typeCLastDeriv K (m + 1)) (typeCLastDeriv_lie K (m + 1))
    (fun j ↦ by rw [typeCLieEquiv_e]; exact typeCLastDeriv_simpleE K m j)
    (fun j ↦ by rw [typeCLieEquiv_f]; exact typeCLastDeriv_simpleF K m j) γ
  obtain ⟨a, b, hab⟩ : ∃ a b, v.1 a b ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (Subtype.ext (Matrix.ext hall))
  have heq := congrArg (fun M : TypeCMat (m + 1) K ↦ M.1 a b) hv_ev
  rw [typeCLastDeriv_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at heq
  have hc : (typeCLastDiff a b : K) = (rootCoord (.C (m + 1)) ht γ (cLast m) : K) :=
    mul_right_cancel₀ hab heq
  rw [← (show typeCLastDiff a b = rootCoord (.C (m + 1)) ht γ (cLast m) by exact_mod_cast hc)]
  rcases a with a | a <;> rcases b with b | b <;> simp [typeCLastDiff]

private lemma typeC_nodeLast_three [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.C (m + 1)).Valid)
    (D : DynkinType.ChevalleyDatum (.C (m + 1)) ht) :
    IsGenericallyTransitiveOnFlag D K ({cLast m}ᶜ) 3 := by
  let φ := typeCLieEquiv K m ht
  let X0 : TypeCMat (m + 1) K := mkTypeC K 0 0 1 (fun _ _ ↦ rfl)
    (fun a b ↦ by simp [Matrix.one_apply, eq_comm])
  have hX0_mem : φ.symm X0 ∈ gradeSubmodule (.C (m + 1)) ht (cLast m) (-1) K := by
    rw [typeC_last_mem_grade_iff]
    intro a b hne; rw [φ.apply_symm_apply]
    rcases a with a | a <;> rcases b with b | b <;>
      simp [X0, mkTypeC, mkTypeCMatrix, typeCLastDiff] at hne ⊢
  refine isGenericallyTransitiveOnFlag_of_threeGrading_levi_surjective K D
    (typeC_threeGrading_last K m ht) (typeC_hself ht (cLast m)) (r := 1)
    (fun _ ↦ ⟨φ.symm X0, hX0_mem⟩) ?_
  intro Y
  let M : TypeCMat (m + 1) K := φ (Y 0).1
  have hM_grade := (typeC_last_mem_grade_iff K m ht (-1) (Y 0).1).mp (Y 0).2
  have hMsp := (Matrix.mem_symplecticLieAlgebra_iff M.1).mp M.2
  let S : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun a b ↦ M.1 (.inr a) (.inl b)
  let H : TypeCMat (m + 1) K := mkTypeC K (-(2⁻¹ : K) • S) 0 0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hH_levi : φ.symm H ∈ leviSubalgebra (.C (m + 1)) ht (cLast m) K := by
    rw [mem_leviSubalgebra_iff_mem_gradeSubmodule_zero, typeC_last_mem_grade_iff]
    intro a b hne; rw [φ.apply_symm_apply]
    rcases a with a | a <;> rcases b with b | b <;>
      simp [H, mkTypeC, mkTypeCMatrix, typeCLastDiff] at hne ⊢
  refine ⟨⟨φ.symm H, hH_levi⟩, funext fun k ↦ Subtype.ext ?_⟩
  rw [Fin.eq_zero k]; apply φ.injective
  change φ ⁅φ.symm H, φ.symm X0⁆ = M
  rw [φ.map_lie, φ.apply_symm_apply, φ.apply_symm_apply]
  have hbr (a b : Fin (m + 1) ⊕ Fin (m + 1)) : ⁅H, X0⁆.1 a b =
      ∑ c, H.1 a c * X0.1 c b - ∑ c, X0.1 a c * H.1 c b := rfl
  apply Subtype.ext; ext (a | a) (b | b)
  · rw [hbr, hM_grade (.inl a) (.inl b) (by simp [typeCLastDiff])]
    simp [H, X0, mkTypeC, mkTypeCMatrix, Fintype.sum_sum_type]
  · rw [hbr, hM_grade (.inl a) (.inr b) (by simp [typeCLastDiff])]
    simp [H, X0, mkTypeC, mkTypeCMatrix, Fintype.sum_sum_type]
  · rw [hbr]
    simp only [H, X0, mkTypeC, mkTypeCMatrix, S, Fintype.sum_sum_type, Matrix.zero_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_ite, ite_mul,
      mul_one, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hMsp.2.1 b a]
    ring
  · rw [hbr, hM_grade (.inr a) (.inr b) (by simp [typeCLastDiff])]
    simp [H, X0, mkTypeC, mkTypeCMatrix, Fintype.sum_sum_type]

private lemma typeC_nodeLast_not_four [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.C (m + 1)).Valid)
    (D : DynkinType.ChevalleyDatum (.C (m + 1)) ht) :
    ¬ IsGenericallyTransitiveOnFlag D K ({cLast m}ᶜ) 4 := by
  intro hgen
  have hdim := dim_bound_of_isGenericallyTransitiveOnFlag D K ({cLast m}ᶜ) 4 hgen
  let φ := typeCLieEquiv K m ht
  let negSub : Submodule K (TypeCMat (m + 1) K) :=
    { carrier := {X | ∀ a b, typeCLastDiff a b ≠ -1 → X.1 a b = 0}
      zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun hx hy a b hne ↦ by
        rw [AddSubmonoid.coe_add, Matrix.add_apply, hx a b hne, hy a b hne, add_zero]
      smul_mem' := fun c _ hx a b hne ↦ by
        rw [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, hx a b hne, mul_zero] }
  have hmem : ∀ x, x ∈ negUnipotentSubmodule (.C (m + 1)) ht ({cLast m}ᶜ) K ↔ φ x ∈ negSub := by
    intro x
    constructor
    · intro hx a b hne
      let b0 := (chevalleyLieBasis (.C (m + 1)) ht).baseChange K
      obtain ⟨hinl, hinr⟩ := (mem_negUnipotentSubmodule_iff K ({cLast m}ᶜ) x).mp hx
      rw [typeCLieEquiv_apply_sum K m ht x a b]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      cases idx with
      | inl j => rw [hinl j, zero_mul]
      | inr γ =>
        by_cases hγ : γ ∈ parabolicRoots (.C (m + 1)) ht ({cLast m}ᶜ)
        · rw [hinr γ hγ, zero_mul]
        · have hlt : rootCoord (.C (m + 1)) ht γ (cLast m) < 0 := by
            by_contra hge'; push Not at hge'; apply hγ; rw [mem_parabolicRoots]; intro j hj
            rwa [show j = cLast m by
              simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] using hj]
          have h3 := typeC_threeGrading_last K m ht γ; rw [abs_le] at h3
          have hmem' : b0 (.inr γ) ∈ gradeSubmodule (.C (m + 1)) ht (cLast m) (-1) K := by
            rw [show b0 (.inr γ) = (1 : K) ⊗ₜ[ℚ] (DynkinType.C (m + 1)).chevalleySystem ht γ by
              rw [Module.Basis.baseChange_apply, chevalleyLieBasis_inr]]
            exact one_tmul_chevalleySystem_mem_gradeSubmodule K (by omega)
          rw [((typeC_last_mem_grade_iff K m ht (-1) _).mp hmem') a b hne, mul_zero]
    · intro hx
      exact gradeSubmodule_le_negUnipotent K (by omega)
        ((typeC_last_mem_grade_iff K m ht (-1) x).mpr hx)
  let eW : negSub ≃ₗ[K] (Sym2 (Fin (m + 1)) → K) :=
    { toFun := fun X ↦ Sym2.lift ⟨fun a b ↦ X.1.1 (.inr a) (.inl b),
        fun a b ↦ ((Matrix.mem_symplecticLieAlgebra_iff X.1.1).mp X.1.2).2.1 a b⟩
      map_add' := fun _ _ ↦ funext (Sym2.ind fun _ _ ↦ rfl)
      map_smul' := fun _ _ ↦ funext (Sym2.ind fun _ _ ↦ rfl)
      invFun := fun f ↦
        ⟨mkTypeC K 0 0 (Matrix.of fun a b ↦ f s(a, b)) (fun _ _ ↦ rfl)
          (fun a b ↦ congrArg f Sym2.eq_swap), fun a b hne ↦ by
            rcases a with a | a <;> rcases b with b | b <;>
              simp [mkTypeC, mkTypeCMatrix, typeCLastDiff] at hne ⊢⟩
      left_inv := fun X ↦ Subtype.ext (Subtype.ext (by
        ext (a | a) (b | b)
        · exact (X.2 (.inl a) (.inl b) (by simp [typeCLastDiff])).symm
        · exact (X.2 (.inl a) (.inr b) (by simp [typeCLastDiff])).symm
        · rfl
        · simp only [mkTypeC, mkTypeCMatrix, Matrix.zero_apply, neg_zero]
          exact (X.2 (.inr a) (.inr b) (by simp [typeCLastDiff])).symm))
      right_inv := fun _ ↦ funext (Sym2.ind fun _ _ ↦ rfl) }
  have hcard : Nat.card {γ : Fin (DynkinType.C (m + 1)).numRoots //
      γ ∉ parabolicRoots (.C (m + 1)) ht ({cLast m}ᶜ)} = Nat.choose (m + 2) 2 := by
    rw [card_not_mem_parabolicRoots_eq_finrank_of_equiv K φ (cLast m) negSub hmem,
      eW.finrank_eq, Module.finrank_pi, Sym2.card, Fintype.card_fin]
  rw [hcard, DynkinType.rank_C, DynkinType.numRoots_C] at hdim
  have hdvd : 2 ∣ (m + 2) * (m + 1) := by
    simpa [mul_comm] using (Nat.even_mul_succ_self (m + 1)).two_dvd
  have hch : 2 * Nat.choose (m + 2) 2 = (m + 2) * (m + 1) := by
    rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega]; exact Nat.mul_div_cancel' hdvd
  nlinarith

end TypeCNodeLast

/-! ### Section 3: Shared 5-Grading Equivariant Block Machinery (`1 ≤ p ≤ l - 1`) -/

section TypeCFiveGradingBlocks

variable (K : Type u) [Field K]

private abbrev TypeCZeroIdx (l p : ℕ) := Fin (l - p) ⊕ Fin (l - p)

private def typeCIotaP {l p : ℕ} (hpl : p < l) (k : Fin p) : Fin l := ⟨k.1, by omega⟩

private def typeCIotaQ {l p : ℕ} (hpl : p < l) : TypeCZeroIdx l p → Fin l ⊕ Fin l
  | .inl r => .inl ⟨p + r.1, by omega⟩
  | .inr r => .inr ⟨p + r.1, by omega⟩

private lemma typeCWeight_sum_of_eq {l p : ℕ} (hpl : p < l) (f : Fin l ⊕ Fin l → K) :
    ((∀ c, typeCWeight p c ≠ -1 → f c = 0) →
        ∑ c, f c = ∑ k : Fin p, f (.inr (typeCIotaP hpl k))) ∧
    ((∀ c, typeCWeight p c ≠ 1 → f c = 0) →
        ∑ c, f c = ∑ k : Fin p, f (.inl (typeCIotaP hpl k))) ∧
    ((∀ c, typeCWeight p c ≠ 0 → f c = 0) →
        ∑ c, f c = ∑ q : TypeCZeroIdx l p, f (typeCIotaQ hpl q)) := by
  have hfin (g : Fin l → K) :
      ∑ k : Fin l, g k =
        (∑ k : Fin p, g (typeCIotaP hpl k)) + ∑ r : Fin (l - p), g ⟨p + r.1, by omega⟩ := by
    let e : Fin p ⊕ Fin (l - p) ≃ Fin l :=
      { toFun := Sum.elim (typeCIotaP hpl) fun r ↦ ⟨p + r.1, by omega⟩
        invFun := fun k ↦ if h : k.1 < p then .inl ⟨k.1, h⟩ else .inr ⟨k.1 - p, by omega⟩
        left_inv := fun x ↦ by
          rcases x with k | r
          · simp [typeCIotaP, k.2]
          · simp [show ¬ p + r.1 < p by omega]
        right_inv := fun k ↦ by
          by_cases h : k.1 < p
          · simp [h, typeCIotaP]
          · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]; rfl
  have hsplit : ∑ c, f c =
      (∑ r : Fin (l - p), f (.inl ⟨p + r.1, by omega⟩) +
        ∑ r : Fin (l - p), f (.inr ⟨p + r.1, by omega⟩)) +
      (∑ k : Fin p, f (.inl (typeCIotaP hpl k))) +
      (∑ k : Fin p, f (.inr (typeCIotaP hpl k))) := by
    simp only [Fintype.sum_sum_type, hfin]; ring
  have hq : ∑ q : TypeCZeroIdx l p, f (typeCIotaQ hpl q) =
      ∑ r : Fin (l - p), f (.inl ⟨p + r.1, by omega⟩) +
        ∑ r : Fin (l - p), f (.inr ⟨p + r.1, by omega⟩) := by
    simp only [TypeCZeroIdx, typeCIotaQ, Fintype.sum_sum_type]
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have h1 : ∑ r : Fin (l - p), f (.inl ⟨p + r.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ hf _ (by simp [typeCWeight])
    have h2 : ∑ r : Fin (l - p), f (.inr ⟨p + r.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ hf _ (by simp [typeCWeight])
    have h3 : ∑ k : Fin p, f (.inl (typeCIotaP hpl k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hf _ (by simp [typeCWeight, typeCIotaP, k.2])
    rw [hsplit, h1, h2, h3]; ring
  · have h1 : ∑ r : Fin (l - p), f (.inl ⟨p + r.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ hf _ (by simp [typeCWeight])
    have h2 : ∑ r : Fin (l - p), f (.inr ⟨p + r.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ hf _ (by simp [typeCWeight])
    have h3 : ∑ k : Fin p, f (.inr (typeCIotaP hpl k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hf _ (by simp [typeCWeight, typeCIotaP, k.2])
    rw [hsplit, h1, h2, h3]; ring
  · have h1 : ∑ k : Fin p, f (.inl (typeCIotaP hpl k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hf _ (by simp [typeCWeight, typeCIotaP, k.2])
    have h2 : ∑ k : Fin p, f (.inr (typeCIotaP hpl k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hf _ (by simp [typeCWeight, typeCIotaP, k.2])
    rw [hsplit, hq, h1, h2]; ring

private noncomputable def typeCVField [CharZero K]
    {m r d : ℕ} {ht : (DynkinType.C (m + 1)).Valid} {i : Fin (DynkinType.C (m + 1)).rank}
    (e : (Fin d → K) ≃ₗ[K] negUnipotentSubmodule (.C (m + 1)) ht ({i}ᶜ) K)
    (h : leviSubalgebra (.C (m + 1)) ht i K) (x : Fin r × Fin d → K) : Fin r × Fin d → K :=
  fun q ↦ e.symm ⟨⁅h.1, (e (fun s ↦ x (q.1, s))).1⁆,
    lie_mem_negUnipotent_of_mem_levi K h.2 (e _).2⟩ q.2

private lemma typeC_fiveGrading_avoiding [IsAlgClosed K] [CharZero K]
    (m r : ℕ) (ht : (DynkinType.C (m + 1)).Valid)
    (D : DynkinType.ChevalleyDatum (.C (m + 1)) ht)
    (i : Fin (DynkinType.C (m + 1)).rank) (hlt : i.1 < m)
    (hgen : IsGenericallyTransitiveOnFlag D K ({i}ᶜ) (r + 2)) :
    ∃ (d : ℕ) (e : (Fin d → K) ≃ₗ[K] negUnipotentSubmodule (.C (m + 1)) ht ({i}ᶜ) K),
      ∀ W : MvPolynomial (Fin r × Fin d) K, W ≠ 0 →
        ∃ x : Fin r × Fin d → K, MvPolynomial.eval x W ≠ 0 ∧
          Function.Surjective
            (fun h : leviSubalgebra (.C (m + 1)) ht i K ↦ typeCVField K e h x) := by
  classical
  let l := m + 1
  let d := Fintype.card {γ : Fin (DynkinType.C l).numRoots //
    γ ∉ parabolicRoots (.C l) ht ({i}ᶜ)}
  let ord : Fin d ≃ {γ : Fin (DynkinType.C l).numRoots //
    γ ∉ parabolicRoots (.C l) ht ({i}ᶜ)} := (Fintype.equivFin _).symm
  let e : (Fin d → K) ≃ₗ[K] negUnipotentSubmodule (.C l) ht ({i}ᶜ) K :=
    LinearEquiv.ofBijective
      { toFun := negUnipotentVec K ord
        map_add' := fun c₁ c₂ ↦ Subtype.ext (by
          simp only [negUnipotentVec_val, Submodule.coe_add, Pi.add_apply, add_smul,
            Finset.sum_add_distrib])
        map_smul' := fun a c ↦ Subtype.ext (by
          simp only [negUnipotentVec_val, Submodule.coe_smul_of_tower, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]) }
      (negUnipotentVec_bijective K ord)
  refine ⟨d, e, fun W hW ↦ ?_⟩
  obtain ⟨coords, hW_ev, hsurj⟩ := exists_fiveGrading_levi_surjective_avoiding K D
    (typeC_fiveGrading K m ht i hlt) (typeC_hself ht i) ord hgen W hW
  refine ⟨fun q ↦ coords q.1 q.2, hW_ev, fun target ↦ ?_⟩
  obtain ⟨h, hh⟩ := hsurj (fun k ↦ e (fun s ↦ target (k, s)))
  refine ⟨h, funext fun q ↦ ?_⟩
  have hhk : (⟨⁅h.1, (e (fun s ↦ coords q.1 s)).1⁆,
      lie_mem_negUnipotent_of_mem_levi K h.2 (e _).2⟩ :
      negUnipotentSubmodule (.C l) ht ({i}ᶜ) K) = e (fun s ↦ target (q.1, s)) :=
    congrFun hh q.1
  change e.symm ⟨⁅h.1, (e (fun s ↦ coords q.1 s)).1⁆, _⟩ q.2 = target q
  rw [hhk, e.symm_apply_apply]

private lemma typeC_fiveGrading_blocks [CharZero K]
    (m r : ℕ) (ht : (DynkinType.C (m + 1)).Valid)
    (i : Fin (DynkinType.C (m + 1)).rank) (hlt : i.1 < m)
    (φ : (K ⊗[ℚ] (DynkinType.C (m + 1)).lieAlgebra ht) ≃ₗ⁅K⁆ TypeCMat (m + 1) K)
    (hlevi_iff : ∀ h, h ∈ leviSubalgebra (.C (m + 1)) ht i K →
      ∀ a b, typeCWeight (i.1 + 1) a ≠ typeCWeight (i.1 + 1) b → (φ h).1 a b = 0)
    {d : ℕ} (e : (Fin d → K) ≃ₗ[K] negUnipotentSubmodule (.C (m + 1)) ht ({i}ᶜ) K) :
    have hpl : i.1 + 1 < m + 1 := by omega
    ∃ (W : Fin r → Matrix (Fin (i.1 + 1)) (Fin (i.1 + 1)) (MvPolynomial (Fin r × Fin d) K))
      (V : Fin r → Matrix (Fin (i.1 + 1)) (TypeCZeroIdx (m + 1) (i.1 + 1))
        (MvPolynomial (Fin r × Fin d) K))
      (V' : Fin r → Matrix (TypeCZeroIdx (m + 1) (i.1 + 1)) (Fin (i.1 + 1))
        (MvPolynomial (Fin r × Fin d) K))
      (HL HR : leviSubalgebra (.C (m + 1)) ht i K → Matrix (Fin (i.1 + 1)) (Fin (i.1 + 1)) K)
      (HQ : leviSubalgebra (.C (m + 1)) ht i K →
        Matrix (TypeCZeroIdx (m + 1) (i.1 + 1)) (TypeCZeroIdx (m + 1) (i.1 + 1)) K),
      (∀ j x k t, MvPolynomial.eval x (W j k t) =
        (φ (e (fun s ↦ x (j, s))).1).1
          (.inr (typeCIotaP hpl k)) (.inl (typeCIotaP hpl t))) ∧
      (∀ j x k q, MvPolynomial.eval x (V j k q) =
        (φ (e (fun s ↦ x (j, s))).1).1
          (.inr (typeCIotaP hpl k)) (typeCIotaQ hpl q)) ∧
      (∀ j x q t, MvPolynomial.eval x (V' j q t) =
        (φ (e (fun s ↦ x (j, s))).1).1
          (typeCIotaQ hpl q) (.inl (typeCIotaP hpl t))) ∧
      (∀ j h x, (W j).map (dirDeriv (typeCVField K e h x) x) =
        HL h * (W j).map (MvPolynomial.eval x) - (W j).map (MvPolynomial.eval x) * HR h) ∧
      (∀ j h x, (V j).map (dirDeriv (typeCVField K e h x) x) =
        HL h * (V j).map (MvPolynomial.eval x) - (V j).map (MvPolynomial.eval x) * HQ h) ∧
      (∀ j h x, (V' j).map (dirDeriv (typeCVField K e h x) x) =
        HQ h * (V' j).map (MvPolynomial.eval x) - (V' j).map (MvPolynomial.eval x) * HR h) := by
  have hpl : i.1 + 1 < m + 1 := by omega
  let Xof (x : Fin r × Fin d → K) (j : Fin r) : TypeCMat (m + 1) K :=
    φ (e (fun s ↦ x (j, s))).1
  let entryPoly (j : Fin r) (a b : Fin (m + 1) ⊕ Fin (m + 1)) :
      MvPolynomial (Fin r × Fin d) K :=
    ∑ s : Fin d, MvPolynomial.C ((φ (e (Pi.single s 1)).1).1 a b) * MvPolynomial.X (j, s)
  have hlin_sum (c : Fin d → K) :
      φ (e c).1 = ∑ s : Fin d, c s • φ (e (Pi.single s 1)).1 := by
    have hc : c = ∑ s : Fin d, c s • Pi.single s (1 : K) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    let F : (Fin d → K) →ₗ[K] TypeCMat (m + 1) K :=
      φ.toLinearEquiv.toLinearMap.comp ((Submodule.subtype _).comp e.toLinearMap)
    change F c = ∑ s : Fin d, c s • F (Pi.single s 1)
    refine (congrArg F hc).trans ((map_sum F _ _).trans
      (Finset.sum_congr rfl fun s _ ↦ map_smul F (c s) _))
  have heval_entry (j : Fin r) (a b : Fin (m + 1) ⊕ Fin (m + 1)) (x : Fin r × Fin d → K) :
      MvPolynomial.eval x (entryPoly j a b) = (Xof x j).1 a b := by
    let ev : TypeCMat (m + 1) K →ₗ[K] K :=
      { toFun := fun M ↦ M.1 a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    change MvPolynomial.eval x (entryPoly j a b) = ev (φ (e (fun s ↦ x (j, s))).1)
    rw [hlin_sum, map_sum]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hderiv_entry (j : Fin r) (a b : Fin (m + 1) ⊕ Fin (m + 1))
      (h : leviSubalgebra (.C (m + 1)) ht i K) (x : Fin r × Fin d → K) :
      dirDeriv (typeCVField K e h x) x (entryPoly j a b) = ⁅φ h.1, Xof x j⁆.1 a b := by
    let ev : TypeCMat (m + 1) K →ₗ[K] K :=
      { toFun := fun M ↦ M.1 a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hY : φ (e (fun s ↦ typeCVField K e h x (j, s))).1 = ⁅φ h.1, Xof x j⁆ := by
      have hev : e (fun s ↦ typeCVField K e h x (j, s)) =
          ⟨⁅h.1, (e (fun s ↦ x (j, s))).1⁆, lie_mem_negUnipotent_of_mem_levi K h.2 (e _).2⟩ := by
        have hfun : (fun s ↦ typeCVField K e h x (j, s)) =
            e.symm ⟨⁅h.1, (e (fun s ↦ x (j, s))).1⁆,
              lie_mem_negUnipotent_of_mem_levi K h.2 (e _).2⟩ := rfl
        exact (congrArg e hfun).trans (e.apply_symm_apply _)
      rw [hev]; exact φ.map_lie h.1 (e (fun s ↦ x (j, s))).1
    change dirDeriv (typeCVField K e h x) x (entryPoly j a b) = ev ⁅φ h.1, Xof x j⁆
    rw [← hY, hlin_sum, map_sum]
    simp only [entryPoly, dirDeriv_sum, dirDeriv_C_mul, dirDeriv_X, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  let W (j : Fin r) : Matrix (Fin (i.1 + 1)) (Fin (i.1 + 1)) (MvPolynomial (Fin r × Fin d) K) :=
    Matrix.of fun k t ↦ entryPoly j (.inr (typeCIotaP hpl k)) (.inl (typeCIotaP hpl t))
  let V (j : Fin r) :
      Matrix (Fin (i.1 + 1)) (TypeCZeroIdx (m + 1) (i.1 + 1)) (MvPolynomial (Fin r × Fin d) K) :=
    Matrix.of fun k q ↦ entryPoly j (.inr (typeCIotaP hpl k)) (typeCIotaQ hpl q)
  let V' (j : Fin r) :
      Matrix (TypeCZeroIdx (m + 1) (i.1 + 1)) (Fin (i.1 + 1)) (MvPolynomial (Fin r × Fin d) K) :=
    Matrix.of fun q t ↦ entryPoly j (typeCIotaQ hpl q) (.inl (typeCIotaP hpl t))
  let HL (h : leviSubalgebra (.C (m + 1)) ht i K) : Matrix (Fin (i.1 + 1)) (Fin (i.1 + 1)) K :=
    Matrix.of fun a b ↦ (φ h.1).1 (.inr (typeCIotaP hpl a)) (.inr (typeCIotaP hpl b))
  let HR (h : leviSubalgebra (.C (m + 1)) ht i K) : Matrix (Fin (i.1 + 1)) (Fin (i.1 + 1)) K :=
    Matrix.of fun a b ↦ (φ h.1).1 (.inl (typeCIotaP hpl a)) (.inl (typeCIotaP hpl b))
  let HQ (h : leviSubalgebra (.C (m + 1)) ht i K) :
      Matrix (TypeCZeroIdx (m + 1) (i.1 + 1)) (TypeCZeroIdx (m + 1) (i.1 + 1)) K :=
    Matrix.of fun q₁ q₂ ↦ (φ h.1).1 (typeCIotaQ hpl q₁) (typeCIotaQ hpl q₂)
  have hbr (A B : TypeCMat (m + 1) K) : ⁅A, B⁆.1 = A.1 * B.1 - B.1 * A.1 := rfl
  have hW_neg (k : Fin (i.1 + 1)) : typeCWeight (i.1 + 1) (.inr (typeCIotaP hpl k)) = -1 := by
    simp [typeCWeight, typeCIotaP, k.2]
  have hW_pos (k : Fin (i.1 + 1)) : typeCWeight (i.1 + 1) (.inl (typeCIotaP hpl k)) = 1 := by
    simp [typeCWeight, typeCIotaP, k.2]
  have hW_zero (q : TypeCZeroIdx (m + 1) (i.1 + 1)) :
      typeCWeight (i.1 + 1) (typeCIotaQ hpl q) = 0 := by
    rcases q with q | q <;>
      simp [typeCIotaQ, typeCWeight, show ¬ i.1 + 1 + q.1 < i.1 + 1 by omega]
  refine ⟨W, V, V', HL, HR, HQ, fun j x k t ↦ heval_entry j _ _ x,
    fun j x k q ↦ heval_entry j _ _ x, fun j x q t ↦ heval_entry j _ _ x, ?_, ?_, ?_⟩
  · intro j h x; have hlevi := hlevi_iff h.1 h.2; ext k t
    simp only [Matrix.map_apply, W, Matrix.of_apply, hderiv_entry, hbr, Matrix.sub_apply,
      Matrix.mul_apply, HL, HR, heval_entry]
    exact congrArg₂ (· - ·)
      ((typeCWeight_sum_of_eq K hpl _).1 fun c hc ↦ by
        rw [hlevi _ c (by rw [hW_neg]; exact Ne.symm hc), zero_mul])
      ((typeCWeight_sum_of_eq K hpl _).2.1 fun c hc ↦ by
        rw [hlevi c _ (by rw [hW_pos]; exact hc), mul_zero])
  · intro j h x; have hlevi := hlevi_iff h.1 h.2; ext k q
    simp only [Matrix.map_apply, V, Matrix.of_apply, hderiv_entry, hbr, Matrix.sub_apply,
      Matrix.mul_apply, HL, HQ, heval_entry]
    exact congrArg₂ (· - ·)
      ((typeCWeight_sum_of_eq K hpl _).1 fun c hc ↦ by
        rw [hlevi _ c (by rw [hW_neg]; exact Ne.symm hc), zero_mul])
      ((typeCWeight_sum_of_eq K hpl _).2.2 fun c hc ↦ by
        rw [hlevi c _ (by rw [hW_zero]; exact hc), mul_zero])
  · intro j h x; have hlevi := hlevi_iff h.1 h.2; ext q t
    simp only [Matrix.map_apply, V', Matrix.of_apply, hderiv_entry, hbr, Matrix.sub_apply,
      Matrix.mul_apply, HQ, HR, heval_entry]
    exact congrArg₂ (· - ·)
      ((typeCWeight_sum_of_eq K hpl _).2.2 fun c hc ↦ by
        rw [hlevi _ c (by rw [hW_zero]; exact Ne.symm hc), zero_mul])
      ((typeCWeight_sum_of_eq K hpl _).2.1 fun c hc ↦ by
        rw [hlevi c _ (by rw [hW_pos]; exact hc), mul_zero])

end TypeCFiveGradingBlocks

/-! ### Section 4: Node $p = 1$ (5-Grading, $n = 3$ Positive and $n = 4$ Semi-Invariant) -/

section TypeCNodeOne

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

private lemma typeC_nodeOne_three (m : ℕ) (ht : (DynkinType.C (m + 1)).Valid)
    (D : DynkinType.ChevalleyDatum (.C (m + 1)) ht) :
    IsGenericallyTransitiveOnFlag D K ({cZero m}ᶜ) 3 := by
  have hm : 2 ≤ m := by have := DynkinType.valid_C.mp ht; omega
  have hlt0 : (cZero m).1 < m := by change 0 < m; omega
  let φ := typeCLieEquiv K m ht
  let i0 : Fin (m + 1) := ⟨0, by omega⟩
  let i1 : Fin (m + 1) := ⟨1, by omega⟩
  have hi0v : i0.1 = 0 := rfl
  have hi1v : i1.1 = 1 := rfl
  have hi10 : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  let X0 : TypeCMat (m + 1) K := mkTypeC K (Matrix.single i1 i0 1) 0 (Matrix.single i0 i0 1)
    (fun _ _ ↦ rfl) (fun a b ↦ by simp [Matrix.single_apply, and_comm])
  have hX0_mem : φ.symm X0 ∈ negUnipotentSubmodule (.C (m + 1)) ht ({cZero m}ᶜ) K := by
    rw [typeC_mem_negUnipotent_iff K m ht (cZero m) hlt0]
    intro a b hge; rw [φ.apply_symm_apply]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [X0, mkTypeC, mkTypeCMatrix, Matrix.single_apply, Matrix.zero_apply,
        typeCWeight, zero_add] at hge ⊢
    all_goals split_ifs at hge ⊢ <;> first | simp only [neg_zero] | (exfalso; omega)
  refine isGenericallyTransitiveOnFlag_of_fiveGrading_levi_surjective K D
    (typeC_fiveGrading K m ht (cZero m) hlt0) (typeC_hself ht (cZero m)) (r := 1)
    (fun _ ↦ ⟨φ.symm X0, hX0_mem⟩) ?_
  intro Y
  let M : TypeCMat (m + 1) K := φ (Y 0).1
  have hM_neg := (typeC_mem_negUnipotent_iff K m ht (cZero m) hlt0 (Y 0).1).mp (Y 0).2
  have hMsp := (Matrix.mem_symplecticLieAlgebra_iff M.1).mp M.2
  let t : K := -(2⁻¹ : K) * M.1 (.inr i0) (.inl i0)
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun a b ↦
    if a = i0 ∧ b = i0 then t
    else if a ≠ i0 ∧ b = i1 then M.1 (.inl a) (.inl i0) + (if a = i1 then t else 0)
    else 0
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun a b ↦
    if a = i1 ∧ b ≠ i0 then M.1 (.inr b) (.inl i0)
    else if b = i1 ∧ a ≠ i0 then M.1 (.inr a) (.inl i0)
    else 0
  have hC_sym : ∀ a b, C a b = C b a := by
    intro a b; simp only [C, Matrix.of_apply]
    by_cases ha1 : a = i1 <;> by_cases hb1 : b = i1 <;>
      by_cases ha0 : a = i0 <;> by_cases hb0 : b = i0 <;>
      simp [ha1, hb1, ha0, hb0, hi10]
  let H : TypeCMat (m + 1) K := mkTypeC K A 0 C (fun _ _ ↦ rfl) hC_sym
  have hH_levi : φ.symm H ∈ leviSubalgebra (.C (m + 1)) ht (cZero m) K := by
    rw [typeC_mem_levi_iff K m ht (cZero m) hlt0]
    intro a b hne; rw [φ.apply_symm_apply]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [H, mkTypeC, mkTypeCMatrix, A, C, Matrix.of_apply, Matrix.zero_apply,
        typeCWeight, zero_add] at hne ⊢
    all_goals split_ifs at hne ⊢ <;> first | simp only [neg_zero] | (exfalso; omega)
  refine ⟨⟨φ.symm H, hH_levi⟩, funext fun k ↦ Subtype.ext ?_⟩
  rw [Fin.eq_zero k]; apply φ.injective
  change φ ⁅φ.symm H, φ.symm X0⁆ = M
  rw [φ.map_lie, φ.apply_symm_apply, φ.apply_symm_apply]
  have hHX_neg : ∀ a b, 0 ≤ typeCWeight 1 a - typeCWeight 1 b → ⁅H, X0⁆.1 a b = 0 := by
    have hm_neg := lie_mem_negUnipotent_of_mem_levi K hH_levi hX0_mem
    have := (typeC_mem_negUnipotent_iff K m ht (cZero m) hlt0 _).mp hm_neg
    simpa only [φ, LieEquiv.map_lie, LieEquiv.apply_symm_apply] using this
  have hHXsp := (Matrix.mem_symplecticLieAlgebra_iff ⁅H, X0⁆.1).mp ⁅H, X0⁆.2
  have hbr (a b : Fin (m + 1) ⊕ Fin (m + 1)) : ⁅H, X0⁆.1 a b =
      ∑ c, H.1 a c * X0.1 c b - ∑ c, X0.1 a c * H.1 c b := rfl
  have hM_eq_inl_inl (a : Fin (m + 1)) (ha : a ≠ i0) :
      ⁅H, X0⁆.1 (.inl a) (.inl i0) = M.1 (.inl a) (.inl i0) := by
    rw [hbr]
    have hL : ∑ c, H.1 (.inl a) c * X0.1 c (.inl i0) = A a i1 := by
      simp only [Fintype.sum_sum_type, H, X0, mkTypeC, mkTypeCMatrix, Matrix.zero_apply,
        Matrix.single_apply, and_true, mul_ite, mul_one, mul_zero, ite_self,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]
    have hR : ∑ c, X0.1 (.inl a) c * H.1 c (.inl i0) = if a = i1 then t else 0 := by
      simp only [Fintype.sum_sum_type, H, X0, mkTypeC, mkTypeCMatrix, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero, Matrix.single_apply, ite_mul, one_mul]
      exact (Finset.sum_eq_single i0 (fun c _ hc ↦ by simp [hc.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [A, eq_comm])
    rw [hL, hR]; simp [A, ha]
  have hM_eq_inr_inl (a : Fin (m + 1)) :
      ⁅H, X0⁆.1 (.inr a) (.inl i0) = M.1 (.inr a) (.inl i0) := by
    rw [hbr]
    have hL : ∑ c, H.1 (.inr a) c * X0.1 c (.inl i0) = C a i1 - A i0 a := by
      simp only [Fintype.sum_sum_type, H, X0, mkTypeC, mkTypeCMatrix, Matrix.single_apply,
        and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    have hR : ∑ c, X0.1 (.inr a) c * H.1 c (.inl i0) =
        (if a = i0 then A i0 i0 else 0) - (if a = i0 then C i1 i0 else 0) := by
      simp only [Fintype.sum_sum_type, H, X0, mkTypeC, mkTypeCMatrix, Matrix.single_apply]
      by_cases ha0 : a = i0
      · subst ha0; simp [Finset.sum_ite_eq, sub_eq_add_neg]
      · simp [ha0, Ne.symm ha0]
    rw [hL, hR]
    by_cases ha0 : a = i0
    · subst ha0; simp [A, C, hi10, hi10.symm, t]; ring
    · by_cases ha1 : a = i1 <;> simp [A, C, ha0, ha1, hi10]
  have hzero (a b : Fin (m + 1) ⊕ Fin (m + 1)) (hge : 0 ≤ typeCWeight 1 a - typeCWeight 1 b) :
      ⁅H, X0⁆.1 a b = M.1 a b := by rw [hHX_neg a b hge, hM_neg a b hge]
  apply Subtype.ext; ext (a | a) (b | b)
  · by_cases hb0 : b = i0
    · subst hb0
      by_cases ha0 : a = i0
      · subst ha0; exact hzero _ _ (by simp [typeCWeight])
      · exact hM_eq_inl_inl a ha0
    · have hb_ge : ¬ b.1 < 1 := fun h ↦ hb0 (Fin.ext (by change b.1 = 0; omega))
      exact hzero _ _ (by simp [typeCWeight, hb_ge]; split_ifs <;> omega)
  · exact hzero _ _ (by simp [typeCWeight]; split_ifs <;> omega)
  · by_cases hb0 : b = i0
    · subst hb0; exact hM_eq_inr_inl a
    · by_cases ha0 : a = i0
      · subst ha0; rw [hHXsp.2.1 i0 b, hMsp.2.1 i0 b]; exact hM_eq_inr_inl b
      · have ha_ge : ¬ a.1 < 1 := fun h ↦ ha0 (Fin.ext (by change a.1 = 0; omega))
        have hb_ge : ¬ b.1 < 1 := fun h ↦ hb0 (Fin.ext (by change b.1 = 0; omega))
        exact hzero _ _ (by simp [typeCWeight, ha_ge, hb_ge])
  · rw [hHXsp.2.2 a b, hMsp.2.2 a b]
    by_cases ha0 : a = i0
    · subst ha0
      by_cases hb0 : b = i0
      · subst hb0; exact congrArg Neg.neg (hzero (.inl i0) (.inl i0) (by simp [typeCWeight]))
      · rw [hM_eq_inl_inl b hb0]
    · have ha_ge : ¬ a.1 < 1 := fun h ↦ ha0 (Fin.ext (by change a.1 = 0; omega))
      exact congrArg Neg.neg (hzero (.inl b) (.inl a) (by
        simp [typeCWeight, ha_ge]; split_ifs <;> omega))

private lemma typeC_nodeOne_not_four (m : ℕ) (ht : (DynkinType.C (m + 1)).Valid)
    (D : DynkinType.ChevalleyDatum (.C (m + 1)) ht) :
    ¬ IsGenericallyTransitiveOnFlag D K ({cZero m}ᶜ) 4 := by
  intro hgen
  have hm : 2 ≤ m := by have := DynkinType.valid_C.mp ht; omega
  have hc0 : (cZero m).1 = 0 := rfl
  have hlt0 : (cZero m).1 < m := by omega
  have hpl0 : (cZero m).1 + 1 < m + 1 := by omega
  obtain ⟨d, e, havoid⟩ := typeC_fiveGrading_avoiding K m 2 ht D (cZero m) hlt0 hgen
  obtain ⟨W, V, V', HL, HR, HQ, hWev, hVev, hV'ev, hWeq, hVeq, hV'eq⟩ :=
    typeC_fiveGrading_blocks K m 2 ht (cZero m) hlt0 (typeCLieEquiv K m ht)
      (fun h hh ↦ (typeC_mem_levi_iff K m ht (cZero m) hlt0 h).mp hh) e
  let P : MvPolynomial (Fin 2 × Fin d) K := (W 0).det
  let Q : MvPolynomial (Fin 2 × Fin d) K := (V 0 * V' 1).det
  let χ : leviSubalgebra (.C (m + 1)) ht (cZero m) K → (Fin 2 × Fin d → K) → K :=
    fun h _ ↦ (HL h).trace + (-HR h).trace
  have hP_semi (h : leviSubalgebra (.C (m + 1)) ht (cZero m) K) (x : Fin 2 × Fin d → K) :
      dirDeriv (typeCVField K e h x) x P = χ h x * MvPolynomial.eval x P := by
    refine det_semiInvariant_of_equivariant (typeCVField K e h x) x (W 0) (HL h) (-HR h) ?_
    simpa only [Matrix.mul_neg, sub_eq_add_neg] using hWeq 0 h x
  have hQ_semi (h : leviSubalgebra (.C (m + 1)) ht (cZero m) K) (x : Fin 2 × Fin d → K) :
      dirDeriv (typeCVField K e h x) x Q = χ h x * MvPolynomial.eval x Q := by
    refine det_semiInvariant_of_equivariant (typeCVField K e h x) x (V 0 * V' 1)
      (HL h) (-HR h) ?_
    have hmul := map_dirDeriv_mul_of_equivariant (typeCVField K e h x) x (V 0) (V' 1)
      (HL h) (HQ h) (HR h) (hVeq 0 h x) (hV'eq 1 h x)
    simpa only [Matrix.mul_neg, sub_eq_add_neg] using hmul
  let i0 : Fin (m + 1) := ⟨0, by omega⟩
  let i1 : Fin (m + 1) := ⟨1, by omega⟩
  have hi0v : i0.1 = 0 := rfl
  have hi1v : i1.1 = 1 := rfl
  have hmem_neg (X : TypeCMat (m + 1) K)
      (hX : ∀ a b, 0 ≤ typeCWeight 1 a - typeCWeight 1 b → X.1 a b = 0) :
      (typeCLieEquiv K m ht).symm X ∈ negUnipotentSubmodule (.C (m + 1)) ht ({cZero m}ᶜ) K := by
    rw [typeC_mem_negUnipotent_iff K m ht (cZero m) hlt0]
    intro a b hge; rw [(typeCLieEquiv K m ht).apply_symm_apply]
    exact hX a b (by simpa only [hc0, zero_add] using hge)
  let Xa0 : TypeCMat (m + 1) K := mkTypeC K 0 0 (Matrix.single i0 i0 1) (fun _ _ ↦ rfl)
    (fun a b ↦ by simp [Matrix.single_apply, and_comm])
  have hXa0 : (typeCLieEquiv K m ht).symm Xa0 ∈
      negUnipotentSubmodule (.C (m + 1)) ht ({cZero m}ᶜ) K :=
    hmem_neg Xa0 fun a b hge ↦ by
      rcases a with a | a <;> rcases b with b | b <;>
        simp only [Xa0, mkTypeC, mkTypeCMatrix, Matrix.single_apply, Matrix.zero_apply,
          typeCWeight] at hge ⊢ <;> split_ifs at hge ⊢ <;>
        first | rfl | simp only [neg_zero] | (exfalso; simp only [Fin.ext_iff, hi0v] at *; omega)
  let Xb0 : TypeCMat (m + 1) K :=
    mkTypeC K (Matrix.single i1 i0 1) 0 0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hXb0 : (typeCLieEquiv K m ht).symm Xb0 ∈
      negUnipotentSubmodule (.C (m + 1)) ht ({cZero m}ᶜ) K :=
    hmem_neg Xb0 fun a b hge ↦ by
      rcases a with a | a <;> rcases b with b | b <;>
        simp only [Xb0, mkTypeC, mkTypeCMatrix, Matrix.single_apply, Matrix.zero_apply,
          typeCWeight] at hge ⊢ <;> split_ifs at hge ⊢ <;>
        first | rfl | simp only [neg_zero] |
          (exfalso; simp only [Fin.ext_iff, hi0v, hi1v] at *; omega)
  let Xb1 : TypeCMat (m + 1) K := mkTypeC K 0 0 (Matrix.single i1 i0 1 + Matrix.single i0 i1 1)
    (fun _ _ ↦ rfl) (fun a b ↦ by simp [Matrix.single_apply, and_comm, add_comm])
  have hXb1 : (typeCLieEquiv K m ht).symm Xb1 ∈
      negUnipotentSubmodule (.C (m + 1)) ht ({cZero m}ᶜ) K :=
    hmem_neg Xb1 fun a b hge ↦ by
      rcases a with a | a <;> rcases b with b | b <;>
        simp only [Xb1, mkTypeC, mkTypeCMatrix, Matrix.add_apply, Matrix.single_apply,
          Matrix.zero_apply, typeCWeight] at hge ⊢ <;> split_ifs at hge ⊢ <;>
        first | (simp only [neg_zero, add_zero]; done) |
          (exfalso; simp only [Fin.ext_iff, hi0v, hi1v] at *; omega)
  let xa : Fin 2 × Fin d → K :=
    fun q ↦ if q.1 = 0 then e.symm ⟨(typeCLieEquiv K m ht).symm Xa0, hXa0⟩ q.2 else 0
  let xb : Fin 2 × Fin d → K := fun q ↦ if q.1 = 0
    then e.symm ⟨(typeCLieEquiv K m ht).symm Xb0, hXb0⟩ q.2
    else e.symm ⟨(typeCLieEquiv K m ht).symm Xb1, hXb1⟩ q.2
  have hXof (x : Fin 2 × Fin d → K) (k : Fin 2) (X : TypeCMat (m + 1) K)
      (hX : (typeCLieEquiv K m ht).symm X ∈ negUnipotentSubmodule (.C (m + 1)) ht ({cZero m}ᶜ) K)
      (hx : (fun s ↦ x (k, s)) = e.symm ⟨(typeCLieEquiv K m ht).symm X, hX⟩) :
      typeCLieEquiv K m ht (e (fun s ↦ x (k, s))).1 = X :=
    (congrArg (fun u : negUnipotentSubmodule (.C (m + 1)) ht ({cZero m}ᶜ) K ↦
      typeCLieEquiv K m ht u.1) ((congrArg e hx).trans (e.apply_symm_apply _))).trans
      ((typeCLieEquiv K m ht).apply_symm_apply X)
  have hXof_xa0 := hXof xa 0 Xa0 hXa0 (funext fun _ ↦ by simp [xa])
  have hXof_xb0 := hXof xb 0 Xb0 hXb0 (funext fun _ ↦ by simp [xb])
  have hXof_xb1 := hXof xb 1 Xb1 hXb1 (funext fun _ ↦ by simp [xb])
  have haP : MvPolynomial.eval xa P = 1 := by
    change MvPolynomial.eval xa (W 0).det = 1
    rw [Matrix.det_fin_one, hWev, hXof_xa0]; simp [Xa0, mkTypeC, mkTypeCMatrix, typeCIotaP, i0]
  have hbP : MvPolynomial.eval xb P = 0 := by
    change MvPolynomial.eval xb (W 0).det = 0
    rw [Matrix.det_fin_one, hWev, hXof_xb0]; simp [Xb0, mkTypeC, mkTypeCMatrix]
  have hbQ : MvPolynomial.eval xb Q = -1 := by
    change MvPolynomial.eval xb (V 0 * V' 1).det = -1
    rw [Matrix.det_fin_one, Matrix.mul_apply, map_sum]
    simp only [map_mul, hVev, hV'ev, hXof_xb0, hXof_xb1, TypeCZeroIdx, Fintype.sum_sum_type]
    have hL0 : ∑ r : Fin (m + 1 - ((cZero m).1 + 1)),
        Xb0.1 (.inr (typeCIotaP hpl0 0)) (typeCIotaQ hpl0 (.inl r)) *
          Xb1.1 (typeCIotaQ hpl0 (.inl r)) (.inl (typeCIotaP hpl0 0)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [typeCIotaQ, Xb0, mkTypeC, mkTypeCMatrix]
    let r0 : Fin (m + 1 - ((cZero m).1 + 1)) := ⟨0, by omega⟩
    have h0 : typeCIotaP hpl0 0 = i0 := Fin.ext rfl
    have hR1 : ∑ r : Fin (m + 1 - ((cZero m).1 + 1)),
        Xb0.1 (.inr (typeCIotaP hpl0 0)) (typeCIotaQ hpl0 (.inr r)) *
          Xb1.1 (typeCIotaQ hpl0 (.inr r)) (.inl (typeCIotaP hpl0 0)) = -1 := by
      refine (Finset.sum_eq_single r0 (fun r _ hr ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      · have hne : (⟨((cZero m).1 + 1) + r.1, by omega⟩ : Fin (m + 1)) ≠ i1 := fun h ↦ hr <| by
          ext; have := congrArg Fin.val h; simp [r0, i1] at this ⊢; omega
        simp only [typeCIotaQ, h0, Xb0, mkTypeC, mkTypeCMatrix, Matrix.single_apply,
          hne.symm, false_and, ↓reduceIte, neg_zero, zero_mul]
      · have h1 : (⟨((cZero m).1 + 1) + r0.1, by omega⟩ : Fin (m + 1)) = i1 :=
          Fin.ext (by simp [r0, i1])
        have hi10 : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
        simp only [typeCIotaQ, h1, h0, Xb0, Xb1, mkTypeC, mkTypeCMatrix, Matrix.add_apply,
          Matrix.single_apply, hi10, hi10.symm, and_self, ↓reduceIte, add_zero, neg_mul, one_mul]
    rw [hL0, hR1, zero_add]
  exact false_of_semiInvariant_pair_avoiding (typeCVField K e) havoid P Q χ hP_semi hQ_semi
    xa xb (by rw [haP, hbP, hbQ]; norm_num)

end TypeCNodeOne

/-! ### Section 5: Interior Nodes $2 \le p \le l - 1$ ($\det(W)$ vs $\det(W + V V')$) -/

section TypeCInterior

variable (K : Type u) [Field K]

private lemma typeC_interior_mk_witness {l p : ℕ} (hpl : p < l)
    (Wsub : Matrix (Fin p) (Fin p) K) (hWsub : ∀ k t, Wsub k t = Wsub t k)
    (α β : Fin p → K) :
    ∃ X0 : TypeCMat l K,
      (∀ a b, 0 ≤ typeCWeight p a - typeCWeight p b → X0.1 a b = 0) ∧
      (∀ k t : Fin p, X0.1 (.inr (typeCIotaP hpl k)) (.inl (typeCIotaP hpl t)) = Wsub k t) ∧
      (∀ k t : Fin p, ∑ q : TypeCZeroIdx l p,
        X0.1 (.inr (typeCIotaP hpl k)) (typeCIotaQ hpl q) *
          X0.1 (typeCIotaQ hpl q) (.inl (typeCIotaP hpl t)) =
        α k * β t - β k * α t) := by
  let s0 : Fin l := ⟨p, hpl⟩
  let ML : Matrix (Fin l) (Fin l) K :=
    Matrix.of fun a b ↦ if a = s0 then (if hb : b.1 < p then β ⟨b.1, hb⟩ else 0) else 0
  let WL : Matrix (Fin l) (Fin l) K :=
    Matrix.of fun a b ↦
      if ha : a.1 < p then
        if hb : b.1 < p then Wsub ⟨a.1, ha⟩ ⟨b.1, hb⟩
        else if b = s0 then α ⟨a.1, ha⟩ else 0
      else if a = s0 then
        if hb : b.1 < p then α ⟨b.1, hb⟩ else 0
      else 0
  have hWL_sym : ∀ a b, WL a b = WL b a := by
    intro a b; simp only [WL, Matrix.of_apply]
    by_cases ha : a.1 < p <;> by_cases hb : b.1 < p <;> simp only [ha, hb, ↓reduceDIte]
    · exact hWsub ⟨a.1, ha⟩ ⟨b.1, hb⟩
    · by_cases ha0 : a = s0 <;> by_cases hb0 : b = s0 <;> simp [ha0, hb0]
  let X0 : TypeCMat l K := mkTypeC K ML 0 WL (fun _ _ ↦ rfl) hWL_sym
  refine ⟨X0, ?_, ?_, ?_⟩
  · intro a b hge
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [X0, mkTypeC, mkTypeCMatrix, ML, WL, Matrix.of_apply, Matrix.zero_apply,
        typeCWeight] at hge ⊢
    all_goals split_ifs at hge ⊢ <;>
      first | rfl | simp only [neg_zero] | (exfalso; omega) |
        (exfalso; simp only [s0, Fin.ext_iff] at *; omega)
  · intro k t; simp [X0, mkTypeC, mkTypeCMatrix, WL, typeCIotaP, k.2, t.2]
  · intro k t
    simp only [TypeCZeroIdx, Fintype.sum_sum_type]
    let q0 : Fin (l - p) := ⟨0, by omega⟩
    have hs0 : (⟨p + q0.1, by omega⟩ : Fin l) = s0 := Fin.ext (by simp [q0, s0])
    have hne (u : Fin (l - p)) (hu : u ≠ q0) : (⟨p + u.1, by omega⟩ : Fin l) ≠ s0 := by
      intro h; apply hu; ext; have := congrArg Fin.val h; simp [q0, s0] at this ⊢; omega
    have h1 : ∑ u : Fin (l - p),
        X0.1 (.inr (typeCIotaP hpl k)) (typeCIotaQ hpl (.inl u)) *
          X0.1 (typeCIotaQ hpl (.inl u)) (.inl (typeCIotaP hpl t)) = α k * β t := by
      refine (Finset.sum_eq_single q0 (fun u _ hu ↦ by
        simp [typeCIotaQ, X0, mkTypeC, mkTypeCMatrix, ML, hne u hu])
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      simp only [typeCIotaQ, hs0, X0, mkTypeC, mkTypeCMatrix, WL, ML, Matrix.of_apply,
        typeCIotaP, k.2, t.2, ↓reduceDIte, show ¬ s0.1 < p by simp [s0], ↓reduceIte]
    have h2 : ∑ u : Fin (l - p),
        X0.1 (.inr (typeCIotaP hpl k)) (typeCIotaQ hpl (.inr u)) *
          X0.1 (typeCIotaQ hpl (.inr u)) (.inl (typeCIotaP hpl t)) = -(β k * α t) := by
      refine (Finset.sum_eq_single q0 (fun u _ hu ↦ by
        simp [typeCIotaQ, X0, mkTypeC, mkTypeCMatrix, ML, hne u hu])
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      simp only [typeCIotaQ, hs0, X0, mkTypeC, mkTypeCMatrix, WL, ML, Matrix.of_apply,
        typeCIotaP, k.2, t.2, ↓reduceDIte, show ¬ s0.1 < p by simp [s0], ↓reduceIte]; ring
    rw [h1, h2]; ring

private lemma typeC_interior_not_three [IsAlgClosed K] [CharZero K]
    (m : ℕ) (ht : (DynkinType.C (m + 1)).Valid)
    (D : DynkinType.ChevalleyDatum (.C (m + 1)) ht)
    (i : Fin (DynkinType.C (m + 1)).rank) (hge : 1 ≤ i.1) (hlt : i.1 < m) :
    ¬ IsGenericallyTransitiveOnFlag D K ({i}ᶜ) 3 := by
  intro hgen
  have hp2 : 2 ≤ i.1 + 1 := by omega
  have hpl : i.1 + 1 < m + 1 := by omega
  obtain ⟨d, e, havoid⟩ := typeC_fiveGrading_avoiding K m 1 ht D i hlt hgen
  obtain ⟨W, V, V', HL, HR, HQ, hWev, hVev, hV'ev, hWeq, hVeq, hV'eq⟩ :=
    typeC_fiveGrading_blocks K m 1 ht i hlt (typeCLieEquiv K m ht)
      (fun h hh ↦ (typeC_mem_levi_iff K m ht i hlt h).mp hh) e
  let P : MvPolynomial (Fin 1 × Fin d) K := (W 0).det
  let Q : MvPolynomial (Fin 1 × Fin d) K := (W 0 + V 0 * V' 0).det
  let χ : leviSubalgebra (.C (m + 1)) ht i K → (Fin 1 × Fin d → K) → K :=
    fun h _ ↦ (HL h).trace + (-HR h).trace
  have hP_semi (h : leviSubalgebra (.C (m + 1)) ht i K) (x : Fin 1 × Fin d → K) :
      dirDeriv (typeCVField K e h x) x P = χ h x * MvPolynomial.eval x P := by
    refine det_semiInvariant_of_equivariant (typeCVField K e h x) x (W 0) (HL h) (-HR h) ?_
    simpa only [Matrix.mul_neg, sub_eq_add_neg] using hWeq 0 h x
  have hQ_semi (h : leviSubalgebra (.C (m + 1)) ht i K) (x : Fin 1 × Fin d → K) :
      dirDeriv (typeCVField K e h x) x Q = χ h x * MvPolynomial.eval x Q := by
    refine det_semiInvariant_of_equivariant (typeCVField K e h x) x (W 0 + V 0 * V' 0)
      (HL h) (-HR h) ?_
    have hVV := map_dirDeriv_mul_of_equivariant (typeCVField K e h x) x (V 0) (V' 0)
      (HL h) (HQ h) (HR h) (hVeq 0 h x) (hV'eq 0 h x)
    have hcomb := map_dirDeriv_add_smul_of_equivariant (typeCVField K e h x) x 1 (W 0)
      (V 0 * V' 0) (HL h) (HR h) (hWeq 0 h x) hVV
    simpa only [one_smul, map_one, Matrix.mul_neg, sub_eq_add_neg] using hcomb
  have hmk_wit (Wsub : Matrix (Fin (i.1 + 1)) (Fin (i.1 + 1)) K)
      (hWsub : ∀ k t, Wsub k t = Wsub t k) (α β : Fin (i.1 + 1) → K) :
      ∃ x : Fin 1 × Fin d → K, MvPolynomial.eval x P = Wsub.det ∧
        MvPolynomial.eval x Q =
          (Wsub + Matrix.of fun k t : Fin (i.1 + 1) ↦ α k * β t - β k * α t).det := by
    obtain ⟨X0, hX0_neg, hX0_W, hX0_VV⟩ := typeC_interior_mk_witness K hpl Wsub hWsub α β
    have hX0_mem : (typeCLieEquiv K m ht).symm X0 ∈
        negUnipotentSubmodule (.C (m + 1)) ht ({i}ᶜ) K := by
      rw [typeC_mem_negUnipotent_iff K m ht i hlt]
      intro a b hge; rw [(typeCLieEquiv K m ht).apply_symm_apply]; exact hX0_neg a b hge
    let x : Fin 1 × Fin d → K := fun q ↦ e.symm ⟨(typeCLieEquiv K m ht).symm X0, hX0_mem⟩ q.2
    have hXof : typeCLieEquiv K m ht (e (fun s ↦ x (0, s))).1 = X0 := by
      have hx : (fun s ↦ x (0, s)) = e.symm ⟨(typeCLieEquiv K m ht).symm X0, hX0_mem⟩ := rfl
      have he : e (fun s ↦ x (0, s)) = ⟨(typeCLieEquiv K m ht).symm X0, hX0_mem⟩ :=
        (congrArg e hx).trans (e.apply_symm_apply _)
      exact (congrArg (fun u : negUnipotentSubmodule (.C (m + 1)) ht ({i}ᶜ) K ↦
        typeCLieEquiv K m ht u.1) he).trans ((typeCLieEquiv K m ht).apply_symm_apply X0)
    refine ⟨x, ?_, ?_⟩
    · change MvPolynomial.eval x (W 0).det = Wsub.det
      rw [RingHom.map_det (MvPolynomial.eval x) (W 0)]
      congr 1; ext k t
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hWev, hXof, hX0_W]
    · change MvPolynomial.eval x (W 0 + V 0 * V' 0).det = _
      rw [RingHom.map_det (MvPolynomial.eval x) (W 0 + V 0 * V' 0)]
      congr 1; ext k t
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.of_apply, map_add, map_sum, map_mul, hWev, hVev, hV'ev, hXof, hX0_W]
      rw [hX0_VV k t]
  obtain ⟨xa, hxaP, _⟩ := hmk_wit 1 (fun a b ↦ by simp [Matrix.one_apply, eq_comm]) 0 0
  let p0 : Fin (i.1 + 1) := ⟨0, by omega⟩
  let p1 : Fin (i.1 + 1) := ⟨1, by omega⟩
  have hp01 : p0 ≠ p1 := fun h ↦ by have := congrArg Fin.val h; simp [p0, p1] at this
  let Wb : Matrix (Fin (i.1 + 1)) (Fin (i.1 + 1)) K :=
    Matrix.diagonal fun k ↦ if k = p0 ∨ k = p1 then (0 : K) else 1
  obtain ⟨xb, hxbP, hxbQ⟩ := hmk_wit Wb
    (fun a b ↦ if h : a = b then h ▸ rfl else by simp [Wb, h, Ne.symm h])
    (Pi.single p0 1) (Pi.single p1 1)
  have haP : MvPolynomial.eval xa P ≠ 0 := by rw [hxaP, Matrix.det_one]; exact one_ne_zero
  have hbP : MvPolynomial.eval xb P = 0 := by
    simp only [hxbP, Wb, Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ p0) (by simp)
  have hbQ : MvPolynomial.eval xb Q ≠ 0 := by
    rw [hxbQ]
    let dvec : Fin (i.1 + 1) → K := fun k ↦ if k = p1 then (-1 : K) else 1
    have hmon : Wb + Matrix.of (fun k t : Fin (i.1 + 1) ↦
        (Pi.single p0 (1 : K) : Fin (i.1 + 1) → K) k *
          (Pi.single p1 (1 : K) : Fin (i.1 + 1) → K) t -
        (Pi.single p1 (1 : K) : Fin (i.1 + 1) → K) k *
          (Pi.single p0 (1 : K) : Fin (i.1 + 1) → K) t) =
        Matrix.of fun k t ↦ if t = Equiv.swap p0 p1 k then dvec k else 0 := by
      ext k t
      simp only [Wb, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply, Pi.single_apply,
        dvec]
      by_cases hk0 : k = p0
      · subst hk0; by_cases ht1 : t = p1 <;> simp [ht1, hp01, hp01.symm]
      · by_cases hk1 : k = p1
        · subst hk1; by_cases ht0 : t = p0 <;> simp [ht0, hp01, hp01.symm]
        · rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
          by_cases hkt : k = t
          · subst hkt; simp [hk0, hk1]
          · simp [hk0, hk1, hkt, Ne.symm hkt]
    rw [hmon]
    exact det_monomial_ne_zero (Equiv.swap p0 p1) dvec fun k ↦ by
      simp only [dvec]; split_ifs <;> norm_num
  exact false_of_semiInvariant_pair_avoiding (typeCVField K e) havoid P Q χ hP_semi hQ_semi
    xa xb (by rw [hbP, zero_mul]; exact mul_ne_zero haP hbQ)

end TypeCInterior

/-! ### Section 6: Complete Type $C_l$ Classification Theorem -/

section TypeCClassification

/-- **Popov's Type $C_l$ Maximal-Parabolic Generic Multi-Transitivity Classification**:
for every valid `DynkinType.C l` (`l ≥ 3` in `TauCeti.DynkinType.Valid`), Chevalley datum
`D : DynkinType.ChevalleyDatum (.C l) ht`, algebraically closed characteristic-zero field
`K : Type u`, 0-indexed simple-root index `i : Fin (DynkinType.C l).rank` (corresponding to
Bourbaki node `i.1 + 1`), and tuple length `n : ℕ`, `IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n`
holds iff `n ≤ 2` or `(DynkinType.C l).InPopovMaximalParabolicTable n (i.1 + 1)` (i.e., `n = 3`
and `i.1 + 1 = 1 ∨ i.1 + 1 = l`). -/
theorem popov_typeC_iff {l : ℕ} (ht : (DynkinType.C l).Valid)
    (D : DynkinType.ChevalleyDatum (.C l) ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin (DynkinType.C l).rank) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔
      n ≤ 2 ∨ (DynkinType.C l).InPopovMaximalParabolicTable n (i.1 + 1) := by
  have hl : 3 ≤ l := DynkinType.valid_C.mp ht
  cases l with
  | zero => omega
  | succ m =>
    have hi_lt : i.1 < m + 1 := by simpa [DynkinType.rank_C] using i.2
    rw [DynkinType.inPopovMaximalParabolicTable_C]
    constructor
    · intro hgen
      by_cases hn : n ≤ 2
      · exact Or.inl hn
      · by_cases hi0 : i.1 = 0
        · have hi : i = cZero m := Fin.ext hi0; subst hi
          have hn3 : n = 3 := by
            by_contra hne3; exact typeC_nodeOne_not_four K m ht D
              (isGenericallyTransitiveOnFlag_mono_nat D (by omega) hgen)
          exact Or.inr ⟨by omega, hn3, Or.inl (by simp)⟩
        · by_cases him : i.1 = m
          · have hi : i = cLast m := Fin.ext him; subst hi
            have hn3 : n = 3 := by
              by_contra hne3; exact typeC_nodeLast_not_four K m ht D
                (isGenericallyTransitiveOnFlag_mono_nat D (by omega) hgen)
            exact Or.inr ⟨by omega, hn3, Or.inr (by simp)⟩
          · exact absurd (isGenericallyTransitiveOnFlag_mono_nat D (by omega) hgen)
              (typeC_interior_not_three K m ht D i (by omega) (by omega))
    · rintro (hn | ⟨_, rfl, hi1 | him⟩)
      · exact isGenericallyTransitiveOnFlag_le_two D K ({i}ᶜ) hn
      · have hi : i = cZero m := Fin.ext (by change i.1 = 0; omega)
        subst hi; exact typeC_nodeOne_three K m ht D
      · have hi : i = cLast m := Fin.ext (by change i.1 = m; omega)
        subst hi; exact typeC_nodeLast_three K m ht D

end TypeCClassification

end TauCeti.PopovProof
