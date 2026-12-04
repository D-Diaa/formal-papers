/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovPencil
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTable
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovCastling

/-!
# Type $A_l$ Maximal-Parabolic Generic Multi-Transitivity Classification

This module classifies generic $n$-transitivity of a Chevalley group of type $A_l$ ($l \ge 1$) on
maximal-parabolic Grassmannians $G_D(K) / P_{\{i\}^c}(K) \cong \mathrm{Gr}(p, l + 1)$ over an
algebraically closed field $K$ of characteristic zero, where $i \in \{0, \dots, l - 1\}$ is the
$0$-indexed Dynkin node and $p = i + 1 \in \{1, \dots, l\}$ is the Bourbaki node:
`IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔`
`n ≤ 2 ∨ (DynkinType.A l).InPopovMaximalParabolicTable n (i.1 + 1)`.

The proof has three self-contained parts:
1. **Serre identification & dimension obstruction**: explicit Serre generators in `𝔰𝔩_{l + 1}(K)`
   and the diagonal grading derivation identify `𝔭_{{i}ᶜ, K}` as the stabilizer of the standard
   $p$-plane `U_std` and compute `dim (G / P_{{i}ᶜ}) = p * (l + 1 - p)`, yielding the sharp
   necessary bound `n * p * (l + 1 - p) < (l + 1)^2` for `n ≥ 3`.
2. **Full `GL_{l + 1}(K)` adjoint lift**: every invertible matrix `M` lifts to an element
   `g ∈ D.points K` whose adjoint action on `𝔰𝔩_{l + 1}(K)` is conjugation `X ↦ M X M⁻¹`,
   proved via adjacent root-subgroup transvections, commutators, Whitehead pair diagonals, and
   `Matrix.diagonal_transvection_induction_of_det_ne_zero`.
3. **Trace duality & Castling strong induction**: the adjoint surjectivity criterion dualizes via
   the trace form on `𝔰𝔩_N(K)` to the quiver-vanishing condition in `PopovCastling`, proved for
   all `1 ≤ p < N`, `3 ≤ n`, `n * p * (N - p) < N^2` by strong induction on `N`.

## Main declarations

- `TauCeti.PopovProof.popov_typeA_iff`: complete classification of generic $n$-transitivity on
  maximal-parabolic Grassmannians of type $A_l$ ($l \ge 1$).
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic
open scoped TensorProduct _root_.Matrix

/-! ### Section 1: Type $A_l$ Serre System, Master Key Grading, and Dimension Bound -/

private abbrev SlMat (N : ℕ) (K : Type u) [Field K] :=
  LieAlgebra.SpecialLinear.sl (Fin N) K

section TypeASerre

variable (K : Type u) [Field K]

private lemma mem_sl_iff {N : ℕ} (X : Matrix (Fin N) (Fin N) K) :
    X ∈ SlMat N K ↔ X.trace = 0 :=
  Iff.rfl

private lemma single_mul_single_eq {N : ℕ} (a b c d : Fin N) (r s : K) :
    Matrix.single a b r * Matrix.single c d s =
      if b = c then Matrix.single a d (r * s) else 0 := by
  by_cases h : b = c
  · subst h
    simp [Matrix.single_mul_single_same]
  · simp only [h, ↓reduceIte]
    ext p q
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxb : b = x
    · subst hxb; simp [Ne.symm h]
    · simp [hxb]

private lemma single_one_mul_single_one {N : ℕ} (a b c d : Fin N) :
    Matrix.single a b (1 : K) * Matrix.single c d (1 : K) =
      if b = c then Matrix.single a d (1 : K) else 0 := by
  simpa using single_mul_single_eq K a b c d 1 1

private def slH (l : ℕ) (j : Fin l) : SlMat (l + 1) K :=
  LieAlgebra.SpecialLinear.singleSubSingle j.castSucc j.succ 1

private def slE (l : ℕ) (j : Fin l) : SlMat (l + 1) K :=
  LieAlgebra.SpecialLinear.single j.castSucc j.succ j.castSucc_lt_succ.ne 1

private def slF (l : ℕ) (j : Fin l) : SlMat (l + 1) K :=
  LieAlgebra.SpecialLinear.single j.succ j.castSucc j.castSucc_lt_succ.ne.symm 1

private lemma slH_val (l : ℕ) (j : Fin l) :
    (slH K l j).val =
      Matrix.single j.castSucc j.castSucc (1 : K) - Matrix.single j.succ j.succ (1 : K) :=
  rfl

private lemma slE_val (l : ℕ) (j : Fin l) :
    (slE K l j).val = Matrix.single j.castSucc j.succ (1 : K) :=
  rfl

private lemma slF_val (l : ℕ) (j : Fin l) :
    (slF K l j).val = Matrix.single j.succ j.castSucc (1 : K) :=
  rfl

private lemma sl_bracket_val {N : ℕ} (X Y : SlMat N K) :
    ⁅X, Y⁆.val = X.val * Y.val - Y.val * X.val :=
  rfl

private lemma slE_ne_zero (l : ℕ) (j : Fin l) : slE K l j ≠ 0 := by
  intro h
  have hval := congrArg (fun M : SlMat (l + 1) K ↦ M.val j.castSucc j.succ) h
  simp [slE_val] at hval

private lemma isSerreSystem_sl_aux (l : ℕ) :
    IsSerreSystem K (CartanMatrix.A l) (slH K l) (slE K l) (slF K l) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j k
    apply Subtype.ext
    rw [sl_bracket_val, slH_val, slH_val, ZeroMemClass.coe_zero]
    ext a b
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    have hdiag (m : Fin l) (x y : Fin (l + 1)) :
        (if m.castSucc = x ∧ m.castSucc = y then (1 : K) else 0) -
          (if m.succ = x ∧ m.succ = y then (1 : K) else 0) =
        if x = y then
          (if m.castSucc = x then 1 else 0) - (if m.succ = x then 1 else 0) else 0 := by
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, show ¬ (m.castSucc = x ∧ m.castSucc = y) from fun h ↦ hxy (h.1.symm.trans h.2),
          show ¬ (m.succ = x ∧ m.succ = y) from fun h ↦ hxy (h.1.symm.trans h.2)]
    simp_rw [hdiag]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
    · by_cases hab : a = b <;> simp [hab]; ring
    · intro x _ hxa; simp [Ne.symm hxa]
    · intro h; exact absurd (Finset.mem_univ a) h
    · intro x _ hxa; simp [Ne.symm hxa]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro j
    apply Subtype.ext
    rw [sl_bracket_val, slE_val, slF_val, slH_val, single_one_mul_single_one,
      single_one_mul_single_one]
    simp
  · intro j k hjk
    apply Subtype.ext
    rw [sl_bracket_val, slE_val, slF_val, ZeroMemClass.coe_zero,
      single_one_mul_single_one, single_one_mul_single_one]
    have h1 : j.succ ≠ k.succ := fun h ↦ hjk (Fin.succ_inj.mp h)
    have h2 : k.castSucc ≠ j.castSucc := fun h ↦ hjk (Fin.castSucc_inj.mp h).symm
    simp [h1, h2]
  · intro j k
    apply Subtype.ext
    rw [sl_bracket_val, slH_val, slE_val, AddSubgroupClass.coe_zsmul, slE_val]
    simp only [sub_mul, mul_sub, single_one_mul_single_one, CartanMatrix.A, Matrix.of_apply]
    have hjne : j.castSucc ≠ j.succ := j.castSucc_lt_succ.ne
    have hkne : k.castSucc ≠ k.succ := k.castSucc_lt_succ.ne
    by_cases hjk : j = k
    · subst hjk
      simp [hjne.symm, two_smul]
    · have h1 : j.castSucc ≠ k.castSucc := fun h ↦ hjk (Fin.castSucc_inj.mp h)
      have h2 : j.succ ≠ k.succ := fun h ↦ hjk (Fin.succ_inj.mp h)
      by_cases hadj1 : j.1 + 1 = k.1
      · have heq : j.succ = k.castSucc := Fin.ext hadj1
        have hne : k.succ ≠ j.castSucc := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hjk, hadj1, h1, heq, hne, hkne.symm]
      · by_cases hadj2 : k.1 + 1 = j.1
        · have heq : k.succ = j.castSucc := Fin.ext hadj2
          have hne : j.succ ≠ k.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hjk, hadj1, hadj2, h1, heq, hne, hjne]
        · have hne1 : j.succ ≠ k.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hne2 : k.succ ≠ j.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hjk, Ne.symm hjk, hadj1, hadj2, h1, hne1, hne2]
  · intro j k
    apply Subtype.ext
    rw [sl_bracket_val, slH_val, slF_val, NegMemClass.coe_neg, AddSubgroupClass.coe_zsmul, slF_val]
    simp only [sub_mul, mul_sub, single_one_mul_single_one, CartanMatrix.A, Matrix.of_apply]
    have hjne : j.castSucc ≠ j.succ := j.castSucc_lt_succ.ne
    by_cases hjk : j = k
    · subst hjk
      simp [hjne, two_smul]
      abel
    · have h1 : j.castSucc ≠ k.castSucc := fun h ↦ hjk (Fin.castSucc_inj.mp h)
      have h2 : j.succ ≠ k.succ := fun h ↦ hjk (Fin.succ_inj.mp h)
      by_cases hadj1 : j.1 + 1 = k.1
      · have heq : j.succ = k.castSucc := Fin.ext hadj1
        have hne : k.succ ≠ j.castSucc := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hjk, hadj1, h2, heq.symm, hne.symm, hjne.symm]
      · by_cases hadj2 : k.1 + 1 = j.1
        · have heq : k.succ = j.castSucc := Fin.ext hadj2
          have hne : j.succ ≠ k.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hjk, hadj1, hadj2, h2, heq.symm, hne.symm, k.castSucc_lt_succ.ne]
        · have hne1 : j.succ ≠ k.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hne2 : k.succ ≠ j.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hjk, hadj1, hadj2, h2, h1.symm, hne1.symm, hne2.symm]
  · intro j k
    by_cases hjk : j = k
    · subst hjk; simp
    · simp only [CartanMatrix.A, Matrix.of_apply, hjk, ↓reduceIte]
      by_cases hadj : j.1 + 1 = k.1 ∨ k.1 + 1 = j.1
      · simp only [hadj, ↓reduceIte, neg_neg, Int.toNat_one, pow_one, LieAlgebra.ad_apply]
        apply Subtype.ext
        rw [sl_bracket_val, sl_bracket_val, slE_val, slE_val, ZeroMemClass.coe_zero]
        simp only [mul_sub, sub_mul, single_one_mul_single_one]
        rcases hadj with h1 | h2
        · have hsucc : j.succ = k.castSucc := Fin.ext h1
          have hne1 : k.succ ≠ j.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hsucc, hne1, Ne.symm hjk]
        · have hsucc : k.succ = j.castSucc := Fin.ext h2
          have hne1 : j.succ ≠ k.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hne2 : j.succ ≠ j.castSucc := j.castSucc_lt_succ.ne.symm
          simp [hsucc, hne1, hne2]
      · simp only [hadj, ↓reduceIte, neg_zero, Int.toNat_zero, pow_zero, one_apply_eq_self]
        apply Subtype.ext
        rw [sl_bracket_val, slE_val, slE_val, ZeroMemClass.coe_zero,
          single_one_mul_single_one, single_one_mul_single_one]
        have hne1 : j.succ ≠ k.castSucc := fun h ↦
          hadj (Or.inl (by simpa using congrArg Fin.val h))
        have hne2 : k.succ ≠ j.castSucc := fun h ↦
          hadj (Or.inr (by simpa using congrArg Fin.val h))
        simp [hne1, hne2]
  · intro j k
    by_cases hjk : j = k
    · subst hjk; simp
    · simp only [CartanMatrix.A, Matrix.of_apply, hjk, ↓reduceIte]
      by_cases hadj : j.1 + 1 = k.1 ∨ k.1 + 1 = j.1
      · simp only [hadj, ↓reduceIte, neg_neg, Int.toNat_one, pow_one, LieAlgebra.ad_apply]
        apply Subtype.ext
        rw [sl_bracket_val, sl_bracket_val, slF_val, slF_val, ZeroMemClass.coe_zero]
        simp only [mul_sub, sub_mul, single_one_mul_single_one]
        rcases hadj with h1 | h2
        · have hsucc : j.succ = k.castSucc := Fin.ext h1
          have hne1 : j.castSucc ≠ k.succ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hne2 : j.castSucc ≠ j.succ := j.castSucc_lt_succ.ne
          simp [hsucc.symm, hne1, hne2]
        · have hsucc : k.succ = j.castSucc := Fin.ext h2
          have hne1 : k.castSucc ≠ j.succ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hsucc.symm, hne1, Ne.symm hjk]
      · simp only [hadj, ↓reduceIte, neg_zero, Int.toNat_zero, pow_zero, one_apply_eq_self]
        apply Subtype.ext
        rw [sl_bracket_val, slF_val, slF_val, ZeroMemClass.coe_zero,
          single_one_mul_single_one, single_one_mul_single_one]
        have hne1 : j.castSucc ≠ k.succ := fun h ↦
          hadj (Or.inr (by simpa using (congrArg Fin.val h).symm))
        have hne2 : k.castSucc ≠ j.succ := fun h ↦
          hadj (Or.inl (by simpa using (congrArg Fin.val h).symm))
        simp [hne1, hne2]

private lemma isSerreSystem_sl (l : ℕ) :
    IsSerreSystem K (DynkinType.A l).cartanMatrixᵀ (slH K l) (slE K l) (slF K l) := by
  have hcm : (DynkinType.A l).cartanMatrixᵀ = CartanMatrix.A l := by
    rw [DynkinType.cartanMatrix_A]
    exact CartanMatrix.A_transpose l
  rw [hcm]
  exact isSerreSystem_sl_aux K l

private lemma finrank_sl_eq_typeA (l : ℕ) :
    Module.finrank K (SlMat (l + 1) K) = (DynkinType.A l).rank + (DynkinType.A l).numRoots := by
  rw [TauCeti.finrank_sl, Fintype.card_fin, DynkinType.rank_A, DynkinType.numRoots_A]
  have h : (l + 1) ^ 2 = l + l * (l + 1) + 1 := by ring
  omega

private noncomputable def slLieEquiv (l : ℕ) (ht : (DynkinType.A l).Valid)
    [IsAlgClosed K] [CharZero K] :
    (K ⊗[ℚ] (DynkinType.A l).lieAlgebra ht) ≃ₗ⁅K⁆ SlMat (l + 1) K :=
  lieEquivBaseChangeOfIsSerreSystem K (isSerreSystem_sl K l)
    (slE_ne_zero K l ⟨0, (DynkinType.A l).rank_pos ht⟩) (finrank_sl_eq_typeA K l)

private def slDiagProj (N p : ℕ) : Matrix (Fin N) (Fin N) K :=
  Matrix.diagonal fun a : Fin N ↦ if a.1 < p then (1 : K) else 0

private def slGradeDeriv (N p : ℕ) : SlMat N K →ₗ[K] SlMat N K where
  toFun X := ⟨slDiagProj K N p * X.val - X.val * slDiagProj K N p, by
    rw [mem_sl_iff, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]⟩
  map_add' X Y := Subtype.ext (by simp [mul_add, add_mul]; abel)
  map_smul' c X := Subtype.ext (by simp [smul_sub])

private lemma slGradeDeriv_val_apply {N p : ℕ} (X : SlMat N K) (a b : Fin N) :
    (slGradeDeriv K N p X).val a b =
      ((if a.1 < p then (1 : K) else 0) - (if b.1 < p then (1 : K) else 0)) * X.val a b := by
  change (slDiagProj K N p * X.val - X.val * slDiagProj K N p) a b = _
  simp only [Matrix.sub_apply, slDiagProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

private lemma slGradeDeriv_lie {N p : ℕ} (X Y : SlMat N K) :
    slGradeDeriv K N p ⁅X, Y⁆ =
      ⁅slGradeDeriv K N p X, Y⁆ + ⁅X, slGradeDeriv K N p Y⁆ := by
  apply Subtype.ext
  change slDiagProj K N p * (X.val * Y.val - Y.val * X.val) -
      (X.val * Y.val - Y.val * X.val) * slDiagProj K N p =
    ((slDiagProj K N p * X.val - X.val * slDiagProj K N p) * Y.val -
      Y.val * (slDiagProj K N p * X.val - X.val * slDiagProj K N p)) +
    (X.val * (slDiagProj K N p * Y.val - Y.val * slDiagProj K N p) -
      (slDiagProj K N p * Y.val - Y.val * slDiagProj K N p) * X.val)
  simp only [mul_sub, sub_mul, Matrix.mul_assoc]
  abel

private lemma slGradeDeriv_slE (l : ℕ) (i j : Fin l) :
    slGradeDeriv K (l + 1) (i.1 + 1) (slE K l j) =
      (if j = i then (1 : K) else 0) • slE K l j := by
  apply Subtype.ext
  ext a b
  rw [slGradeDeriv_val_apply, SetLike.val_smul, Matrix.smul_apply, slE_val, Matrix.single_apply,
    smul_eq_mul]
  by_cases hab : j.castSucc = a ∧ j.succ = b
  · rcases hab with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, mul_one]
    by_cases hji : j = i
    · subst hji; simp
    · have h1 : (j.1 < i.1 + 1 ↔ j.1 + 1 < i.1 + 1) := by
        have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
        omega
      simp only [hji, ↓reduceIte, Fin.val_castSucc, Fin.val_succ, h1, sub_self]
  · simp [hab]

private lemma slGradeDeriv_slF (l : ℕ) (i j : Fin l) :
    slGradeDeriv K (l + 1) (i.1 + 1) (slF K l j) =
      (if j = i then (-1 : K) else 0) • slF K l j := by
  apply Subtype.ext
  ext a b
  rw [slGradeDeriv_val_apply, SetLike.val_smul, Matrix.smul_apply, slF_val, Matrix.single_apply,
    smul_eq_mul]
  by_cases hab : j.succ = a ∧ j.castSucc = b
  · rcases hab with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, mul_one]
    by_cases hji : j = i
    · subst hji; simp
    · have h1 : (j.1 < i.1 + 1 ↔ j.1 + 1 < i.1 + 1) := by
        have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
        omega
      simp only [hji, ↓reduceIte, Fin.val_castSucc, Fin.val_succ, h1, sub_self]
  · simp [hab]

private lemma slLieEquiv_e (l : ℕ) (ht : (DynkinType.A l).Valid)
    [IsAlgClosed K] [CharZero K] (j : Fin (DynkinType.A l).rank) :
    slLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.A l).lieBasis ht).e j) = slE K l j :=
  lieEquivBaseChangeOfIsSerreSystem_e K (isSerreSystem_sl K l)
    (slE_ne_zero K l ⟨0, (DynkinType.A l).rank_pos ht⟩) (finrank_sl_eq_typeA K l) j

private lemma slLieEquiv_f (l : ℕ) (ht : (DynkinType.A l).Valid)
    [IsAlgClosed K] [CharZero K] (j : Fin (DynkinType.A l).rank) :
    slLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.A l).lieBasis ht).f j) = slF K l j :=
  lieEquivBaseChangeOfIsSerreSystem_f K (isSerreSystem_sl K l)
    (slE_ne_zero K l ⟨0, (DynkinType.A l).rank_pos ht⟩) (finrank_sl_eq_typeA K l) j

private lemma slGradeDeriv_e_img (l : ℕ) (ht : (DynkinType.A l).Valid)
    [IsAlgClosed K] [CharZero K] (i j : Fin (DynkinType.A l).rank) :
    slGradeDeriv K (l + 1) (i.1 + 1)
        (slLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.A l).lieBasis ht).e j)) =
      (if j = i then (1 : K) else 0) •
        slLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.A l).lieBasis ht).e j) := by
  rw [slLieEquiv_e]
  exact slGradeDeriv_slE K l i j

private lemma slGradeDeriv_f_img (l : ℕ) (ht : (DynkinType.A l).Valid)
    [IsAlgClosed K] [CharZero K] (i j : Fin (DynkinType.A l).rank) :
    slGradeDeriv K (l + 1) (i.1 + 1)
        (slLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.A l).lieBasis ht).f j)) =
      (if j = i then (-1 : K) else 0) •
        slLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] ((DynkinType.A l).lieBasis ht).f j) := by
  rw [slLieEquiv_f]
  exact slGradeDeriv_slF K l i j

private lemma abs_rootCoord_A_le_one (l : ℕ) (ht : (DynkinType.A l).Valid)
    [IsAlgClosed K] [CharZero K] (i : Fin (DynkinType.A l).rank)
    (γ : Fin (DynkinType.A l).numRoots) :
    |rootCoord (DynkinType.A l) ht γ i| ≤ 1 := by
  obtain ⟨v, hv, heig⟩ := exists_ne_zero_deriv_eq_rootCoord K (slLieEquiv K l ht) i
    (slGradeDeriv K (l + 1) (i.1 + 1)) (slGradeDeriv_lie K)
    (slGradeDeriv_e_img K l ht i) (slGradeDeriv_f_img K l ht i) γ
  have hv_mat : v.val ≠ 0 := fun h ↦ hv (Subtype.ext h)
  have hex : ∃ a b : Fin (l + 1), v.val a b ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_mat (Matrix.ext hall)
  obtain ⟨a, b, hab⟩ := hex
  have hentry := congrArg (fun M : SlMat (l + 1) K ↦ M.val a b) heig
  rw [slGradeDeriv_val_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at hentry
  have hcoeff : ((if a.1 < i.1 + 1 then (1 : K) else 0) -
      (if b.1 < i.1 + 1 then (1 : K) else 0)) = (rootCoord (DynkinType.A l) ht γ i : K) :=
    mul_right_cancel₀ hab hentry
  by_cases ha : a.1 < i.1 + 1 <;> by_cases hb : b.1 < i.1 + 1 <;>
    simp only [ha, hb, ↓reduceIte, sub_self, sub_zero, zero_sub] at hcoeff
  · have h0 : rootCoord (DynkinType.A l) ht γ i = 0 := by exact_mod_cast hcoeff.symm
    rw [h0]; decide
  · have h1 : rootCoord (DynkinType.A l) ht γ i = 1 := by exact_mod_cast hcoeff.symm
    rw [h1]; decide
  · have hm1 : rootCoord (DynkinType.A l) ht γ i = -1 := by exact_mod_cast hcoeff.symm
    rw [hm1]; decide
  · have h0 : rootCoord (DynkinType.A l) ht γ i = 0 := by exact_mod_cast hcoeff.symm
    rw [h0]; decide

private lemma mem_negUnipotent_iff_mem_grade_neg_one [CharZero K] {t : DynkinType} {ht : t.Valid}
    {i : Fin t.rank} (h3 : ∀ γ : Fin t.numRoots, |rootCoord t ht γ i| ≤ 1)
    (x : K ⊗[ℚ] t.lieAlgebra ht) :
    x ∈ negUnipotentSubmodule t ht ({i}ᶜ) K ↔ x ∈ gradeSubmodule t ht i (-1) K := by
  rw [mem_negUnipotentSubmodule_iff, mem_gradeSubmodule_iff]
  constructor
  · rintro ⟨hinl, hinr⟩
    refine ⟨fun _ ↦ hinl, fun γ hγ ↦ hinr γ ?_⟩
    rw [mem_parabolicRoots]
    intro j hj
    have hji : j = i := by simpa using hj
    subst hji
    have hle := h3 γ
    rw [abs_le] at hle
    omega
  · rintro ⟨hinl, hinr⟩
    refine ⟨hinl (by decide), fun γ hγ ↦ hinr γ ?_⟩
    have hge : 0 ≤ rootCoord t ht γ i := (mem_parabolicRoots t ht).mp hγ i (by simp)
    omega

private def slLowerLeftSub (N p : ℕ) : Submodule K (SlMat N K) where
  carrier := {X | ∀ a b : Fin N, ¬ (p ≤ a.1 ∧ b.1 < p) → X.val a b = 0}
  add_mem' hx hy a b h := by simp [hx a b h, hy a b h]
  zero_mem' a b _ := by simp
  smul_mem' c x hx a b h := by simp [hx a b h]

private lemma mem_slLowerLeftSub_iff [CharZero K] {N p : ℕ} (X : SlMat N K) :
    X ∈ slLowerLeftSub K N p ↔ slGradeDeriv K N p X = (-1 : K) • X := by
  constructor
  · intro hX
    apply Subtype.ext
    ext a b
    rw [slGradeDeriv_val_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
    by_cases h : p ≤ a.1 ∧ b.1 < p
    · have ha : ¬ a.1 < p := by omega
      simp [ha, h.2]
    · simp [hX a b h]
  · intro heq a b hnot
    have hentry := congrArg (fun M : SlMat N K ↦ M.val a b) heq
    rw [slGradeDeriv_val_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at hentry
    by_cases ha : a.1 < p <;> by_cases hb : b.1 < p
    · simp only [ha, hb, ↓reduceIte, sub_self, zero_mul, neg_mul, one_mul] at hentry
      exact neg_eq_zero.mp hentry.symm
    · simp only [ha, hb, ↓reduceIte, sub_zero, one_mul, neg_mul] at hentry
      have h2 : (2 : K) * X.val a b = 0 := by
        calc (2 : K) * X.val a b = X.val a b + X.val a b := two_mul _
          _ = -X.val a b + X.val a b := by nth_rw 1 [hentry]
          _ = 0 := neg_add_cancel _
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    · exact absurd ⟨by omega, hb⟩ hnot
    · simp only [ha, hb, ↓reduceIte, sub_self, zero_mul, neg_mul, one_mul] at hentry
      exact neg_eq_zero.mp hentry.symm

private lemma finrank_slLowerLeftSub (N p : ℕ) (hp : p ≤ N) :
    Module.finrank K (slLowerLeftSub K N p) = p * (N - p) := by
  let e : Matrix (Fin (N - p)) (Fin p) K ≃ₗ[K] slLowerLeftSub K N p :=
    { toFun := fun A ↦
        ⟨⟨Matrix.of fun a b ↦
            if h : p ≤ a.1 ∧ b.1 < p then A ⟨a.1 - p, by omega⟩ ⟨b.1, h.2⟩ else 0, by
          rw [mem_sl_iff, Matrix.trace]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          simp only [Matrix.diag_apply, Matrix.of_apply]
          split_ifs with h
          · omega
          · rfl⟩,
          fun a b h ↦ by simp [h]⟩
      invFun := fun X ↦
        Matrix.of fun r c ↦ X.1.val ⟨p + r.1, by omega⟩ ⟨c.1, by omega⟩
      left_inv := fun A ↦ by
        ext r c
        have h1 : p ≤ p + r.1 ∧ c.1 < p := ⟨Nat.le_add_right p r.1, c.2⟩
        change (if h : p ≤ p + r.1 ∧ c.1 < p then
            A ⟨p + r.1 - p, by omega⟩ ⟨c.1, h.2⟩ else 0) = A r c
        split_ifs
        exact congrFun (congrArg A (Fin.ext (Nat.add_sub_cancel_left p r.1))) c
      right_inv := fun X ↦ by
        apply Subtype.ext; apply Subtype.ext; ext a b
        simp only [Matrix.of_apply]
        split_ifs with h
        · have hfin : (⟨p + (a.1 - p), by omega⟩ : Fin N) = a :=
            Fin.ext (Nat.add_sub_of_le h.1)
          simp [hfin]
        · exact (X.2 a b h).symm
      map_add' := fun A B ↦ by
        apply Subtype.ext; apply Subtype.ext; ext a b
        change (if h : p ≤ a.1 ∧ b.1 < p then (A + B) ⟨a.1 - p, by omega⟩ ⟨b.1, h.2⟩ else 0) =
          (if h : p ≤ a.1 ∧ b.1 < p then A ⟨a.1 - p, by omega⟩ ⟨b.1, h.2⟩ else 0) +
            (if h : p ≤ a.1 ∧ b.1 < p then B ⟨a.1 - p, by omega⟩ ⟨b.1, h.2⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun c A ↦ by
        apply Subtype.ext; apply Subtype.ext; ext a b
        change (if h : p ≤ a.1 ∧ b.1 < p then (c • A) ⟨a.1 - p, by omega⟩ ⟨b.1, h.2⟩ else 0) =
          c * (if h : p ≤ a.1 ∧ b.1 < p then A ⟨a.1 - p, by omega⟩ ⟨b.1, h.2⟩ else 0)
        split_ifs <;> simp }
  rw [← e.finrank_eq, Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin,
    Fintype.card_fin, mul_comm]

private lemma card_not_mem_parabolicRoots_A (l : ℕ) (ht : (DynkinType.A l).Valid)
    [IsAlgClosed K] [CharZero K] (i : Fin (DynkinType.A l).rank) :
    Nat.card {γ : Fin (DynkinType.A l).numRoots //
        γ ∉ parabolicRoots (DynkinType.A l) ht ({i}ᶜ)} =
      (i.1 + 1) * (l + 1 - (i.1 + 1)) := by
  have hi : i.1 < l := by simpa [DynkinType.rank_A] using i.2
  have h3 := abs_rootCoord_A_le_one K l ht i
  rw [card_not_mem_parabolicRoots_eq_finrank_of_equiv K (slLieEquiv K l ht) i
      (slLowerLeftSub K (l + 1) (i.1 + 1)) (fun x ↦ ?_)]
  · exact finrank_slLowerLeftSub K (l + 1) (i.1 + 1) (by omega)
  · rw [mem_negUnipotent_iff_mem_grade_neg_one K h3 x,
      mem_gradeSubmodule_iff_deriv K (slLieEquiv K l ht) i (slGradeDeriv K (l + 1) (i.1 + 1))
        (slGradeDeriv_lie K) (slGradeDeriv_e_img K l ht i)
        (slGradeDeriv_f_img K l ht i) (-1) x,
      mem_slLowerLeftSub_iff]
    simp

private lemma mem_parabolicLieSubalgebra_A_iff (l : ℕ) (ht : (DynkinType.A l).Valid)
    [IsAlgClosed K] [CharZero K] (i : Fin (DynkinType.A l).rank)
    (x : K ⊗[ℚ] (DynkinType.A l).lieAlgebra ht) :
    x ∈ parabolicLieSubalgebra (DynkinType.A l) ht ({i}ᶜ) K ↔
      ∀ a b : Fin (l + 1), i.1 + 1 ≤ a.1 → b.1 < i.1 + 1 →
        (slLieEquiv K l ht x).val a b = 0 := by
  let p := i.1 + 1
  let φ := slLieEquiv K l ht
  let δ := slGradeDeriv K (l + 1) p
  have h3 := abs_rootCoord_A_le_one K l ht i
  have hgrade (k : ℤ) (y : K ⊗[ℚ] (DynkinType.A l).lieAlgebra ht) :
      y ∈ gradeSubmodule (DynkinType.A l) ht i k K ↔ δ (φ y) = (k : K) • φ y :=
    mem_gradeSubmodule_iff_deriv K φ i δ (slGradeDeriv_lie K)
      (slGradeDeriv_e_img K l ht i) (slGradeDeriv_f_img K l ht i) k y
  have hneg (y : K ⊗[ℚ] (DynkinType.A l).lieAlgebra ht) :
      y ∈ negUnipotentSubmodule (DynkinType.A l) ht ({i}ᶜ) K ↔
        φ y ∈ slLowerLeftSub K (l + 1) p := by
    rw [mem_negUnipotent_iff_mem_grade_neg_one K h3 y, hgrade (-1) y, mem_slLowerLeftSub_iff]
    simp [δ]
  -- Decompose any X ∈ sl as X_neg + X_par with X_neg ∈ slLowerLeftSub and X_par = X_0 + X_1
  let X := φ x
  let Xneg : SlMat (l + 1) K :=
    ⟨Matrix.of fun a b ↦ if p ≤ a.1 ∧ b.1 < p then X.val a b else 0, by
      rw [mem_sl_iff, Matrix.trace]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.of_apply]
      split_ifs <;> first | omega | rfl⟩
  let X0 : SlMat (l + 1) K :=
    ⟨Matrix.of fun a b ↦
        if (a.1 < p ∧ b.1 < p) ∨ (p ≤ a.1 ∧ p ≤ b.1) then X.val a b else 0, by
      rw [mem_sl_iff, Matrix.trace, ← (mem_sl_iff K _).mp X.2, Matrix.trace]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.of_apply]
      split_ifs <;> first | rfl | omega⟩
  let X1 : SlMat (l + 1) K :=
    ⟨Matrix.of fun a b ↦ if a.1 < p ∧ p ≤ b.1 then X.val a b else 0, by
      rw [mem_sl_iff, Matrix.trace]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.of_apply]
      split_ifs <;> first | omega | rfl⟩
  have hdecomp : X = Xneg + X0 + X1 := by
    apply Subtype.ext; ext a b
    change X.val a b = Xneg.val a b + X0.val a b + X1.val a b
    simp only [Xneg, X0, X1, Matrix.of_apply]
    split_ifs <;> first | omega | ring
  have hxneg_mem : φ.symm Xneg ∈ negUnipotentSubmodule (DynkinType.A l) ht ({i}ᶜ) K := by
    rw [hneg, LieEquiv.apply_symm_apply]
    intro a b h; simp [Xneg, h]
  have hx0_mem : φ.symm X0 ∈ parabolicLieSubalgebra (DynkinType.A l) ht ({i}ᶜ) K := by
    have h0 : φ.symm X0 ∈ gradeSubmodule (DynkinType.A l) ht i 0 K := by
      rw [hgrade 0, LieEquiv.apply_symm_apply, Int.cast_zero, zero_smul]
      apply Subtype.ext; ext a b
      rw [slGradeDeriv_val_apply]
      simp only [X0, Matrix.of_apply, ZeroMemClass.coe_zero, Matrix.zero_apply]
      split_ifs <;> first | omega | ring
    exact gradeSubmodule_le_parabolic K (le_refl 0) h0
  have hx1_mem : φ.symm X1 ∈ parabolicLieSubalgebra (DynkinType.A l) ht ({i}ᶜ) K := by
    have h1 : φ.symm X1 ∈ gradeSubmodule (DynkinType.A l) ht i 1 K := by
      rw [hgrade 1, LieEquiv.apply_symm_apply, Int.cast_one, one_smul]
      apply Subtype.ext; ext a b
      rw [slGradeDeriv_val_apply]
      simp only [X1, Matrix.of_apply]
      split_ifs <;> first | omega | ring
    exact gradeSubmodule_le_parabolic K (by omega) h1
  have hx_eq : x = φ.symm Xneg + (φ.symm X0 + φ.symm X1) := by
    apply φ.injective
    simp only [map_add, LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply]
    rw [← add_assoc]
    exact hdecomp
  have hpar_sum :
      φ.symm X0 + φ.symm X1 ∈ parabolicLieSubalgebra (DynkinType.A l) ht ({i}ᶜ) K :=
    (parabolicLieSubalgebra (DynkinType.A l) ht ({i}ᶜ) K).add_mem hx0_mem hx1_mem
  have hproj :
      projNegUnipotent (DynkinType.A l) ht ({i}ᶜ) K x = ⟨φ.symm Xneg, hxneg_mem⟩ := by
    conv_lhs => rw [hx_eq]
    rw [map_add, (projNegUnipotent_eq_zero_iff K _ _).mpr hpar_sum, add_zero]
    exact projNegUnipotent_apply_mem K _ ⟨φ.symm Xneg, hxneg_mem⟩
  rw [← projNegUnipotent_eq_zero_iff, hproj]
  constructor
  · intro h0 a b ha hb
    have hXneg0 : Xneg = 0 := by
      have hv := congrArg Subtype.val h0
      change φ.symm Xneg = 0 at hv
      exact (LieEquiv.symm_apply_eq φ).mp hv |>.trans (map_zero φ)
    have hent := congrArg (fun M : SlMat (l + 1) K ↦ M.val a b) hXneg0
    have hcond : p ≤ a.1 ∧ b.1 < p := ⟨ha, hb⟩
    simpa [Xneg, hcond] using hent
  · intro hall
    apply Subtype.ext
    change φ.symm Xneg = 0
    have hXneg0 : Xneg = 0 := by
      apply Subtype.ext; ext a b
      simp only [Xneg, Matrix.of_apply, ZeroMemClass.coe_zero, Matrix.zero_apply]
      split_ifs with h
      · exact hall a b h.1 h.2
      · rfl
    rw [hXneg0, map_zero]

private theorem not_isGenericallyTransitiveOnFlag_A_of_ge {l : ℕ}
    {ht : (DynkinType.A l).Valid} (D : (DynkinType.A l).ChevalleyDatum ht)
    [IsAlgClosed K] [CharZero K] (i : Fin (DynkinType.A l).rank) {n : ℕ}
    (hge : (l + 1) ^ 2 ≤ n * (i.1 + 1) * (l + 1 - (i.1 + 1))) :
    ¬ IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n := by
  intro hgen
  have hdim := dim_bound_of_isGenericallyTransitiveOnFlag D K ({i}ᶜ) n hgen
  rw [card_not_mem_parabolicRoots_A K l ht i] at hdim
  have hr : (DynkinType.A l).rank = l := rfl
  have hnr : (DynkinType.A l).numRoots = l * (l + 1) := DynkinType.numRoots_A l
  have hsq : l + l * (l + 1) + 1 = (l + 1) ^ 2 := by ring
  rw [mul_assoc] at hge
  omega

end TypeASerre

/-! ### Section 2: Full `GL_{l + 1}(K)` Adjoint Lift -/

section GLAdjointLift

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

private def IsAdjointLifted {l : ℕ} {ht : (DynkinType.A l).Valid}
    (D : (DynkinType.A l).ChevalleyDatum ht) (M : Matrix (Fin (l + 1)) (Fin (l + 1)) K) : Prop :=
  ∃ g : D.points K, ∀ X : SlMat (l + 1) K,
    (slLieEquiv K l ht (adjointLieEquiv D K g ((slLieEquiv K l ht).symm X))).val =
      M * X.val * M⁻¹

private lemma isAdjointLifted_one {l : ℕ} {ht : (DynkinType.A l).Valid}
    (D : (DynkinType.A l).ChevalleyDatum ht) :
    IsAdjointLifted K D 1 := by
  refine ⟨1, fun X ↦ ?_⟩
  simp [adjointLieEquiv_one]

private lemma isAdjointLifted_mul {l : ℕ} {ht : (DynkinType.A l).Valid}
    (D : (DynkinType.A l).ChevalleyDatum ht) {M₁ M₂ : Matrix (Fin (l + 1)) (Fin (l + 1)) K}
    (h₁ : IsAdjointLifted K D M₁) (h₂ : IsAdjointLifted K D M₂) :
    IsAdjointLifted K D (M₁ * M₂) := by
  obtain ⟨g₁, hg₁⟩ := h₁
  obtain ⟨g₂, hg₂⟩ := h₂
  refine ⟨g₁ * g₂, fun X ↦ ?_⟩
  rw [adjointLieEquiv_mul]
  have hstep := hg₁ (slLieEquiv K l ht (adjointLieEquiv D K g₂ ((slLieEquiv K l ht).symm X)))
  rw [LieEquiv.symm_apply_apply] at hstep
  rw [hstep, hg₂ X, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]

private lemma isAdjointLifted_smul {l : ℕ} {ht : (DynkinType.A l).Valid}
    (D : (DynkinType.A l).ChevalleyDatum ht) {M : Matrix (Fin (l + 1)) (Fin (l + 1)) K}
    (hMdet : M.det ≠ 0) (hM : IsAdjointLifted K D M) {c : K} (hc : c ≠ 0) :
    IsAdjointLifted K D (c • M) := by
  obtain ⟨g, hg⟩ := hM
  refine ⟨g, fun X ↦ ?_⟩
  have hinv : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet)]
  rw [hinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ hc, one_smul]
  exact hg X

omit [IsAlgClosed K] in
private lemma rat_half_smul_eq_half_smul_sl {M : Type*} [AddCommGroup M] [Module K M]
    (hM : Module ℚ M) (v : M) :
    @HSMul.hSMul ℚ M M (@instHSMul ℚ M hM.toDistribMulAction.toSMul) (2⁻¹ : ℚ) v =
      (2⁻¹ : K) • v := by
  let _ : Module ℚ M := hM
  apply smul_right_injective M (two_ne_zero : (2 : K) ≠ 0)
  dsimp only
  have h2K : (2 : K) • ((2⁻¹ : ℚ) • v) = (2 : ℕ) • ((2⁻¹ : ℚ) • v) := by
    rw [← Nat.cast_smul_eq_nsmul K 2]; norm_num
  have h2Q : (2 : ℕ) • ((2⁻¹ : ℚ) • v) = v := by
    rw [← Nat.cast_smul_eq_nsmul ℚ 2, smul_smul]; norm_num
  rw [h2K, h2Q, smul_smul]; norm_num

private lemma expAd_val_of_sq_zero {l : ℕ} {ht : (DynkinType.A l).Valid}
    (D : (DynkinType.A l).ChevalleyDatum ht) (γ : Fin (DynkinType.A l).numRoots) (u : K)
    (A : Matrix (Fin (l + 1)) (Fin (l + 1)) K)
    (hA : (slLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ] (DynkinType.A l).chevalleySystem ht γ)).val = A)
    (hsq : A * A = 0) :
    ∀ X : SlMat (l + 1) K,
      (slLieEquiv K l ht (adjointLieEquiv D K
        (D.rootSubgroupPoints γ K (Multiplicative.ofAdd u)) ((slLieEquiv K l ht).symm X))).val =
        (1 + u • A) * X.val * (1 + u • A)⁻¹ := by
  intro X
  let φ := slLieEquiv K l ht
  let hRL : LieAlgebra ℚ (K ⊗[ℚ] (DynkinType.A l).lieAlgebra ht) :=
    TauCeti.ratLieAlgebra K (K ⊗[ℚ] (DynkinType.A l).lieAlgebra ht)
  let _ : LieAlgebra ℚ (K ⊗[ℚ] (DynkinType.A l).lieAlgebra ht) := hRL
  let x := u • ((1 : K) ⊗ₜ[ℚ] (DynkinType.A l).chevalleySystem ht γ)
  have hnil : IsNilpotent
      (LieAlgebra.ad K (K ⊗[ℚ] (DynkinType.A l).lieAlgebra ht) x) :=
    isNilpotent_ad_smul_one_tmul_chevalleySystem (DynkinType.A l) ht K γ u
  have hadj : adjointLieEquiv D K (D.rootSubgroupPoints γ K (Multiplicative.ofAdd u))
      (φ.symm X) = TauCeti.expAd (K := K) x hnil.exists_pow_apply_eq_zero (φ.symm X) := by
    rw [← adjointAction_smul, adjointAction_rootSubgroupPoints]
    rfl
  have hφx : (φ x).val = u • A := by
    change (φ (u • ((1 : K) ⊗ₜ[ℚ] (DynkinType.A l).chevalleySystem ht γ))).val = u • A
    rw [map_smul, SetLike.val_smul, hA]
  have hsqU : (u • A) * (u • A) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hsq, smul_zero, smul_zero]
  have hbr1 : (φ ⁅x, φ.symm X⁆).val = (u • A) * X.val - X.val * (u • A) := by
    rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, sl_bracket_val, hφx]
  have hbr2 :
      (φ ⁅x, ⁅x, φ.symm X⁆⁆).val = -((2 : K) • ((u • A) * X.val * (u • A))) := by
    rw [LieEquiv.map_lie, sl_bracket_val, hφx, hbr1]
    simp only [mul_sub, sub_mul, ← Matrix.mul_assoc, hsqU, Matrix.zero_mul, zero_sub]
    rw [Matrix.mul_assoc (u • A) X.val (u • A), Matrix.mul_assoc X.val (u • A) (u • A),
      hsqU, Matrix.mul_zero, sub_zero, two_smul]
    abel
  have hbr3 : ⁅x, ⁅x, ⁅x, φ.symm X⁆⁆⁆ = 0 := by
    apply φ.injective
    apply Subtype.ext
    rw [map_zero, ZeroMemClass.coe_zero]
    change (φ ⁅x, ⁅x, ⁅x, φ.symm X⁆⁆⁆).val = 0
    rw [LieEquiv.map_lie, sl_bracket_val, hφx, hbr2]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← Matrix.mul_assoc A (A * X.val) A, ← Matrix.mul_assoc A A X.val,
      hsq, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_assoc (A * X.val) A A, hsq,
      Matrix.mul_zero]
    simp
  rw [hadj, TauCeti.expAd_apply_of_lie_lie_lie_eq_zero _ hbr3]
  have hq := rat_half_smul_eq_half_smul_sl K hRL.toModule ⁅x, ⁅x, φ.symm X⁆⁆
  rw [hq, map_add, map_add, map_smul, LieEquiv.apply_symm_apply]
  change X.val + (φ ⁅x, φ.symm X⁆).val + (2⁻¹ : K) • (φ ⁅x, ⁅x, φ.symm X⁆⁆).val = _
  rw [hbr1, hbr2, smul_neg, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hinv : (1 + u • A)⁻¹ = 1 - u • A := by
    apply Matrix.inv_eq_right_inv
    simp only [add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hsqU]
    abel
  rw [hinv]
  simp only [add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

private lemma isAdjointLifted_transvection_succ {l : ℕ} {ht : (DynkinType.A l).Valid}
    (D : (DynkinType.A l).ChevalleyDatum ht) (j : Fin l) (u : K) :
    IsAdjointLifted K D (Matrix.transvection j.castSucc j.succ u) := by
  let j' : Fin (DynkinType.A l).rank := j
  refine ⟨D.rootSubgroupPoints ((DynkinType.A l).simpleIndex ht j') K (Multiplicative.ofAdd u),
    fun X ↦ ?_⟩
  have hA : (slLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ]
      (DynkinType.A l).chevalleySystem ht ((DynkinType.A l).simpleIndex ht j'))).val =
      Matrix.single j.castSucc j.succ (1 : K) := by
    rw [(DynkinType.A l).chevalleySystem_simpleIndex ht j', slLieEquiv_e]
    rfl
  have hsq : Matrix.single j.castSucc j.succ (1 : K) * Matrix.single j.castSucc j.succ (1 : K) =
      0 := by
    rw [single_one_mul_single_one]
    simp [j.castSucc_lt_succ.ne.symm]
  have heq := expAd_val_of_sq_zero K D ((DynkinType.A l).simpleIndex ht j') u
    (Matrix.single j.castSucc j.succ 1) hA hsq X
  have htr : (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) K) +
      u • Matrix.single j.castSucc j.succ (1 : K) = Matrix.transvection j.castSucc j.succ u := by
    simp [Matrix.transvection, Matrix.smul_single]
  rwa [htr] at heq

private lemma isAdjointLifted_transvection_pred {l : ℕ} {ht : (DynkinType.A l).Valid}
    (D : (DynkinType.A l).ChevalleyDatum ht) (j : Fin l) (u : K) :
    IsAdjointLifted K D (Matrix.transvection j.succ j.castSucc u) := by
  let j' : Fin (DynkinType.A l).rank := j
  let γ := ((DynkinType.A l).simplyConnectedRootDatum ht).reflectionPerm
    ((DynkinType.A l).simpleIndex ht j') ((DynkinType.A l).simpleIndex ht j')
  refine ⟨D.rootSubgroupPoints γ K (Multiplicative.ofAdd u), fun X ↦ ?_⟩
  have hA : (slLieEquiv K l ht ((1 : K) ⊗ₜ[ℚ]
      (DynkinType.A l).chevalleySystem ht γ)).val = Matrix.single j.succ j.castSucc (1 : K) := by
    rw [(DynkinType.A l).chevalleySystem_reflectionPerm_simpleIndex ht j', slLieEquiv_f]
    rfl
  have hsq : Matrix.single j.succ j.castSucc (1 : K) * Matrix.single j.succ j.castSucc (1 : K) =
      0 := by
    rw [single_one_mul_single_one]
    simp [j.castSucc_lt_succ.ne]
  have heq := expAd_val_of_sq_zero K D γ u (Matrix.single j.succ j.castSucc 1) hA hsq X
  have htr : (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) K) +
      u • Matrix.single j.succ j.castSucc (1 : K) = Matrix.transvection j.succ j.castSucc u := by
    simp [Matrix.transvection, Matrix.smul_single]
  rwa [htr] at heq

omit [IsAlgClosed K] [CharZero K] in
private lemma transvection_commutator {N : ℕ} {a b c : Fin N} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (u : K) :
    Matrix.transvection a b u * Matrix.transvection b c 1 *
      Matrix.transvection a b (-u) * Matrix.transvection b c (-1) = Matrix.transvection a c u := by
  simp only [Matrix.transvection, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    single_mul_single_eq, hab.symm, hbc.symm, hac.symm, ↓reduceIte, add_zero]
  ext p q
  simp only [Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> ring

private lemma isAdjointLifted_transvection {l : ℕ} {ht : (DynkinType.A l).Valid}
    (D : (DynkinType.A l).ChevalleyDatum ht) (a b : Fin (l + 1)) (hab : a ≠ b) (u : K) :
    IsAdjointLifted K D (Matrix.transvection a b u) := by
  have hmain : ∀ d : ℕ, ∀ (a b : Fin (l + 1)), a ≠ b →
      (if a.1 < b.1 then b.1 - a.1 else a.1 - b.1) = d →
      ∀ u : K, IsAdjointLifted K D (Matrix.transvection a b u) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a b hab hd u
      by_cases hlt : a.1 < b.1
      · simp only [hlt, ↓reduceIte] at hd
        by_cases hd1 : d = 1
        · let j : Fin l := ⟨a.1, by omega⟩
          have ha : a = j.castSucc := rfl
          have hb : b = j.succ := Fin.ext (by simp [j]; omega)
          rw [ha, hb]
          exact isAdjointLifted_transvection_succ K D j u
        · have hd2 : 2 ≤ d := by omega
          let c : Fin (l + 1) := ⟨a.1 + 1, by omega⟩
          have hcval : c.1 = a.1 + 1 := rfl
          have hac : a ≠ c := fun h ↦ by have := congrArg Fin.val h; omega
          have hcb : c ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
          have hd_ac : (if a.1 < c.1 then c.1 - a.1 else a.1 - c.1) = 1 := by
            simp only [show a.1 < c.1 by omega, ↓reduceIte]; omega
          have hd_cb : (if c.1 < b.1 then b.1 - c.1 else c.1 - b.1) = d - 1 := by
            simp only [show c.1 < b.1 by omega, ↓reduceIte]; omega
          have h1 := ih 1 (by omega) a c hac hd_ac u
          have h2 := ih (d - 1) (by omega) c b hcb hd_cb 1
          have h3 := ih 1 (by omega) a c hac hd_ac (-u)
          have h4 := ih (d - 1) (by omega) c b hcb hd_cb (-1)
          rw [← transvection_commutator K hac hcb hab u]
          exact isAdjointLifted_mul K D
            (isAdjointLifted_mul K D (isAdjointLifted_mul K D h1 h2) h3) h4
      · simp only [hlt, ↓reduceIte] at hd
        have hgt : b.1 < a.1 := by
          have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
          omega
        by_cases hd1 : d = 1
        · let j : Fin l := ⟨b.1, by omega⟩
          have hb : b = j.castSucc := rfl
          have ha : a = j.succ := Fin.ext (by simp [j]; omega)
          rw [ha, hb]
          exact isAdjointLifted_transvection_pred K D j u
        · have hd2 : 2 ≤ d := by omega
          let c : Fin (l + 1) := ⟨b.1 + 1, by omega⟩
          have hcval : c.1 = b.1 + 1 := rfl
          have hac : a ≠ c := fun h ↦ by have := congrArg Fin.val h; omega
          have hcb : c ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
          have hd_ac : (if a.1 < c.1 then c.1 - a.1 else a.1 - c.1) = d - 1 := by
            simp only [show ¬ a.1 < c.1 by omega, ↓reduceIte]; omega
          have hd_cb : (if c.1 < b.1 then b.1 - c.1 else c.1 - b.1) = 1 := by
            simp only [show ¬ c.1 < b.1 by omega, ↓reduceIte]; omega
          have h1 := ih (d - 1) (by omega) a c hac hd_ac u
          have h2 := ih 1 (by omega) c b hcb hd_cb 1
          have h3 := ih (d - 1) (by omega) a c hac hd_ac (-u)
          have h4 := ih 1 (by omega) c b hcb hd_cb (-1)
          rw [← transvection_commutator K hac hcb hab u]
          exact isAdjointLifted_mul K D
            (isAdjointLifted_mul K D (isAdjointLifted_mul K D h1 h2) h3) h4
  exact hmain _ a b hab rfl u

private def pairDiag {N : ℕ} (a b : Fin N) (t : K) : Matrix (Fin N) (Fin N) K :=
  Matrix.diagonal fun k ↦ if k = a then t else if k = b then t⁻¹ else 1

omit [IsAlgClosed K] [CharZero K] in
private lemma whitehead_pairDiag {N : ℕ} {a b : Fin N} (hab : a ≠ b) {t : K} (ht : t ≠ 0) :
    let W : K → Matrix (Fin N) (Fin N) K := fun s ↦
      Matrix.transvection a b s * Matrix.transvection b a (-s⁻¹) * Matrix.transvection a b s
    W t * W (-1) = pairDiag K a b t := by
  intro W
  have hW (s : K) (hs : s ≠ 0) :
      W s = 1 + Matrix.single a a (-1 : K) + Matrix.single b b (-1 : K) +
        Matrix.single a b s + Matrix.single b a (-s⁻¹) := by
    have h1 : s * (-s⁻¹) = -1 := by rw [mul_neg, mul_inv_cancel₀ hs]
    have h2 : (-s⁻¹) * s = -1 := by rw [neg_mul, inv_mul_cancel₀ hs]
    dsimp only [W, Matrix.transvection]
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, single_mul_single_eq,
      hab.symm, ↓reduceIte, add_zero, h1, h2, neg_one_mul]
    ext p q
    simp only [Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> ring
  rw [hW t ht, hW (-1) (neg_ne_zero.mpr one_ne_zero)]
  have hm1 : -(-1 : K)⁻¹ = 1 := by simp
  rw [hm1]
  have hprod :
      (1 + Matrix.single a a (-1 : K) + Matrix.single b b (-1 : K) +
          Matrix.single a b t + Matrix.single b a (-t⁻¹)) *
        (1 + Matrix.single a a (-1 : K) + Matrix.single b b (-1 : K) +
          Matrix.single a b (-1 : K) + Matrix.single b a (1 : K)) =
        1 + Matrix.single a a (t - 1) + Matrix.single b b (t⁻¹ - 1) := by
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, single_mul_single_eq,
      hab, hab.symm, ↓reduceIte, add_zero]
    ext p q
    simp only [Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> ring
  rw [hprod]
  ext p q
  simp only [pairDiag, Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  by_cases hpq : p = q
  · subst hpq
    by_cases hpa : p = a
    · subst hpa; simp [hab.symm]
    · by_cases hpb : p = b
      · subst hpb; simp [hab, hpa]
      · simp [hpa, hpb, Ne.symm hpa, Ne.symm hpb]
  · simp only [hpq, ↓reduceIte]
    have h1 : ¬ (a = p ∧ a = q) := fun h ↦ hpq (h.1.symm.trans h.2)
    have h2 : ¬ (b = p ∧ b = q) := fun h ↦ hpq (h.1.symm.trans h.2)
    simp [h1, h2]

private lemma isAdjointLifted_pairDiag {l : ℕ} {ht : (DynkinType.A l).Valid}
    (D : (DynkinType.A l).ChevalleyDatum ht) {a b : Fin (l + 1)} (hab : a ≠ b)
    {t : K} (ht0 : t ≠ 0) :
    IsAdjointLifted K D (pairDiag K a b t) := by
  rw [← whitehead_pairDiag K hab ht0]
  refine isAdjointLifted_mul K D ?_ ?_
  · exact isAdjointLifted_mul K D
      (isAdjointLifted_mul K D (isAdjointLifted_transvection K D a b hab t)
        (isAdjointLifted_transvection K D b a hab.symm (-t⁻¹)))
      (isAdjointLifted_transvection K D a b hab t)
  · exact isAdjointLifted_mul K D
      (isAdjointLifted_mul K D (isAdjointLifted_transvection K D a b hab (-1))
        (isAdjointLifted_transvection K D b a hab.symm (-(-1 : K)⁻¹)))
      (isAdjointLifted_transvection K D a b hab (-1))

private lemma isAdjointLifted_diagonal_of_prod_eq_one {l : ℕ} {ht : (DynkinType.A l).Valid}
    (D : (DynkinType.A l).ChevalleyDatum ht) (d : Fin (l + 1) → K)
    (hprod : ∏ k : Fin (l + 1), d k = 1) :
    IsAdjointLifted K D (Matrix.diagonal d) := by
  have hd_ne : ∀ k : Fin (l + 1), d k ≠ 0 := by
    intro k hk
    have h0 : ∏ j : Fin (l + 1), d j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) hk
    exact one_ne_zero (hprod.symm.trans h0)
  have hind : ∀ m : ℕ, (hm : m ≤ l) →
      IsAdjointLifted K D (Matrix.diagonal fun k : Fin (l + 1) ↦
        if k.1 < m then d k
        else if k = Fin.last l then (∏ j : Fin m, d ⟨j.1, by omega⟩)⁻¹ else 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hone : (Matrix.diagonal fun k : Fin (l + 1) ↦
          if k.1 < 0 then d k
          else if k = Fin.last l then (∏ j : Fin 0, d ⟨j.1, by omega⟩)⁻¹ else 1) = 1 := by
        ext a b
        by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
      rw [hone]
      exact isAdjointLifted_one K D
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      let a : Fin (l + 1) := ⟨m, by omega⟩
      have hal : a ≠ Fin.last l := by
        intro h; have := congrArg Fin.val h; simp [a] at this; omega
      have hstep := isAdjointLifted_mul K D hprev (isAdjointLifted_pairDiag K D hal (hd_ne a))
      have hmul :
          (Matrix.diagonal fun k : Fin (l + 1) ↦
              if k.1 < m then d k
              else if k = Fin.last l then (∏ j : Fin m, d ⟨j.1, by omega⟩)⁻¹ else 1) *
            pairDiag K a (Fin.last l) (d a) =
          Matrix.diagonal fun k : Fin (l + 1) ↦
            if k.1 < m + 1 then d k
            else if k = Fin.last l then (∏ j : Fin (m + 1), d ⟨j.1, by omega⟩)⁻¹ else 1 := by
        dsimp only [pairDiag]
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        ext k
        by_cases hkm : k.1 < m
        · have hkm1 : k.1 < m + 1 := by omega
          have hka : k ≠ a := fun h ↦ by subst h; simp [a] at hkm
          have hkl : k ≠ Fin.last l := fun h ↦ by subst h; simp at hkm; omega
          simp [hkm, hkm1, hka, hkl]
        · by_cases hka : k = a
          · subst hka
            have h1 : a.1 < m + 1 := by simp [a]
            simp [hkm, h1, hal]
          · have hkm1 : ¬ k.1 < m + 1 := by
              have hne : k.1 ≠ m := fun h ↦ hka (Fin.ext h)
              omega
            by_cases hkl : k = Fin.last l
            · subst hkl
              simp only [hkm, hkm1, hka, ↓reduceIte, Fin.prod_univ_castSucc, mul_inv_rev,
                mul_comm]
              rfl
            · simp [hkm, hkm1, hka, hkl]
      rwa [hmul] at hstep
  have hfin := hind l (le_refl l)
  have heq : (Matrix.diagonal fun k : Fin (l + 1) ↦
      if k.1 < l then d k
      else if k = Fin.last l then (∏ j : Fin l, d ⟨j.1, by omega⟩)⁻¹ else 1) =
      Matrix.diagonal d := by
    congr 1
    ext k
    by_cases hkl : k.1 < l
    · simp [hkl]
    · have hk_last : k = Fin.last l := Fin.ext (by simp; omega)
      subst hk_last
      simp only [hkl, ↓reduceIte]
      rw [Fin.prod_univ_castSucc] at hprod
      exact inv_eq_of_mul_eq_one_right hprod
  rwa [heq] at hfin

private lemma isAdjointLifted_diagonal {l : ℕ} {ht : (DynkinType.A l).Valid}
    (D : (DynkinType.A l).ChevalleyDatum ht) (d : Fin (l + 1) → K)
    (hdet : (Matrix.diagonal d).det ≠ 0) :
    IsAdjointLifted K D (Matrix.diagonal d) := by
  rw [Matrix.det_diagonal] at hdet
  obtain ⟨c, hc⟩ :=
    IsAlgClosed.exists_pow_nat_eq (∏ k : Fin (l + 1), d k)⁻¹ (Nat.succ_pos l)
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero l)] at hc
    exact inv_ne_zero hdet hc.symm
  let d' : Fin (l + 1) → K := fun k ↦ c * d k
  have hprod : ∏ k : Fin (l + 1), d' k = 1 := by
    simp only [d', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hc, inv_mul_cancel₀ hdet]
  have hdet' : (Matrix.diagonal d').det ≠ 0 := by
    rw [Matrix.det_diagonal, hprod]; exact one_ne_zero
  have hlift' := isAdjointLifted_diagonal_of_prod_eq_one K D d' hprod
  have hsmul : c⁻¹ • Matrix.diagonal d' = Matrix.diagonal d := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, d', smul_eq_mul]
    split_ifs with h
    · rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    · simp
  rw [← hsmul]
  exact isAdjointLifted_smul K D hdet' hlift' (inv_ne_zero hc_ne)

private theorem isAdjointLifted_of_det_ne_zero {l : ℕ} {ht : (DynkinType.A l).Valid}
    (D : (DynkinType.A l).ChevalleyDatum ht) (M : Matrix (Fin (l + 1)) (Fin (l + 1)) K)
    (hdet : M.det ≠ 0) :
    IsAdjointLifted K D M :=
  Matrix.diagonal_transvection_induction_of_det_ne_zero (IsAdjointLifted K D) M hdet
    (isAdjointLifted_diagonal K D)
    (fun t ↦ by
      rw [Matrix.TransvectionStruct.toMatrix_mk]
      exact isAdjointLifted_transvection K D t.i t.j t.hij t.c)
    (fun _ _ _ _ hA hB ↦ isAdjointLifted_mul K D hA hB)

end GLAdjointLift

/-! ### Section 3: Trace Duality, Castling Strong Induction, and Type $A_l$ Classification -/

section TypeABridge

variable (K : Type u) [Field K]

private lemma exists_linearEquiv_map_stdSub {N p : ℕ} (hp : p ≤ N)
    (U : Submodule K (Fin N → K)) (hU : Module.finrank K U = p) :
    let Ustd : Submodule K (Fin N → K) :=
      { carrier := {v | ∀ a : Fin N, p ≤ a.1 → v a = 0}
        add_mem' := fun hx hy a ha ↦ by simp [hx a ha, hy a ha]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun c x hx a ha ↦ by simp [hx a ha] }
    ∃ M : Matrix (Fin N) (Fin N) K,
      M.det ≠ 0 ∧ ∀ v : Fin N → K, M *ᵥ v ∈ U ↔ v ∈ Ustd := by
  intro Ustd
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  obtain ⟨Cstd, hCstd⟩ := Submodule.exists_isCompl Ustd
  have hfin_std : Module.finrank K Ustd = p := by
    let e : (Fin p → K) ≃ₗ[K] Ustd :=
      { toFun := fun v ↦ ⟨fun a ↦ if h : a.1 < p then v ⟨a.1, h⟩ else 0,
          fun a ha ↦ by simp [show ¬ a.1 < p by omega]⟩
        invFun := fun v r ↦ v.1 ⟨r.1, by omega⟩
        left_inv := fun v ↦ funext fun r ↦ by simp [r.2]
        right_inv := fun v ↦ Subtype.ext (funext fun a ↦ by
          dsimp only
          split_ifs with h
          · rfl
          · exact (v.2 a (by omega)).symm)
        map_add' := fun u v ↦ Subtype.ext (funext fun a ↦ by
          change (if h : a.1 < p then (u + v) ⟨a.1, h⟩ else 0) =
            (if h : a.1 < p then u ⟨a.1, h⟩ else 0) + (if h : a.1 < p then v ⟨a.1, h⟩ else 0)
          split_ifs <;> simp)
        map_smul' := fun c u ↦ Subtype.ext (funext fun a ↦ by
          change (if h : a.1 < p then (c • u) ⟨a.1, h⟩ else 0) =
            c * (if h : a.1 < p then u ⟨a.1, h⟩ else 0)
          split_ifs <;> simp) }
    rw [← e.finrank_eq, Module.finrank_fin_fun]
  have hfin_C : Module.finrank K Cstd = Module.finrank K C := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hCstd
    have h2 := Submodule.finrank_add_eq_of_isCompl hC
    rw [hfin_std] at h1
    rw [hU] at h2
    omega
  let eU : Ustd ≃ₗ[K] U := LinearEquiv.ofFinrankEq Ustd U (by rw [hfin_std, hU])
  let eC : Cstd ≃ₗ[K] C := LinearEquiv.ofFinrankEq Cstd C hfin_C
  let eDom : (Ustd × Cstd) ≃ₗ[K] (Fin N → K) := Submodule.prodEquivOfIsCompl Ustd Cstd hCstd
  let eCod : (U × C) ≃ₗ[K] (Fin N → K) := Submodule.prodEquivOfIsCompl U C hC
  let e : (Fin N → K) ≃ₗ[K] (Fin N → K) := eDom.symm.trans ((eU.prodCongr eC).trans eCod)
  let M : Matrix (Fin N) (Fin N) K := LinearMap.toMatrix' e.toLinearMap
  have hM_mulVec : ∀ v, M *ᵥ v = e v := fun v ↦ by
    simp [M]
  have hM_det : M.det ≠ 0 := by
    let Minv : Matrix (Fin N) (Fin N) K := LinearMap.toMatrix' e.symm.toLinearMap
    have hmul : M * Minv = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
        ext v; simp
      rw [this, LinearMap.toMatrix'_id]
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  refine ⟨M, hM_det, fun v ↦ ?_⟩
  rw [hM_mulVec]
  constructor
  · intro hev
    have hpair : eDom.symm v = (eU.symm ⟨e v, hev⟩, 0) := by
      apply (eU.prodCongr eC).injective
      apply eCod.injective
      change e v = (eU (eU.symm ⟨e v, hev⟩)).1 + (eC 0).1
      simp
    have hv_eq : v = (eU.symm ⟨e v, hev⟩).1 := by
      have h1 := congrArg eDom hpair
      rw [eDom.apply_symm_apply] at h1
      simpa [eDom] using h1
    rw [hv_eq]
    exact (eU.symm ⟨e v, hev⟩).2
  · intro hv
    have hpair : eDom.symm v = (⟨v, hv⟩, 0) := by
      apply eDom.injective
      rw [eDom.apply_symm_apply]
      simp [eDom]
    have hev : e v = (eU ⟨v, hv⟩).1 := by
      change eCod ((eU.prodCongr eC) (eDom.symm v)) = _
      rw [hpair]
      simp [eCod]
    rw [hev]
    exact (eU ⟨v, hv⟩).2

private theorem isGenericallyTransitiveOnFlag_A_of_isQuiverDualInj {l : ℕ}
    {ht : (DynkinType.A l).Valid} (D : (DynkinType.A l).ChevalleyDatum ht)
    [IsAlgClosed K] [CharZero K] (i : Fin (DynkinType.A l).rank) {n : ℕ}
    (hq : ∃ U : Fin n → Submodule K (Fin (l + 1) → K),
      (∀ k, Module.finrank K (U k) = i.1 + 1) ∧
      ∀ F : Fin n → ((Fin (l + 1) → K) →ₗ[K] (Fin (l + 1) → K)),
        (∀ k, LinearMap.range (F k) ≤ U k) →
        (∀ k, U k ≤ LinearMap.ker (F k)) →
        (∑ k, F k = 0) →
        ∀ k, F k = 0) :
    IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n := by
  have hi : i.1 < l := by simpa [DynkinType.rank_A] using i.2
  let N := l + 1
  let p := i.1 + 1
  let φ := slLieEquiv K l ht
  let Ustd : Submodule K (Fin N → K) :=
    { carrier := {v | ∀ a : Fin N, p ≤ a.1 → v a = 0}
      add_mem' := fun hx hy a ha ↦ by simp [hx a ha, hy a ha]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c x hx a ha ↦ by simp [hx a ha] }
  obtain ⟨U, hUdim, hUinj⟩ := hq
  have hM_ex : ∀ k : Fin n, ∃ M : Matrix (Fin N) (Fin N) K,
      M.det ≠ 0 ∧ ∀ v : Fin N → K, M *ᵥ v ∈ U k ↔ v ∈ Ustd :=
    fun k ↦ exists_linearEquiv_map_stdSub K (by omega) (U k) (hUdim k)
  choose M hMdet hMmap using hM_ex
  have hg_ex : ∀ k : Fin n, ∃ g : D.points K, ∀ X : SlMat N K,
      (φ (adjointLieEquiv D K g (φ.symm X))).val = M k * X.val * (M k)⁻¹ :=
    fun k ↦ isAdjointLifted_of_det_ne_zero K D (M k) (hMdet k)
  choose g hg using hg_ex
  rw [isGenericallyTransitiveOnFlag_iff_exists_surjective_adjoint D K ({i}ᶜ) n]
  refine ⟨g, ?_⟩
  -- Transfer surjectivity to `sl_N(K)` via `φ`
  let stab (k : Fin n) : Submodule K (SlMat N K) :=
    { carrier := {X | ∀ v ∈ U k, X.val *ᵥ v ∈ U k}
      add_mem' := fun hX hY v hv ↦ by
        rw [AddSubmonoid.coe_add, Matrix.add_mulVec]
        exact (U k).add_mem (hX v hv) (hY v hv)
      zero_mem' := fun v _ ↦ by simp
      smul_mem' := fun c X hX v hv ↦ by
        rw [SetLike.val_smul, Matrix.smul_mulVec]
        exact (U k).smul_mem c (hX v hv) }
  have hstab_eq (k : Fin n) (X : SlMat N K) :
      X ∈ stab k ↔
        φ.symm X ∈ (parabolicLieSubalgebra (DynkinType.A l) ht ({i}ᶜ) K).toSubmodule.map
          (adjointLieEquiv D K (g k)).toLinearMap := by
    have hMmul : M k * (M k)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (M k) (isUnit_iff_ne_zero.mpr (hMdet k))
    constructor
    · intro hX
      let Y : SlMat N K := ⟨(M k)⁻¹ * X.val * M k, by
        rw [mem_sl_iff, Matrix.trace_mul_cycle, hMmul, Matrix.one_mul]
        exact (mem_sl_iff K _).mp X.2⟩
      have hY_par : φ.symm Y ∈ parabolicLieSubalgebra (DynkinType.A l) ht ({i}ᶜ) K := by
        rw [mem_parabolicLieSubalgebra_A_iff K l ht i, LieEquiv.apply_symm_apply]
        intro a b ha hb
        have heb : Pi.single b (1 : K) ∈ Ustd := by
          intro c hc
          have hne : c ≠ b := by intro h; subst h; omega
          simp [hne]
        have hMb : M k *ᵥ Pi.single b (1 : K) ∈ U k := (hMmap k _).mpr heb
        have hXM : X.val *ᵥ (M k *ᵥ Pi.single b (1 : K)) ∈ U k := hX _ hMb
        have hYM : M k *ᵥ (Y.val *ᵥ Pi.single b (1 : K)) ∈ U k := by
          have : M k *ᵥ (Y.val *ᵥ Pi.single b (1 : K)) =
              X.val *ᵥ (M k *ᵥ Pi.single b (1 : K)) := by
            simp only [Y, Matrix.mulVec_mulVec, Matrix.mul_assoc,
              ← Matrix.mul_assoc (M k) (M k)⁻¹, hMmul, Matrix.one_mul]
          rwa [this]
        have hYstd : Y.val *ᵥ Pi.single b (1 : K) ∈ Ustd := (hMmap k _).mp hYM
        have h0 := hYstd a ha
        simpa [Matrix.mulVec_single] using h0
      refine ⟨φ.symm Y, hY_par, ?_⟩
      apply φ.injective; apply Subtype.ext
      change (φ (adjointLieEquiv D K (g k) (φ.symm Y))).val = (φ (φ.symm X)).val
      rw [LieEquiv.apply_symm_apply, hg k Y]
      change M k * ((M k)⁻¹ * X.val * M k) * (M k)⁻¹ = X.val
      calc M k * ((M k)⁻¹ * X.val * M k) * (M k)⁻¹
          = (M k * (M k)⁻¹) * X.val * (M k * (M k)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = X.val := by rw [hMmul, Matrix.one_mul, Matrix.mul_one]
    · rintro ⟨y, hy, hyX⟩ v hv
      have hXval : X.val = M k * (φ y).val * (M k)⁻¹ := by
        have h1 := congrArg (fun z ↦ (φ z).val) hyX
        rw [LieEquiv.apply_symm_apply] at h1
        have h2 := hg k (φ y)
        rw [LieEquiv.symm_apply_apply] at h2
        exact h1.symm.trans h2
      have hpar_y := (mem_parabolicLieSubalgebra_A_iff K l ht i y).mp hy
      have hw : (M k)⁻¹ *ᵥ v ∈ Ustd := by
        rw [← hMmap k, Matrix.mulVec_mulVec, hMmul, Matrix.one_mulVec]
        exact hv
      have hYw : (φ y).val *ᵥ ((M k)⁻¹ *ᵥ v) ∈ Ustd := by
        intro a ha
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases hb : b.1 < p
        · rw [hpar_y a b ha hb, zero_mul]
        · have hwb : ((M k)⁻¹ *ᵥ v) b = 0 := hw b (by omega)
          simp only [Matrix.mulVec, dotProduct] at hwb
          rw [hwb, mul_zero]
      have hMv : M k *ᵥ ((φ y).val *ᵥ ((M k)⁻¹ *ᵥ v)) ∈ U k := (hMmap k _).mpr hYw
      simpa only [hXval, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hMv
  -- Show linear map `Ψ : SlMat N K × (∀ k, stab k) →ₗ[K] (Fin n → SlMat N K)` is surjective
  let Ψ : (SlMat N K × (∀ k : Fin n, stab k)) →ₗ[K] (Fin n → SlMat N K) :=
    { toFun := fun q k ↦ q.1 + (q.2 k).1
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  have hΨ_surj : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hex : ∃ Z : Fin n → SlMat N K, Z ∉ LinearMap.range Ψ := by
      by_contra hall; push Not at hall; exact hne (eq_top_iff.mpr fun Z _ ↦ hall Z)
    obtain ⟨Z₀, hZ₀⟩ := hex
    obtain ⟨Λ, hΛrange, hΛZ₀⟩ := exists_dual_vanish_of_not_mem K (LinearMap.range Ψ) hZ₀
    have hN_ne : (N : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
    let projSl : Matrix (Fin N) (Fin N) K →ₗ[K] SlMat N K :=
      { toFun := fun A ↦ ⟨A - ((A.trace / (N : K)) • (1 : Matrix (Fin N) (Fin N) K)), by
          rw [mem_sl_iff, Matrix.trace_sub, Matrix.trace_smul,
            Matrix.trace_one, Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ hN_ne, sub_self]⟩
        map_add' := fun A B ↦ Subtype.ext (by
          change (A + B) - (((A + B).trace / (N : K)) • (1 : Matrix (Fin N) (Fin N) K)) =
            (A - ((A.trace / (N : K)) • 1)) + (B - ((B.trace / (N : K)) • 1))
          simp only [Matrix.trace_add, add_div, add_smul]
          abel)
        map_smul' := fun c A ↦ Subtype.ext (by
          change (c • A) - (((c • A).trace / (N : K)) • (1 : Matrix (Fin N) (Fin N) K)) =
            c • (A - ((A.trace / (N : K)) • 1))
          simp only [Matrix.trace_smul, smul_eq_mul, mul_div_assoc, mul_smul, smul_sub]) }
    have hprojSl_sl (X : SlMat N K) : projSl X.val = X := by
      apply Subtype.ext
      have htr : X.val.trace = 0 := (mem_sl_iff K _).mp X.2
      simp [projSl, htr]
    let μ (k : Fin n) : Matrix (Fin N) (Fin N) K →ₗ[K] K :=
      Λ.comp ((LinearMap.single K (fun _ : Fin n ↦ SlMat N K) k).comp projSl)
    let Fmat (k : Fin n) : Matrix (Fin N) (Fin N) K :=
      Matrix.of fun a b ↦ μ k (Matrix.single b a 1)
    have htrace_eq (k : Fin n) (A : Matrix (Fin N) (Fin N) K) :
        (Fmat k * A).trace = μ k A := by
      have hA : A = ∑ a : Fin N, ∑ b : Fin N, A b a • Matrix.single b a (1 : K) := by
        ext r c
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single r]
          · simp
          · intro b _ hbr; simp [hbr]
          · intro hnot; exact absurd (Finset.mem_univ r) hnot
        · intro a _ hac
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [hac]
        · intro hnot; exact absurd (Finset.mem_univ c) hnot
      conv_rhs => rw [hA, map_sum]
      simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fmat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    -- `∑ k, Fmat k = 0`
    have hsum_Fmat : ∑ k : Fin n, Fmat k = 0 := by
      have htr_all : ∀ A : Matrix (Fin N) (Fin N) K, ((∑ k : Fin n, Fmat k) * A).trace = 0 := by
        intro A
        rw [Finset.sum_mul, Matrix.trace_sum]
        simp_rw [htrace_eq]
        have hdiag : (fun _ : Fin n ↦ projSl A) ∈ LinearMap.range Ψ :=
          ⟨(projSl A, 0), funext fun _ ↦ by simp [Ψ]⟩
        have h0 := hΛrange _ hdiag
        have hfun : (fun _ : Fin n ↦ projSl A) =
            ∑ k : Fin n, Pi.single k (projSl A) := by
          ext k; simp
        rw [hfun, map_sum] at h0
        simpa [μ] using h0
      ext a b
      have h0 := htr_all (Matrix.single b a 1)
      have htr1 : ((∑ k : Fin n, Fmat k) * Matrix.single b a (1 : K)).trace =
          (∑ k : Fin n, Fmat k) a b := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro r _ hrb; simp [Ne.symm hrb]
          · intro hnot; exact absurd (Finset.mem_univ b) hnot
        · intro r _ hra
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          simp [Ne.symm hra]
        · intro hnot; exact absurd (Finset.mem_univ a) hnot
      exact htr1.symm.trans h0
    -- For every matrix `A` stabilizing `U k`, `(Fmat k * A).trace = 0`
    have htr_stab (k : Fin n) (A : Matrix (Fin N) (Fin N) K)
        (hA : ∀ v ∈ U k, A *ᵥ v ∈ U k) : (Fmat k * A).trace = 0 := by
      rw [htrace_eq]
      have hmem_stab : projSl A ∈ stab k := by
        intro v hv
        change (A - (A.trace / (N : K)) • (1 : Matrix (Fin N) (Fin N) K)) *ᵥ v ∈ U k
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        exact (U k).sub_mem (hA v hv) ((U k).smul_mem _ hv)
      classical
      have hmem_rg : Pi.single k (projSl A) ∈ LinearMap.range Ψ := by
        refine ⟨(0, fun j ↦ if hjk : j = k then hjk ▸ ⟨projSl A, hmem_stab⟩ else 0),
          funext fun j ↦ ?_⟩
        by_cases hjk : j = k
        · subst hjk; simp [Ψ]
        · simp [Ψ, hjk]
      simpa [μ] using hΛrange _ hmem_rg
    -- Convert to linear maps `F k : (Fin N → K) →ₗ[K] (Fin N → K)`
    let F : Fin n → ((Fin N → K) →ₗ[K] (Fin N → K)) :=
      fun k ↦ Matrix.toLin' (Fmat k)
    have hrank1_tr (k : Fin n) (v : Fin N → K) (α : Module.Dual K (Fin N → K)) :
        (Fmat k * Matrix.of (fun r c ↦ v r * α (Pi.single c 1))).trace = α (F k v) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
      have hFv : F k v = ∑ a : Fin N, (F k v a) • Pi.single a (1 : K) := by
        ext r; simp [Pi.single_apply]
      conv_rhs => rw [hFv, map_sum]
      simp only [map_smul, smul_eq_mul, F, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    have hFrange : ∀ k, LinearMap.range (F k) ≤ U k := by
      intro k _ ⟨v, hv⟩
      subst hv
      refine mem_of_forall_dual_vanish K (U k) (F k v) fun α hα ↦ ?_
      rw [← hrank1_tr k v α]
      refine htr_stab k _ fun w hw ↦ ?_
      have hAw : Matrix.of (fun r c ↦ v r * α (Pi.single c 1)) *ᵥ w = α w • v := by
        ext r
        have hw_sum : w = ∑ c : Fin N, w c • Pi.single c (1 : K) := by
          ext b; simp [Pi.single_apply]
        conv_rhs => rw [hw_sum, map_sum]
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          map_smul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hAw, hα w hw, zero_smul]
      exact (U k).zero_mem
    have hFker : ∀ k, U k ≤ LinearMap.ker (F k) := by
      intro k u hu
      rw [LinearMap.mem_ker]
      ext a
      let pr : Module.Dual K (Fin N → K) := LinearMap.proj (R := K) (φ := fun _ : Fin N ↦ K) a
      have h0 := htr_stab k (Matrix.of fun r c ↦ u r * pr (Pi.single c 1)) fun w _ ↦ by
        have hAw : Matrix.of (fun r c ↦ u r * pr (Pi.single c 1)) *ᵥ w = w a • u := by
          ext r
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
            pr, LinearMap.proj_apply, Pi.single_apply]
          rw [Finset.sum_eq_single a]
          · simp [mul_comm]
          · intro c _ hca; simp [Ne.symm hca]
          · intro hnot; exact absurd (Finset.mem_univ a) hnot
        rw [hAw]
        exact (U k).smul_mem _ hu
      rw [hrank1_tr k u pr] at h0
      exact h0
    have hFsum : ∑ k : Fin n, F k = 0 := by
      apply LinearMap.ext; intro v; ext a
      have := congrArg (fun M : Matrix (Fin N) (Fin N) K ↦ (M *ᵥ v) a) hsum_Fmat
      simpa [F, LinearMap.sum_apply, Matrix.sum_mulVec] using this
    have hF0 := hUinj F hFrange hFker hFsum
    -- Deduce `Λ Z₀ = 0`, contradicting `hΛZ₀`
    have hΛ0 : Λ Z₀ = 0 := by
      have hZ : Z₀ = ∑ k : Fin n, Pi.single k (Z₀ k) := by
        ext k; simp
      rw [hZ, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have h1 : Λ (Pi.single k (Z₀ k)) = μ k (Z₀ k).val := by
        simp [μ, hprojSl_sl]
      rw [h1, ← htrace_eq k (Z₀ k).val]
      have hFkmat : Fmat k = 0 := by
        ext a b
        have := congrArg
          (fun T : (Fin N → K) →ₗ[K] (Fin N → K) ↦ T (Pi.single b 1) a) (hF0 k)
        simpa [F, Matrix.mulVec_single] using this
      simp [hFkmat]
    exact hΛZ₀ hΛ0
  -- Pull surjectivity of `Ψ` back across `φ`
  intro Z
  obtain ⟨⟨X, Y⟩, hXY⟩ := hΨ_surj (fun k ↦ φ (Z k))
  have hY_ex : ∀ k : Fin n, ∃ y ∈ parabolicLieSubalgebra (DynkinType.A l) ht ({i}ᶜ) K,
      adjointLieEquiv D K (g k) y = φ.symm (Y k).1 := fun k ↦
    (hstab_eq k (Y k).1).mp (Y k).2
  choose y hy hy_eq using hY_ex
  refine ⟨(φ.symm X, fun k ↦ ⟨y k, hy k⟩), funext fun k ↦ ?_⟩
  apply φ.injective
  simp only [map_add, hy_eq k, LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply]
  exact congrFun hXY k

end TypeABridge

/-- For a valid type $A_l$ ($l \ge 1$, witnessed by `ht`), a Chevalley datum `D`, an algebraically
closed field `K` of characteristic zero, a $0$-indexed Dynkin node `i : Fin (DynkinType.A l).rank`
(corresponding to Bourbaki node $p = i + 1 \in \{1, \dots, l\}$), and `n : ℕ`, the Chevalley group
`D.points K` acts generically $n$-transitively on the maximal-parabolic Grassmannian for `{i}ᶜ`
($\cong \mathrm{Gr}(i + 1, l + 1)$) if and only if `n ≤ 2` or
`(DynkinType.A l).InPopovMaximalParabolicTable n (i.1 + 1)` (equivalently, `3 ≤ n` and
`n * (i.1 + 1) * (l + 1 - (i.1 + 1)) < (l + 1) ^ 2`). -/
theorem popov_typeA_iff {l : ℕ} {ht : (DynkinType.A l).Valid}
    (D : (DynkinType.A l).ChevalleyDatum ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin (DynkinType.A l).rank) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔
      n ≤ 2 ∨ (DynkinType.A l).InPopovMaximalParabolicTable n (i.1 + 1) := by
  have hl : 1 ≤ l := DynkinType.valid_A.mp ht
  have hi : i.1 < l := by simpa [DynkinType.rank_A] using i.2
  rw [DynkinType.inPopovMaximalParabolicTable_A]
  constructor
  · intro hgen
    by_cases hn : n ≤ 2
    · exact Or.inl hn
    · right
      refine ⟨hl, by omega, by omega, by omega, ?_⟩
      by_contra hge
      push Not at hge
      exact not_isGenericallyTransitiveOnFlag_A_of_ge K D i hge hgen
  · rintro (hn | ⟨_, hn3, _, _, hineq⟩)
    · exact isGenericallyTransitiveOnFlag_le_two D K ({i}ᶜ) hn
    · exact isGenericallyTransitiveOnFlag_A_of_isQuiverDualInj K D i
        (exists_quiverDualInj_of_ineq K (by omega) (by omega) hn3 hineq)

end TauCeti.PopovProof
