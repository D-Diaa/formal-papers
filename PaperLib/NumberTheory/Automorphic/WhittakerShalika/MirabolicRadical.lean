/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Upper Unipotent Matrices, the Mirabolic Subgroup, and the Abelian Root Radical on $\mathrm{GL}_n$

This module develops the foundational matrix-group carriers underlying Whittaker models and
mirabolic Fourier expansions on $\mathrm{GL}_n$ over an arbitrary commutative ring $R$, following
Shalika (1974), Piatetski-Shapiro (1979), and Jacquet--Shalika (1981):

* **Strictly upper-triangular nilpotence and upper unipotent subgroup**:
  `Automorphic.MirabolicGroup.IsStrictlyUpperTriangularMat`, nilpotence $N^n = 0$
  (`IsStrictlyUpperTriangularMat.pow_self_eq_zero`), explicit geometric-series inversion
  `Automorphic.MirabolicGroup.upperUnipotentInvMat`,
  `Automorphic.MirabolicGroup.IsUpperUnipotentMat`,
  `Automorphic.MirabolicGroup.mkUpperUnipotentGL`, and
  `Automorphic.MirabolicGroup.upperUnipotentSubgroup`;
* **Mirabolic subgroup**: `Automorphic.MirabolicGroup.IsMirabolicMat`, covector characterization
  `Automorphic.MirabolicGroup.isMirabolicMat_iff_vecMul_single`,
  `Automorphic.MirabolicGroup.mirabolicSubgroup`, and inclusion
  `Automorphic.MirabolicGroup.upperUnipotentSubgroup_le_mirabolicSubgroup`;
* **Levi block embedding and abelian root radical**: `Automorphic.MirabolicGroup.leviBlockGL`,
  `Automorphic.MirabolicGroup.leviToMirabolic`, `Automorphic.MirabolicGroup.mirabolicRadicalGL`,
  `Automorphic.MirabolicGroup.mirabolicRadicalSubgroup`, commutativity, additive-to-multiplicative
  isomorphism `Automorphic.MirabolicGroup.mirabolicRadicalEquiv`, and concrete integral witnesses
  including the Heisenberg non-commutativity of $U_3(\mathbb{Z})$.

## Main declarations

- `Automorphic.MirabolicGroup.IsStrictlyUpperTriangularMat`,
  `Automorphic.MirabolicGroup.IsUpperUnipotentMat`,
  `Automorphic.MirabolicGroup.mkUpperUnipotentGL`,
  `Automorphic.MirabolicGroup.upperUnipotentSubgroup`
- `Automorphic.MirabolicGroup.IsMirabolicMat`,
  `Automorphic.MirabolicGroup.mirabolicSubgroup`,
  `Automorphic.MirabolicGroup.upperUnipotentSubgroup_le_mirabolicSubgroup`
- `Automorphic.MirabolicGroup.leviBlockGL`, `Automorphic.MirabolicGroup.leviToMirabolic`,
  `Automorphic.MirabolicGroup.mirabolicRadicalGL`,
  `Automorphic.MirabolicGroup.mirabolicRadicalSubgroup`,
  `Automorphic.MirabolicGroup.mirabolicRadicalEquiv`
- `Automorphic.MirabolicGroup.intMirabolicTransvectionOne`,
  `Automorphic.MirabolicGroup.exists_mul_ne_mul_upperUnipotentSubgroup_three_int`
-/

public section

open Finset Matrix

namespace PaperLib.Automorphic.MirabolicGroup

/-! ### 1. Strictly Upper-Triangular Nilpotence and the Upper Unipotent Subgroup -/

section UpperUnipotent

variable {n : ℕ} {R : Type*} [CommRing R]

/-- A square matrix $N \in M_n(R)$ is strictly upper-triangular if $N_{i,j} = 0$ for $j \le i$. -/
@[expose] def IsStrictlyUpperTriangularMat (N : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j ≤ i → N i j = 0

/-- Definitional unfolding of `IsStrictlyUpperTriangularMat`. -/
theorem isStrictlyUpperTriangularMat_def (N : Matrix (Fin n) (Fin n) R) :
    IsStrictlyUpperTriangularMat N = (∀ i j : Fin n, j ≤ i → N i j = 0) :=
  rfl

/-- Characterization of `IsStrictlyUpperTriangularMat` by vanishing on and below the diagonal. -/
@[grind =]
theorem isStrictlyUpperTriangularMat_iff {N : Matrix (Fin n) (Fin n) R} :
    IsStrictlyUpperTriangularMat N ↔ ∀ i j : Fin n, j ≤ i → N i j = 0 :=
  Iff.rfl

/-- The zero matrix in $M_n(R)$ is strictly upper-triangular. -/
@[simp]
theorem isStrictlyUpperTriangularMat_zero :
    IsStrictlyUpperTriangularMat (0 : Matrix (Fin n) (Fin n) R) :=
  fun _ _ _ ↦ rfl

/-- Any off-diagonal elementary matrix $c E_{i,j}$ with $i < j$ is strictly upper-triangular. -/
theorem isStrictlyUpperTriangularMat_single_of_lt {i j : Fin n} (hij : i < j) (c : R) :
    IsStrictlyUpperTriangularMat (Matrix.single i j c) := by
  intro r s hrs
  apply Matrix.single_apply_of_ne
  rintro ⟨rfl, rfl⟩
  exact (lt_of_lt_of_le hij hrs).false

/-- Negation preserves strict upper-triangularity. -/
theorem IsStrictlyUpperTriangularMat.neg {N : Matrix (Fin n) (Fin n) R}
    (hN : IsStrictlyUpperTriangularMat N) :
    IsStrictlyUpperTriangularMat (-N) :=
  fun i j hij ↦ by simp [hN i j hij]

/-- Addition preserves strict upper-triangularity. -/
theorem IsStrictlyUpperTriangularMat.add {M N : Matrix (Fin n) (Fin n) R}
    (hM : IsStrictlyUpperTriangularMat M) (hN : IsStrictlyUpperTriangularMat N) :
    IsStrictlyUpperTriangularMat (M + N) :=
  fun i j hij ↦ by simp [hM i j hij, hN i j hij]

/-- Superdiagonal shift bound: if $N \in M_n(R)$ is strictly upper-triangular, then
$(N^k)_{i,j} = 0$ whenever $j < i + k$. -/
theorem IsStrictlyUpperTriangularMat.pow_apply_eq_zero_of_lt {N : Matrix (Fin n) (Fin n) R}
    (hN : IsStrictlyUpperTriangularMat N) (k : ℕ) {i j : Fin n} (hij : j.1 < i.1 + k) :
    (N ^ k) i j = 0 := by
  induction k generalizing j with
  | zero =>
    have hne : i ≠ j := by
      intro h
      subst h
      omega
    simp [hne]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hmi : m.1 < i.1 + k
    · rw [ih hmi, zero_mul]
    · rw [hN m j (Fin.le_def.mpr (by omega)), mul_zero]

/-- Every strictly upper-triangular matrix $N \in M_n(R)$ satisfies $N^n = 0$. -/
theorem IsStrictlyUpperTriangularMat.pow_self_eq_zero {N : Matrix (Fin n) (Fin n) R}
    (hN : IsStrictlyUpperTriangularMat N) :
    N ^ n = 0 := by
  ext i j
  exact hN.pow_apply_eq_zero_of_lt n (by omega)

private lemma mul_geom_sum_neg {M : Type*} [Ring M] (x : M) (m : ℕ) :
    (1 + x) * (∑ k ∈ Finset.range m, (-x) ^ k) = 1 - (-x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul, pow_succ]
    have hx : x * (-x) ^ m = -((-x) ^ m * (-x)) := by
      calc
        x * (-x) ^ m = -((-x) * (-x) ^ m) := by simp [neg_mul]
        _ = -((-x) ^ m * (-x)) := by rw [← pow_succ', ← pow_succ]
    rw [hx]
    abel

private lemma geom_sum_neg_mul {M : Type*} [Ring M] (x : M) (m : ℕ) :
    (∑ k ∈ Finset.range m, (-x) ^ k) * (1 + x) = 1 - (-x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_add, mul_one, pow_succ]
    have hx : (-x) ^ m * x = -((-x) ^ m * (-x)) := by simp [mul_neg]
    rw [hx]
    abel

/-- Right geometric-series inverse identity $(I_n + N) \sum_{k=0}^{n-1} (-N)^k = I_n$ for a strictly
upper-triangular matrix $N \in M_n(R)$. -/
theorem IsStrictlyUpperTriangularMat.one_add_mul_geom_sum {N : Matrix (Fin n) (Fin n) R}
    (hN : IsStrictlyUpperTriangularMat N) :
    (1 + N) * (∑ k ∈ Finset.range n, (-N) ^ k) = 1 := by
  rw [mul_geom_sum_neg, hN.neg.pow_self_eq_zero, sub_zero]

/-- Left geometric-series inverse identity $(\sum_{k=0}^{n-1} (-N)^k)(I_n + N) = I_n$ for a strictly
upper-triangular matrix $N \in M_n(R)$. -/
theorem IsStrictlyUpperTriangularMat.geom_sum_mul_one_add {N : Matrix (Fin n) (Fin n) R}
    (hN : IsStrictlyUpperTriangularMat N) :
    (∑ k ∈ Finset.range n, (-N) ^ k) * (1 + N) = 1 := by
  rw [geom_sum_neg_mul, hN.neg.pow_self_eq_zero, sub_zero]

/-- A matrix $A \in M_n(R)$ is upper unipotent if all diagonal entries equal $1$ and all entries
strictly below the diagonal vanish ($A_{i,j} = 0$ for $j < i$). -/
@[expose] def IsUpperUnipotentMat (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i : Fin n, A i i = 1) ∧ ∀ i j : Fin n, j < i → A i j = 0

/-- Definitional unfolding of `IsUpperUnipotentMat`. -/
theorem isUpperUnipotentMat_def (A : Matrix (Fin n) (Fin n) R) :
    IsUpperUnipotentMat A = ((∀ i : Fin n, A i i = 1) ∧ ∀ i j : Fin n, j < i → A i j = 0) :=
  rfl

/-- Characterization of `IsUpperUnipotentMat` by unit diagonal and lower-triangular vanishing. -/
@[grind =]
theorem isUpperUnipotentMat_iff {A : Matrix (Fin n) (Fin n) R} :
    IsUpperUnipotentMat A ↔ (∀ i : Fin n, A i i = 1) ∧ ∀ i j : Fin n, j < i → A i j = 0 :=
  Iff.rfl

/-- Diagonal entries of an upper unipotent matrix equal $1$. -/
theorem IsUpperUnipotentMat.diag_eq_one {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUpperUnipotentMat A) (i : Fin n) :
    A i i = 1 :=
  hA.1 i

/-- Entries strictly below the diagonal of an upper unipotent matrix vanish. -/
theorem IsUpperUnipotentMat.apply_eq_zero_of_lt {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUpperUnipotentMat A) {i j : Fin n} (hij : j < i) :
    A i j = 0 :=
  hA.2 i j hij

/-- Every upper unipotent matrix is upper-triangular in the sense of `Matrix.IsUpperTriangular`. -/
theorem IsUpperUnipotentMat.isUpperTriangular {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUpperUnipotentMat A) :
    A.IsUpperTriangular :=
  fun _ _ hij ↦ hA.2 _ _ hij

/-- Every upper unipotent matrix $A \in M_n(R)$ has determinant $1$. -/
theorem IsUpperUnipotentMat.det_eq_one {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUpperUnipotentMat A) :
    A.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular hA.isUpperTriangular]
  exact Finset.prod_eq_one fun i _ ↦ hA.1 i

/-- Subtracting $I_n$ from an upper unipotent matrix yields a strictly upper-triangular matrix. -/
theorem IsUpperUnipotentMat.isStrictlyUpperTriangularMat_sub_one {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUpperUnipotentMat A) :
    IsStrictlyUpperTriangularMat (A - 1) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp [hA.1 j]
  · have hne : i ≠ j := ne_of_gt hlt
    simp [hA.2 i j hlt, hne]

/-- If $N \in M_n(R)$ is strictly upper-triangular, then $I_n + N$ is upper unipotent. -/
theorem IsStrictlyUpperTriangularMat.isUpperUnipotentMat_one_add {N : Matrix (Fin n) (Fin n) R}
    (hN : IsStrictlyUpperTriangularMat N) :
    IsUpperUnipotentMat (1 + N) := by
  refine ⟨fun i ↦ by simp [hN i i (le_refl i)], fun i j hij ↦ ?_⟩
  have hne : i ≠ j := ne_of_gt hij
  simp [hne, hN i j (le_of_lt hij)]

/-- The identity matrix $I_n \in M_n(R)$ is upper unipotent. -/
@[simp]
theorem isUpperUnipotentMat_one :
    IsUpperUnipotentMat (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨fun _ ↦ Matrix.one_apply_eq _, fun _ _ hij ↦ Matrix.one_apply_ne (ne_of_gt hij)⟩

/-- Any elementary upper transvection $I_n + c E_{i,j}$ with $i < j$ is upper unipotent. -/
theorem isUpperUnipotentMat_transvection_of_lt {i j : Fin n} (hij : i < j) (c : R) :
    IsUpperUnipotentMat (Matrix.transvection i j c) :=
  (isStrictlyUpperTriangularMat_single_of_lt hij c).isUpperUnipotentMat_one_add

/-- The product of two upper unipotent matrices in $M_n(R)$ is upper unipotent. -/
theorem IsUpperUnipotentMat.mul {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsUpperUnipotentMat A) (hB : IsUpperUnipotentMat B) :
    IsUpperUnipotentMat (A * B) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.1 i, hB.1 i, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hA.2 i k hlt, zero_mul]
      · rw [hB.2 k i hgt, mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k < i
    · rw [hA.2 i k hki, zero_mul]
    · rw [hB.2 k j (lt_of_lt_of_le hij (not_lt.mp hki)), mul_zero]

/-- Explicit nilpotent geometric-series inverse $\sum_{k=0}^{n-1} (-(A - I_n))^k$ of an upper
unipotent matrix $A \in M_n(R)$. -/
@[expose] def upperUnipotentInvMat (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  ∑ k ∈ Finset.range n, (-(A - 1)) ^ k

/-- Definitional unfolding of `upperUnipotentInvMat`. -/
theorem upperUnipotentInvMat_def (A : Matrix (Fin n) (Fin n) R) :
    upperUnipotentInvMat A = ∑ k ∈ Finset.range n, (-(A - 1)) ^ k :=
  rfl

/-- Right inverse identity $A \cdot \mathrm{upperUnipotentInvMat}(A) = I_n$. -/
theorem IsUpperUnipotentMat.mul_upperUnipotentInvMat {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUpperUnipotentMat A) :
    A * upperUnipotentInvMat A = 1 := by
  calc
    A * upperUnipotentInvMat A = (1 + (A - 1)) * ∑ k ∈ Finset.range n, (-(A - 1)) ^ k := by
      rw [add_sub_cancel, upperUnipotentInvMat_def]
    _ = 1 := hA.isStrictlyUpperTriangularMat_sub_one.one_add_mul_geom_sum

/-- Left inverse identity $\mathrm{upperUnipotentInvMat}(A) \cdot A = I_n$. -/
theorem IsUpperUnipotentMat.upperUnipotentInvMat_mul {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUpperUnipotentMat A) :
    upperUnipotentInvMat A * A = 1 := by
  calc
    upperUnipotentInvMat A * A = (∑ k ∈ Finset.range n, (-(A - 1)) ^ k) * (1 + (A - 1)) := by
      rw [add_sub_cancel, upperUnipotentInvMat_def]
    _ = 1 := hA.isStrictlyUpperTriangularMat_sub_one.geom_sum_mul_one_add

/-- The geometric-series inverse `upperUnipotentInvMat A` of an upper unipotent matrix is itself
upper unipotent. -/
theorem IsUpperUnipotentMat.upperUnipotentInvMat {A : Matrix (Fin n) (Fin n) R}
    (hA : IsUpperUnipotentMat A) :
    IsUpperUnipotentMat (Automorphic.MirabolicGroup.upperUnipotentInvMat A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hN : IsStrictlyUpperTriangularMat (-(A - 1)) := hA.isStrictlyUpperTriangularMat_sub_one.neg
    rw [upperUnipotentInvMat_def, Finset.sum_range_succ', pow_zero]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [Matrix.add_apply, Matrix.sum_apply, Matrix.one_apply_eq]
      have h0 : ∑ k ∈ Finset.range m, ((-(A - 1)) ^ (k + 1)) i i = 0 :=
        Finset.sum_eq_zero fun k _ ↦ hN.pow_apply_eq_zero_of_lt (k + 1) (by omega)
      rw [h0, zero_add]
    · rw [Matrix.add_apply, Matrix.sum_apply, Matrix.one_apply_ne (ne_of_gt hij)]
      have h0 : ∑ k ∈ Finset.range m, ((-(A - 1)) ^ (k + 1)) i j = 0 :=
        Finset.sum_eq_zero fun k _ ↦ hN.pow_apply_eq_zero_of_lt (k + 1) (by omega)
      rw [h0, add_zero]

/-- Constructive unit in $\mathrm{GL}_n(R)$ associated to an upper unipotent matrix $A \in M_n(R)$
via nilpotent geometric-series inversion. -/
@[expose] def mkUpperUnipotentGL (A : Matrix (Fin n) (Fin n) R) (hA : IsUpperUnipotentMat A) :
    Matrix.GeneralLinearGroup (Fin n) R :=
  ⟨A, upperUnipotentInvMat A, hA.mul_upperUnipotentInvMat, hA.upperUnipotentInvMat_mul⟩

/-- Definitional unfolding of `mkUpperUnipotentGL`. -/
theorem mkUpperUnipotentGL_def (A : Matrix (Fin n) (Fin n) R) (hA : IsUpperUnipotentMat A) :
    mkUpperUnipotentGL A hA =
      ⟨A, upperUnipotentInvMat A, hA.mul_upperUnipotentInvMat, hA.upperUnipotentInvMat_mul⟩ :=
  rfl

/-- Underlying matrix of `mkUpperUnipotentGL A hA`. -/
@[simp, grind =]
theorem val_mkUpperUnipotentGL (A : Matrix (Fin n) (Fin n) R) (hA : IsUpperUnipotentMat A) :
    (mkUpperUnipotentGL A hA).val = A :=
  rfl

/-- Underlying matrix of `(mkUpperUnipotentGL A hA)⁻¹` equals `upperUnipotentInvMat A`. -/
@[simp, grind =]
theorem val_inv_mkUpperUnipotentGL (A : Matrix (Fin n) (Fin n) R) (hA : IsUpperUnipotentMat A) :
    (mkUpperUnipotentGL A hA)⁻¹.val = upperUnipotentInvMat A :=
  rfl

variable (n R) in
/-- The maximal upper unipotent subgroup $U_n(R) \le \mathrm{GL}_n(R)$ consisting of invertible
upper-triangular matrices with unit diagonal. -/
@[expose] def upperUnipotentSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := {g | IsUpperUnipotentMat g.val}
  one_mem' := isUpperUnipotentMat_one
  mul_mem' ha hb := ha.mul hb
  inv_mem' {g} hg := by
    change IsUpperUnipotentMat (g⁻¹).val
    have hinv : (g⁻¹).val = upperUnipotentInvMat g.val := by
      have heq : g⁻¹ = mkUpperUnipotentGL (upperUnipotentInvMat g.val) hg.upperUnipotentInvMat :=
        inv_eq_of_mul_eq_one_right (Units.ext hg.mul_upperUnipotentInvMat)
      exact congrArg Units.val heq
    rw [hinv]
    exact hg.upperUnipotentInvMat

variable (n R) in
/-- Definitional unfolding of `upperUnipotentSubgroup`. -/
theorem upperUnipotentSubgroup_def :
    (upperUnipotentSubgroup n R : Set (Matrix.GeneralLinearGroup (Fin n) R)) =
      {g | IsUpperUnipotentMat g.val} :=
  rfl

/-- Membership in `upperUnipotentSubgroup n R` is equivalent to `IsUpperUnipotentMat g.val`. -/
@[simp, grind =]
theorem mem_upperUnipotentSubgroup_iff {g : Matrix.GeneralLinearGroup (Fin n) R} :
    g ∈ upperUnipotentSubgroup n R ↔ IsUpperUnipotentMat g.val :=
  Iff.rfl

/-- Every `mkUpperUnipotentGL A hA` belongs to `upperUnipotentSubgroup n R`. -/
theorem mkUpperUnipotentGL_mem (A : Matrix (Fin n) (Fin n) R) (hA : IsUpperUnipotentMat A) :
    mkUpperUnipotentGL A hA ∈ upperUnipotentSubgroup n R :=
  hA

/-- Explicit geometric-series formula $(g^{-1}) = \sum_{k=0}^{n-1} (-(g - I_n))^k$ for any
$g \in U_n(R)$. -/
theorem val_inv_eq_geom_sum_of_mem_upperUnipotentSubgroup
    {g : Matrix.GeneralLinearGroup (Fin n) R} (hg : g ∈ upperUnipotentSubgroup n R) :
    (g⁻¹).val = ∑ k ∈ Finset.range n, (-(g.val - 1)) ^ k := by
  have hg' : IsUpperUnipotentMat g.val := hg
  have heq : g⁻¹ = mkUpperUnipotentGL (upperUnipotentInvMat g.val) hg'.upperUnipotentInvMat :=
    inv_eq_of_mul_eq_one_right (Units.ext hg'.mul_upperUnipotentInvMat)
  exact congrArg Units.val heq

/-- Diagonal entry $g_{i,i} = 1$ for any $g \in U_n(R)$. -/
theorem diag_eq_one_of_mem_upperUnipotentSubgroup {g : Matrix.GeneralLinearGroup (Fin n) R}
    (hg : g ∈ upperUnipotentSubgroup n R) (i : Fin n) :
    g.val i i = 1 :=
  hg.1 i

/-- Subdiagonal vanishing $g_{i,j} = 0$ ($j < i$) for any $g \in U_n(R)$. -/
theorem apply_eq_zero_of_mem_upperUnipotentSubgroup {g : Matrix.GeneralLinearGroup (Fin n) R}
    (hg : g ∈ upperUnipotentSubgroup n R) {i j : Fin n} (hij : j < i) :
    g.val i j = 0 :=
  hg.2 i j hij

/-- Matrix determinant $\det(g) = 1$ for any $g \in U_n(R)$. -/
theorem det_val_eq_one_of_mem_upperUnipotentSubgroup {g : Matrix.GeneralLinearGroup (Fin n) R}
    (hg : g ∈ upperUnipotentSubgroup n R) :
    g.val.det = 1 :=
  IsUpperUnipotentMat.det_eq_one hg

/-- Unit-valued determinant `Matrix.GeneralLinearGroup.det g = 1` for any $g \in U_n(R)$. -/
theorem det_eq_one_of_mem_upperUnipotentSubgroup {g : Matrix.GeneralLinearGroup (Fin n) R}
    (hg : g ∈ upperUnipotentSubgroup n R) :
    Matrix.GeneralLinearGroup.det g = 1 :=
  Units.ext (IsUpperUnipotentMat.det_eq_one hg)

end UpperUnipotent

/-! ### 2. The Mirabolic Subgroup $P_{n+1}(R) \le \mathrm{GL}_{n+1}(R)$ -/

section MirabolicSubgroup

variable {n : ℕ} {R : Type*} [CommRing R]

/-- A matrix $A \in M_{n+1}(R)$ satisfies the mirabolic bottom-row condition if its last row equals
the standard basis covector $e_{n+1} = (0, \dots, 0, 1)$. -/
@[expose] def IsMirabolicMat (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Prop :=
  ∀ j : Fin (n + 1), A (Fin.last n) j = if j = Fin.last n then 1 else 0

/-- Definitional unfolding of `IsMirabolicMat`. -/
theorem isMirabolicMat_def (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    IsMirabolicMat A = (∀ j : Fin (n + 1), A (Fin.last n) j = if j = Fin.last n then 1 else 0) :=
  rfl

/-- Characterization of `IsMirabolicMat` by the entries of the bottom row. -/
@[grind =]
theorem isMirabolicMat_iff {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R} :
    IsMirabolicMat A ↔ ∀ j : Fin (n + 1), A (Fin.last n) j = if j = Fin.last n then 1 else 0 :=
  Iff.rfl

/-- Right-action covector characterization: $A \in M_{n+1}(R)$ is mirabolic if and only if
`Matrix.vecMul (Pi.single (Fin.last n) 1) A = Pi.single (Fin.last n) 1`. -/
theorem isMirabolicMat_iff_vecMul_single (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    IsMirabolicMat A ↔
      Matrix.vecMul (Pi.single (Fin.last n) (1 : R)) A = Pi.single (Fin.last n) (1 : R) := by
  have hvec : ∀ j : Fin (n + 1),
      Matrix.vecMul (Pi.single (Fin.last n) (1 : R)) A j = A (Fin.last n) j := by
    intro j
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (Fin.last n)]
    · simp
    · intro x _ hx
      simp [Pi.single_eq_of_ne hx]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  refine ⟨fun hA ↦ funext fun j ↦ ?_, fun h j ↦ ?_⟩
  · rw [hvec j, hA j, Pi.single_apply]
  · have hj := congrFun h j
    rw [hvec j, Pi.single_apply] at hj
    exact hj

/-- Bottom-right corner entry $A_{n,n} = 1$ of a mirabolic matrix $A$. -/
theorem IsMirabolicMat.apply_last_last {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hA : IsMirabolicMat A) :
    A (Fin.last n) (Fin.last n) = 1 := by
  simpa using hA (Fin.last n)

/-- Bottom-row vanishing $A_{n,j} = 0$ for $j \ne n$ of a mirabolic matrix $A$. -/
theorem IsMirabolicMat.apply_last_of_ne {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hA : IsMirabolicMat A) {j : Fin (n + 1)} (hj : j ≠ Fin.last n) :
    A (Fin.last n) j = 0 := by
  simpa [hj] using hA j

/-- Vanishing of the first $n$ bottom-row entries $A_{n, \mathrm{castSucc}(j)} = 0$. -/
theorem IsMirabolicMat.apply_last_castSucc {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hA : IsMirabolicMat A) (j : Fin n) :
    A (Fin.last n) j.castSucc = 0 :=
  hA.apply_last_of_ne (Fin.castSucc_ne_last j)

/-- The identity matrix $I_{n+1}$ is mirabolic. -/
@[simp]
theorem isMirabolicMat_one :
    IsMirabolicMat (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  rw [isMirabolicMat_iff_vecMul_single]
  exact Matrix.vecMul_one _

/-- Product closure of mirabolic matrices in $M_{n+1}(R)$. -/
theorem IsMirabolicMat.mul {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hA : IsMirabolicMat A) (hB : IsMirabolicMat B) :
    IsMirabolicMat (A * B) := by
  rw [isMirabolicMat_iff_vecMul_single] at hA hB ⊢
  rw [← Matrix.vecMul_vecMul, hA, hB]

/-- Inverse closure of mirabolic matrices in $\mathrm{GL}_{n+1}(R)$. -/
theorem IsMirabolicMat.inv_gl {g : Matrix.GeneralLinearGroup (Fin (n + 1)) R}
    (hg : IsMirabolicMat g.val) :
    IsMirabolicMat (g⁻¹).val := by
  rw [isMirabolicMat_iff_vecMul_single] at hg ⊢
  calc
    Matrix.vecMul (Pi.single (Fin.last n) (1 : R)) (g⁻¹).val
      = Matrix.vecMul (Matrix.vecMul (Pi.single (Fin.last n) (1 : R)) g.val) (g⁻¹).val := by
        rw [hg]
    _ = Matrix.vecMul (Pi.single (Fin.last n) (1 : R)) (g.val * (g⁻¹).val) :=
        Matrix.vecMul_vecMul _ _ _
    _ = Pi.single (Fin.last n) (1 : R) := by
        rw [Units.mul_inv, Matrix.vecMul_one]

/-- Every upper unipotent matrix in $M_{n+1}(R)$ is mirabolic. -/
theorem IsUpperUnipotentMat.isMirabolicMat {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hA : IsUpperUnipotentMat A) :
    IsMirabolicMat A := by
  intro j
  by_cases hj : j = Fin.last n
  · subst hj
    simp [hA.1 (Fin.last n)]
  · simp [hj, hA.2 (Fin.last n) j (lt_of_le_of_ne (Fin.le_last j) hj)]

variable (n R) in
/-- The mirabolic subgroup $P_{n+1}(R) \le \mathrm{GL}_{n+1}(R)$ stabilizing the standard basis
covector $e_{n+1} = (0, \dots, 0, 1)$ under right multiplication. -/
@[expose] def mirabolicSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) R) where
  carrier := {g | IsMirabolicMat g.val}
  one_mem' := isMirabolicMat_one
  mul_mem' ha hb := ha.mul hb
  inv_mem' hg := hg.inv_gl

variable (n R) in
/-- Definitional unfolding of `mirabolicSubgroup`. -/
theorem mirabolicSubgroup_def :
    (mirabolicSubgroup n R : Set (Matrix.GeneralLinearGroup (Fin (n + 1)) R)) =
      {g | IsMirabolicMat g.val} :=
  rfl

/-- Membership in `mirabolicSubgroup n R` is equivalent to `IsMirabolicMat g.val`. -/
@[simp, grind =]
theorem mem_mirabolicSubgroup_iff {g : Matrix.GeneralLinearGroup (Fin (n + 1)) R} :
    g ∈ mirabolicSubgroup n R ↔ IsMirabolicMat g.val :=
  Iff.rfl

/-- Bottom-right entry $p_{n,n} = 1$ for any $p \in P_{n+1}(R)$. -/
@[simp, grind =]
theorem coe_mirabolicSubgroup_apply_last_last (p : mirabolicSubgroup n R) :
    p.1.val (Fin.last n) (Fin.last n) = 1 :=
  IsMirabolicMat.apply_last_last p.2

/-- Vanishing bottom-left entry $p_{n, \mathrm{castSucc}(j)} = 0$ for any $p \in P_{n+1}(R)$. -/
@[simp, grind =]
theorem coe_mirabolicSubgroup_apply_last_castSucc (p : mirabolicSubgroup n R) (j : Fin n) :
    p.1.val (Fin.last n) j.castSucc = 0 :=
  IsMirabolicMat.apply_last_castSucc p.2 j

variable (n R) in
/-- The maximal upper unipotent subgroup $U_{n+1}(R)$ is contained in $P_{n+1}(R)$. -/
theorem upperUnipotentSubgroup_le_mirabolicSubgroup :
    upperUnipotentSubgroup (n + 1) R ≤ mirabolicSubgroup n R :=
  fun _ hg ↦ IsUpperUnipotentMat.isMirabolicMat hg

end MirabolicSubgroup

/-! ### 3. Levi Block Embedding and Abelian Root Radical -/

section LeviAndRadical

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Block-diagonal matrix $\mathrm{diag}(A, 1) \in M_{n+1}(R)$ placing $A \in M_n(R)$ in the
top-left $n \times n$ block and $1$ at $(n, n)$. -/
@[expose] def leviBlockMat (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j) (fun i₀ ↦ Fin.lastCases 0 (fun j₀ ↦ A i₀ j₀) j) i

/-- Definitional unfolding of `leviBlockMat`. -/
theorem leviBlockMat_def (A : Matrix (Fin n) (Fin n) R) :
    leviBlockMat A = Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
        (fun i₀ ↦ Fin.lastCases 0 (fun j₀ ↦ A i₀ j₀) j) i :=
  rfl

/-- Top-left entry evaluation of `leviBlockMat A`. -/
@[simp, grind =]
theorem leviBlockMat_apply_castSucc_castSucc (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    leviBlockMat A i.castSucc j.castSucc = A i j := by
  simp [leviBlockMat]

/-- Top-right column vanishing of `leviBlockMat A`. -/
@[simp, grind =]
theorem leviBlockMat_apply_castSucc_last (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    leviBlockMat A i.castSucc (Fin.last n) = 0 := by
  simp [leviBlockMat]

/-- Bottom-left row vanishing of `leviBlockMat A`. -/
@[simp, grind =]
theorem leviBlockMat_apply_last_castSucc (A : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    leviBlockMat A (Fin.last n) j.castSucc = 0 := by
  simp [leviBlockMat]

/-- Bottom-right entry evaluation of `leviBlockMat A`. -/
@[simp, grind =]
theorem leviBlockMat_apply_last_last (A : Matrix (Fin n) (Fin n) R) :
    leviBlockMat A (Fin.last n) (Fin.last n) = 1 := by
  simp [leviBlockMat]

/-- `leviBlockMat` sends $I_n$ to $I_{n+1}$. -/
@[simp]
theorem leviBlockMat_one :
    leviBlockMat (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · refine Fin.lastCases (by simp) (fun j₀ ↦ by simp [(Fin.castSucc_ne_last j₀).symm]) j
  · refine Fin.lastCases (by simp [Fin.castSucc_ne_last i₀])
      (fun _ ↦ by simp [Matrix.one_apply, Fin.castSucc_inj]) j

/-- `leviBlockMat` preserves matrix multiplication. -/
theorem leviBlockMat_mul (A B : Matrix (Fin n) (Fin n) R) :
    leviBlockMat (A * B) = leviBlockMat A * leviBlockMat B := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i
  · refine Fin.lastCases (by simp) (fun _ ↦ by simp) j
  · refine Fin.lastCases (by simp) (fun _ ↦ by simp [Matrix.mul_apply]) j

/-- Identification of `leviBlockMat A` with the reindexed block matrix `fromBlocks A 0 0 1`. -/
theorem leviBlockMat_eq_reindex_fromBlocks (A : Matrix (Fin n) (Fin n) R) :
    leviBlockMat A =
      (Matrix.fromBlocks A (0 : Matrix (Fin n) (Fin 1) R)
        (0 : Matrix (Fin 1) (Fin n) R) (1 : Matrix (Fin 1) (Fin 1) R)).reindex
          finSumFinEquiv finSumFinEquiv := by
  ext i j
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i
  · refine Fin.lastCases (by simp) (fun _ ↦ by simp) j
  · refine Fin.lastCases (by simp) (fun _ ↦ by simp) j

/-- Determinant preservation $\det(\mathrm{diag}(A, 1)) = \det(A)$. -/
@[simp, grind =]
theorem det_leviBlockMat (A : Matrix (Fin n) (Fin n) R) :
    (leviBlockMat A).det = A.det := by
  rw [leviBlockMat_eq_reindex_fromBlocks, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]

/-- Every `leviBlockMat A` satisfies `IsMirabolicMat`. -/
@[simp]
theorem isMirabolicMat_leviBlockMat (A : Matrix (Fin n) (Fin n) R) :
    IsMirabolicMat (leviBlockMat A) := by
  intro j
  refine Fin.lastCases (by simp) (fun j₀ ↦ by simp [Fin.castSucc_ne_last j₀]) j

/-- `leviBlockMat A` is upper unipotent if and only if $A$ is upper unipotent. -/
@[simp, grind =]
theorem isUpperUnipotentMat_leviBlockMat_iff {A : Matrix (Fin n) (Fin n) R} :
    IsUpperUnipotentMat (leviBlockMat A) ↔ IsUpperUnipotentMat A := by
  refine ⟨fun h ↦ ⟨fun i ↦ by simpa using h.1 i.castSucc, fun i j hij ↦ ?_⟩,
    fun h ↦ ⟨fun i ↦ ?_, fun i j ↦ ?_⟩⟩
  · simpa using h.2 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
  · refine Fin.lastCases (by simp) (fun i₀ ↦ by simpa using h.1 i₀) i
  · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · refine Fin.lastCases ?_ (fun _ _ ↦ by simp) j
      intro hij
      exact False.elim (lt_irrefl _ hij)
    · refine Fin.lastCases ?_ (fun j₀ hij ↦ ?_) j
      · intro hij
        exact False.elim ((not_lt_of_ge (Fin.le_last i₀.castSucc)) hij)
      · simpa using h.2 i₀ j₀ (Fin.castSucc_lt_castSucc_iff.mp hij)

variable (n R) in
/-- Levi block embedding $\gamma \mapsto \mathrm{diag}(\gamma, 1)$ from $\mathrm{GL}_n(R)$ into
$\mathrm{GL}_{n+1}(R)$. -/
@[expose] def leviBlockGL :
    Matrix.GeneralLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin (n + 1)) R where
  toFun γ :=
    { val := leviBlockMat γ.val
      inv := leviBlockMat (γ⁻¹).val
      val_inv := by rw [← leviBlockMat_mul, Units.mul_inv, leviBlockMat_one]
      inv_val := by rw [← leviBlockMat_mul, Units.inv_mul, leviBlockMat_one] }
  map_one' := Units.ext leviBlockMat_one
  map_mul' γ₁ γ₂ := Units.ext (leviBlockMat_mul γ₁.val γ₂.val)

variable (n R) in
/-- Definitional unfolding of `leviBlockGL`. -/
theorem leviBlockGL_def (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    (leviBlockGL n R γ).val = leviBlockMat γ.val :=
  rfl

/-- Underlying matrix of `leviBlockGL n R γ`. -/
@[simp, grind =]
theorem val_leviBlockGL (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    (leviBlockGL n R γ).val = leviBlockMat γ.val :=
  rfl

/-- Underlying matrix of `(leviBlockGL n R γ)⁻¹`. -/
@[simp, grind =]
theorem val_inv_leviBlockGL (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    (leviBlockGL n R γ)⁻¹.val = leviBlockMat (γ⁻¹).val :=
  rfl

variable (n R) in
/-- The Levi block embedding `leviBlockGL n R` is injective. -/
theorem leviBlockGL_injective :
    Function.Injective (leviBlockGL n R) := by
  intro γ₁ γ₂ h
  ext i j
  have hij := congrArg (fun g : Matrix.GeneralLinearGroup (Fin (n + 1)) R ↦
    g.val i.castSucc j.castSucc) h
  simpa using hij

/-- `leviBlockGL n R` preserves unit determinants. -/
@[simp, grind =]
theorem det_leviBlockGL (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix.GeneralLinearGroup.det (leviBlockGL n R γ) = Matrix.GeneralLinearGroup.det γ :=
  Units.ext (det_leviBlockMat γ.val)

/-- Every Levi block matrix `leviBlockGL n R γ` lies in `mirabolicSubgroup n R`. -/
theorem leviBlockGL_mem_mirabolicSubgroup (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    leviBlockGL n R γ ∈ mirabolicSubgroup n R :=
  isMirabolicMat_leviBlockMat γ.val

/-- `leviBlockGL n R γ` lies in $U_{n+1}(R)$ if and only if $\gamma \in U_n(R)$. -/
theorem leviBlockGL_mem_upperUnipotentSubgroup_iff
    {γ : Matrix.GeneralLinearGroup (Fin n) R} :
    leviBlockGL n R γ ∈ upperUnipotentSubgroup (n + 1) R ↔ γ ∈ upperUnipotentSubgroup n R :=
  isUpperUnipotentMat_leviBlockMat_iff

variable (n R) in
/-- Levi group homomorphism $\mathrm{GL}_n(R) \to P_{n+1}(R)$ sending $\gamma$ to
$\mathrm{diag}(\gamma, 1)$. -/
@[expose] def leviToMirabolic : Matrix.GeneralLinearGroup (Fin n) R →* mirabolicSubgroup n R :=
  (leviBlockGL n R).codRestrict (mirabolicSubgroup n R) leviBlockGL_mem_mirabolicSubgroup

variable (n R) in
/-- Definitional unfolding of `leviToMirabolic`. -/
theorem leviToMirabolic_def :
    leviToMirabolic n R =
      (leviBlockGL n R).codRestrict (mirabolicSubgroup n R) leviBlockGL_mem_mirabolicSubgroup :=
  rfl

/-- Coercion of `leviToMirabolic n R γ` to $\mathrm{GL}_{n+1}(R)$. -/
@[simp, grind =]
theorem coe_leviToMirabolic (γ : Matrix.GeneralLinearGroup (Fin n) R) :
    (leviToMirabolic n R γ : Matrix.GeneralLinearGroup (Fin (n + 1)) R) = leviBlockGL n R γ :=
  rfl

variable (n R) in
/-- `leviToMirabolic n R` is injective. -/
theorem leviToMirabolic_injective :
    Function.Injective (leviToMirabolic n R) :=
  fun _ _ h ↦ leviBlockGL_injective n R (congrArg Subtype.val h)

/-- Matrix $I_{n+1} + \sum_{i=0}^{n-1} v_i E_{i, n} \in M_{n+1}(R)$ of the mirabolic unipotent
radical associated to $v \in R^n$. -/
@[expose] def mirabolicRadicalMat (v : Fin n → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  1 + ∑ i : Fin n, v i • Matrix.single i.castSucc (Fin.last n) (1 : R)

/-- Definitional unfolding of `mirabolicRadicalMat`. -/
theorem mirabolicRadicalMat_def (v : Fin n → R) :
    mirabolicRadicalMat v =
      1 + ∑ i : Fin n, v i • Matrix.single i.castSucc (Fin.last n) (1 : R) :=
  rfl

/-- Top-left block of `mirabolicRadicalMat v` equals $I_n$. -/
@[simp, grind =]
theorem mirabolicRadicalMat_apply_castSucc_castSucc (v : Fin n → R) (i j : Fin n) :
    mirabolicRadicalMat v i.castSucc j.castSucc = (1 : Matrix (Fin n) (Fin n) R) i j := by
  rw [mirabolicRadicalMat_def, Matrix.add_apply, Matrix.sum_apply]
  have hsum : ∑ k : Fin n,
      (v k • Matrix.single k.castSucc (Fin.last n) (1 : R)) i.castSucc j.castSucc = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [Matrix.smul_apply,
      Matrix.single_apply_of_col_ne _ _ (Fin.castSucc_ne_last j).symm, smul_zero]
  rw [hsum, add_zero]
  simp [Matrix.one_apply, Fin.castSucc_inj]

/-- Top-right column entry of `mirabolicRadicalMat v` at row $i$ equals $v_i$. -/
@[simp, grind =]
theorem mirabolicRadicalMat_apply_castSucc_last (v : Fin n → R) (i : Fin n) :
    mirabolicRadicalMat v i.castSucc (Fin.last n) = v i := by
  rw [mirabolicRadicalMat_def, Matrix.add_apply, Matrix.sum_apply,
    Matrix.one_apply_ne (Fin.castSucc_ne_last i), zero_add, Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    have hne : k.castSucc ≠ i.castSucc := fun h ↦ hki (Fin.castSucc_inj.mp h)
    rw [Matrix.smul_apply, Matrix.single_apply_of_row_ne hne, smul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Bottom-left row of `mirabolicRadicalMat v` vanishes. -/
@[simp, grind =]
theorem mirabolicRadicalMat_apply_last_castSucc (v : Fin n → R) (j : Fin n) :
    mirabolicRadicalMat v (Fin.last n) j.castSucc = 0 := by
  rw [mirabolicRadicalMat_def, Matrix.add_apply, Matrix.sum_apply,
    Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm, zero_add]
  apply Finset.sum_eq_zero
  intro k _
  rw [Matrix.smul_apply, Matrix.single_apply_of_row_ne (Fin.castSucc_ne_last k), smul_zero]

/-- Bottom-right entry of `mirabolicRadicalMat v` equals $1$. -/
@[simp, grind =]
theorem mirabolicRadicalMat_apply_last_last (v : Fin n → R) :
    mirabolicRadicalMat v (Fin.last n) (Fin.last n) = 1 := by
  rw [mirabolicRadicalMat_def, Matrix.add_apply, Matrix.sum_apply, Matrix.one_apply_eq]
  have hsum : ∑ k : Fin n,
      (v k • Matrix.single k.castSucc (Fin.last n) (1 : R)) (Fin.last n) (Fin.last n) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [Matrix.smul_apply, Matrix.single_apply_of_row_ne (Fin.castSucc_ne_last k), smul_zero]
  rw [hsum, add_zero]

/-- At $v = 0$, `mirabolicRadicalMat 0 = 1`. -/
@[simp]
theorem mirabolicRadicalMat_zero :
    mirabolicRadicalMat (0 : Fin n → R) = 1 := by
  simp [mirabolicRadicalMat_def]

/-- Additive-to-multiplicative law for `mirabolicRadicalMat`. -/
theorem mirabolicRadicalMat_add (u v : Fin n → R) :
    mirabolicRadicalMat (u + v) = mirabolicRadicalMat u * mirabolicRadicalMat v := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i
  · refine Fin.lastCases (by simp) (fun _ ↦ by simp) j
  · refine Fin.lastCases ?_ (fun _ ↦ by simp [Matrix.one_apply]) j
    simp [Pi.add_apply, Matrix.one_apply, add_comm]

/-- Every `mirabolicRadicalMat v` is upper unipotent. -/
@[simp]
theorem isUpperUnipotentMat_mirabolicRadicalMat (v : Fin n → R) :
    IsUpperUnipotentMat (mirabolicRadicalMat v) := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
  · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · refine Fin.lastCases ?_ (fun _ _ ↦ by simp) j
      intro hij
      exact False.elim (lt_irrefl _ hij)
    · refine Fin.lastCases ?_ (fun j₀ hij ↦ ?_) j
      · intro hij
        exact False.elim ((not_lt_of_ge (Fin.le_last i₀.castSucc)) hij)
      · have hne : i₀ ≠ j₀ := ne_of_gt (Fin.castSucc_lt_castSucc_iff.mp hij)
        simp [hne]

variable (n R) in
/-- Element $I_{n+1} + \sum_{i=0}^{n-1} v_i E_{i, n} \in \mathrm{GL}_{n+1}(R)$ of the mirabolic
unipotent radical with explicit inverse corresponding to $-v$. -/
@[expose] def mirabolicRadicalGL (v : Fin n → R) : Matrix.GeneralLinearGroup (Fin (n + 1)) R where
  val := mirabolicRadicalMat v
  inv := mirabolicRadicalMat (-v)
  val_inv := by rw [← mirabolicRadicalMat_add, add_neg_cancel, mirabolicRadicalMat_zero]
  inv_val := by rw [← mirabolicRadicalMat_add, neg_add_cancel, mirabolicRadicalMat_zero]

variable (n R) in
/-- Definitional unfolding of `mirabolicRadicalGL`. -/
theorem mirabolicRadicalGL_def (v : Fin n → R) :
    (mirabolicRadicalGL n R v).val =
      1 + ∑ i : Fin n, v i • Matrix.single i.castSucc (Fin.last n) (1 : R) :=
  rfl

/-- Underlying matrix of `mirabolicRadicalGL n R v`. -/
@[simp, grind =]
theorem val_mirabolicRadicalGL (v : Fin n → R) :
    (mirabolicRadicalGL n R v).val = mirabolicRadicalMat v :=
  rfl

/-- `mirabolicRadicalGL n R 0 = 1`. -/
@[simp, grind =]
theorem mirabolicRadicalGL_zero :
    mirabolicRadicalGL n R 0 = 1 :=
  Units.ext mirabolicRadicalMat_zero

/-- Homomorphism law `mirabolicRadicalGL n R (u + v) = mirabolicRadicalGL n R u *
mirabolicRadicalGL n R v`. -/
theorem mirabolicRadicalGL_add (u v : Fin n → R) :
    mirabolicRadicalGL n R (u + v) = mirabolicRadicalGL n R u * mirabolicRadicalGL n R v :=
  Units.ext (mirabolicRadicalMat_add u v)

/-- Explicit inversion law `mirabolicRadicalGL n R (-v) = (mirabolicRadicalGL n R v)⁻¹`. -/
theorem mirabolicRadicalGL_neg (v : Fin n → R) :
    mirabolicRadicalGL n R (-v) = (mirabolicRadicalGL n R v)⁻¹ :=
  Units.ext rfl

/-- Inverse of `mirabolicRadicalGL n R v` equals `mirabolicRadicalGL n R (-v)`. -/
@[simp, grind =]
theorem inv_mirabolicRadicalGL (v : Fin n → R) :
    (mirabolicRadicalGL n R v)⁻¹ = mirabolicRadicalGL n R (-v) :=
  Units.ext rfl

/-- Subtraction law for `mirabolicRadicalGL n R`. -/
theorem mirabolicRadicalGL_sub (u v : Fin n → R) :
    mirabolicRadicalGL n R (u - v) = mirabolicRadicalGL n R u * (mirabolicRadicalGL n R v)⁻¹ := by
  rw [sub_eq_add_neg, mirabolicRadicalGL_add, mirabolicRadicalGL_neg]

/-- Pairwise commutativity of elements `mirabolicRadicalGL n R u` and `mirabolicRadicalGL n R v`. -/
theorem mirabolicRadicalGL_mul_comm (u v : Fin n → R) :
    mirabolicRadicalGL n R u * mirabolicRadicalGL n R v =
      mirabolicRadicalGL n R v * mirabolicRadicalGL n R u := by
  rw [← mirabolicRadicalGL_add u v, add_comm u v, mirabolicRadicalGL_add v u]

variable (n R) in
/-- `mirabolicRadicalGL n R` is injective. -/
theorem mirabolicRadicalGL_injective :
    Function.Injective (mirabolicRadicalGL n R) := by
  intro u v h
  ext i
  have hi := congrArg (fun g : Matrix.GeneralLinearGroup (Fin (n + 1)) R ↦
    g.val i.castSucc (Fin.last n)) h
  simpa using hi

/-- Every `mirabolicRadicalGL n R v` belongs to $U_{n+1}(R)$. -/
theorem mirabolicRadicalGL_mem_upperUnipotentSubgroup (v : Fin n → R) :
    mirabolicRadicalGL n R v ∈ upperUnipotentSubgroup (n + 1) R :=
  isUpperUnipotentMat_mirabolicRadicalMat v

/-- Every `mirabolicRadicalGL n R v` belongs to $P_{n+1}(R)$. -/
theorem mirabolicRadicalGL_mem_mirabolicSubgroup (v : Fin n → R) :
    mirabolicRadicalGL n R v ∈ mirabolicSubgroup n R :=
  upperUnipotentSubgroup_le_mirabolicSubgroup n R (mirabolicRadicalGL_mem_upperUnipotentSubgroup v)

variable (n R) in
/-- Element of `mirabolicSubgroup n R` defined by `mirabolicRadicalGL n R v`. -/
@[expose] def mirabolicRadicalToMirabolic (v : Fin n → R) : mirabolicSubgroup n R :=
  ⟨mirabolicRadicalGL n R v, mirabolicRadicalGL_mem_mirabolicSubgroup v⟩

variable (n R) in
/-- Definitional unfolding of `mirabolicRadicalToMirabolic`. -/
theorem mirabolicRadicalToMirabolic_def (v : Fin n → R) :
    mirabolicRadicalToMirabolic n R v =
      ⟨mirabolicRadicalGL n R v, mirabolicRadicalGL_mem_mirabolicSubgroup v⟩ :=
  rfl

/-- Coercion of `mirabolicRadicalToMirabolic n R v` to $\mathrm{GL}_{n+1}(R)$. -/
@[simp, grind =]
theorem coe_mirabolicRadicalToMirabolic (v : Fin n → R) :
    (mirabolicRadicalToMirabolic n R v : Matrix.GeneralLinearGroup (Fin (n + 1)) R) =
      mirabolicRadicalGL n R v :=
  rfl

/-- `mirabolicRadicalToMirabolic n R 0 = 1`. -/
@[simp, grind =]
theorem mirabolicRadicalToMirabolic_zero :
    mirabolicRadicalToMirabolic n R 0 = 1 :=
  Subtype.ext mirabolicRadicalGL_zero

/-- `mirabolicRadicalToMirabolic` converts vector addition into multiplication in $P_{n+1}(R)$. -/
theorem mirabolicRadicalToMirabolic_add (u v : Fin n → R) :
    mirabolicRadicalToMirabolic n R (u + v) =
      mirabolicRadicalToMirabolic n R u * mirabolicRadicalToMirabolic n R v :=
  Subtype.ext (mirabolicRadicalGL_add u v)

/-- Inverse of `mirabolicRadicalToMirabolic n R v`. -/
@[simp, grind =]
theorem inv_mirabolicRadicalToMirabolic (v : Fin n → R) :
    (mirabolicRadicalToMirabolic n R v)⁻¹ = mirabolicRadicalToMirabolic n R (-v) :=
  Subtype.ext (Units.ext rfl)

variable (n R) in
/-- `mirabolicRadicalToMirabolic n R` is injective. -/
theorem mirabolicRadicalToMirabolic_injective :
    Function.Injective (mirabolicRadicalToMirabolic n R) :=
  fun _ _ h ↦ mirabolicRadicalGL_injective n R (congrArg Subtype.val h)

variable (n R) in
/-- The unipotent radical $V_{n+1}(R)$ viewed as a subgroup of $\mathrm{GL}_{n+1}(R)$. -/
@[expose]
def mirabolicRadicalGLSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) R) where
  carrier := {g | ∃ v : Fin n → R, mirabolicRadicalGL n R v = g}
  one_mem' := ⟨0, mirabolicRadicalGL_zero⟩
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, mirabolicRadicalGL_add u v⟩
  inv_mem' := by
    rintro _ ⟨v, rfl⟩
    exact ⟨-v, mirabolicRadicalGL_neg v⟩

variable (n R) in
/-- Definitional unfolding of `mirabolicRadicalGLSubgroup`. -/
theorem mirabolicRadicalGLSubgroup_def :
    (mirabolicRadicalGLSubgroup n R : Set (Matrix.GeneralLinearGroup (Fin (n + 1)) R)) =
      {g | ∃ v : Fin n → R, mirabolicRadicalGL n R v = g} :=
  rfl

/-- Membership in `mirabolicRadicalGLSubgroup n R`. -/
@[grind =]
theorem mem_mirabolicRadicalGLSubgroup_iff
    {g : Matrix.GeneralLinearGroup (Fin (n + 1)) R} :
    g ∈ mirabolicRadicalGLSubgroup n R ↔ ∃ v : Fin n → R, mirabolicRadicalGL n R v = g :=
  Iff.rfl

variable (n R) in
/-- `mirabolicRadicalGLSubgroup n R` is contained in $U_{n+1}(R)$. -/
theorem mirabolicRadicalGLSubgroup_le_upperUnipotentSubgroup :
    mirabolicRadicalGLSubgroup n R ≤ upperUnipotentSubgroup (n + 1) R := by
  intro g hg
  obtain ⟨v, rfl⟩ := mem_mirabolicRadicalGLSubgroup_iff.mp hg
  exact mirabolicRadicalGL_mem_upperUnipotentSubgroup v

variable (n R) in
/-- The abelian root radical $V_{n+1}(R) \le P_{n+1}(R)$ inside `mirabolicSubgroup n R`. -/
@[expose] def mirabolicRadicalSubgroup : Subgroup (mirabolicSubgroup n R) where
  carrier := {p | ∃ v : Fin n → R, mirabolicRadicalToMirabolic n R v = p}
  one_mem' := ⟨0, mirabolicRadicalToMirabolic_zero⟩
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, mirabolicRadicalToMirabolic_add u v⟩
  inv_mem' := by
    rintro _ ⟨v, rfl⟩
    exact ⟨-v, (inv_mirabolicRadicalToMirabolic v).symm⟩

variable (n R) in
/-- Definitional unfolding of `mirabolicRadicalSubgroup`. -/
theorem mirabolicRadicalSubgroup_def :
    (mirabolicRadicalSubgroup n R : Set (mirabolicSubgroup n R)) =
      {p | ∃ v : Fin n → R, mirabolicRadicalToMirabolic n R v = p} :=
  rfl

/-- Membership in `mirabolicRadicalSubgroup n R`. -/
@[grind =]
theorem mem_mirabolicRadicalSubgroup_iff {p : mirabolicSubgroup n R} :
    p ∈ mirabolicRadicalSubgroup n R ↔ ∃ v : Fin n → R, mirabolicRadicalToMirabolic n R v = p :=
  Iff.rfl

/-- Commutativity of multiplication on `mirabolicRadicalSubgroup n R`. -/
theorem mirabolicRadicalSubgroup_mul_comm (a b : mirabolicRadicalSubgroup n R) :
    a * b = b * a := by
  obtain ⟨u, hu⟩ := mem_mirabolicRadicalSubgroup_iff.mp a.2
  obtain ⟨v, hv⟩ := mem_mirabolicRadicalSubgroup_iff.mp b.2
  apply Subtype.ext
  apply Subtype.ext
  change a.1.1 * b.1.1 = b.1.1 * a.1.1
  have ha : a.1.1 = mirabolicRadicalGL n R u := congrArg Subtype.val hu.symm
  have hb : b.1.1 = mirabolicRadicalGL n R v := congrArg Subtype.val hv.symm
  rw [ha, hb]
  exact mirabolicRadicalGL_mul_comm u v

variable (n R) in
/-- Commutative group structure on `mirabolicRadicalSubgroup n R`. -/
instance instCommGroupMirabolicRadicalSubgroup :
    CommGroup (mirabolicRadicalSubgroup n R) :=
  { (mirabolicRadicalSubgroup n R).toGroup with
    mul_comm := mirabolicRadicalSubgroup_mul_comm }

variable (n R) in
/-- Commutative group structure on `mirabolicRadicalGLSubgroup n R`. -/
instance instCommGroupMirabolicRadicalGLSubgroup :
    CommGroup (mirabolicRadicalGLSubgroup n R) :=
  { (mirabolicRadicalGLSubgroup n R).toGroup with
    mul_comm := fun a b ↦ by
      obtain ⟨u, hu⟩ := mem_mirabolicRadicalGLSubgroup_iff.mp a.2
      obtain ⟨v, hv⟩ := mem_mirabolicRadicalGLSubgroup_iff.mp b.2
      apply Subtype.ext
      change a.1 * b.1 = b.1 * a.1
      rw [← hu, ← hv]
      exact mirabolicRadicalGL_mul_comm u v }

variable (n R) in
/-- Multiplicative isomorphism between `Multiplicative (Fin n → R)` and
`mirabolicRadicalSubgroup n R`. -/
@[expose]
def mirabolicRadicalEquiv : Multiplicative (Fin n → R) ≃* mirabolicRadicalSubgroup n R where
  toFun v :=
    ⟨mirabolicRadicalToMirabolic n R (Multiplicative.toAdd v),
      mem_mirabolicRadicalSubgroup_iff.mpr ⟨Multiplicative.toAdd v, rfl⟩⟩
  invFun p := Multiplicative.ofAdd fun i ↦ p.1.1.val i.castSucc (Fin.last n)
  left_inv v := by
    ext i
    simp [mirabolicRadicalToMirabolic]
  right_inv p := by
    obtain ⟨v, hv⟩ := mem_mirabolicRadicalSubgroup_iff.mp p.2
    apply Subtype.ext
    rw [← hv]
    apply congrArg (mirabolicRadicalToMirabolic n R)
    ext i
    simp [← hv, mirabolicRadicalToMirabolic]
  map_mul' u v :=
    Subtype.ext (mirabolicRadicalToMirabolic_add (Multiplicative.toAdd u) (Multiplicative.toAdd v))

variable (n R) in
/-- Definitional unfolding of `mirabolicRadicalEquiv` on elements. -/
theorem mirabolicRadicalEquiv_def (v : Multiplicative (Fin n → R)) :
    (mirabolicRadicalEquiv n R v).1 = mirabolicRadicalToMirabolic n R (Multiplicative.toAdd v) :=
  rfl

end LeviAndRadical

/-! ### 4. Integral Transvection Witnesses and Heisenberg Non-Commutativity of $U_3(\mathbb{Z})$ -/

section RadicalWitnesses

/-- Elementary transvection $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ in $P_2(\mathbb{Z})$. -/
@[expose] def intMirabolicTransvectionOne : mirabolicSubgroup 1 ℤ :=
  mirabolicRadicalToMirabolic 1 ℤ (fun _ ↦ 1)

/-- Definitional unfolding of `intMirabolicTransvectionOne`. -/
theorem intMirabolicTransvectionOne_def :
    intMirabolicTransvectionOne = mirabolicRadicalToMirabolic 1 ℤ (fun _ ↦ 1) :=
  rfl

/-- `intMirabolicTransvectionOne` is a nontrivial element of $P_2(\mathbb{Z})$. -/
theorem intMirabolicTransvectionOne_ne_one :
    intMirabolicTransvectionOne ≠ 1 := by
  intro h
  have h1 : intMirabolicTransvectionOne.1.val (0 : Fin 1).castSucc (Fin.last 1) = 1 :=
    mirabolicRadicalMat_apply_castSucc_last (fun _ : Fin 1 ↦ (1 : ℤ)) 0
  rw [h] at h1
  have h0 : (1 : mirabolicSubgroup 1 ℤ).1.val (0 : Fin 1).castSucc (Fin.last 1) = 0 :=
    Matrix.one_apply_ne (Fin.castSucc_ne_last 0)
  rw [h0] at h1
  exact zero_ne_one h1

/-- Left Heisenberg generator $I_3 + E_{0,1} \in U_3(\mathbb{Z})$. -/
@[expose] def heisenbergLeftGL : upperUnipotentSubgroup 3 ℤ :=
  ⟨mkUpperUnipotentGL (Matrix.transvection (0 : Fin 3) (1 : Fin 3) (1 : ℤ))
      (isUpperUnipotentMat_transvection_of_lt (by simp) 1),
    mkUpperUnipotentGL_mem _ _⟩

/-- Definitional unfolding of `heisenbergLeftGL`. -/
theorem heisenbergLeftGL_def :
    heisenbergLeftGL.1.val = Matrix.transvection (0 : Fin 3) (1 : Fin 3) (1 : ℤ) :=
  rfl

/-- Right Heisenberg generator $I_3 + E_{1,2} \in U_3(\mathbb{Z})$. -/
@[expose] def heisenbergRightGL : upperUnipotentSubgroup 3 ℤ :=
  ⟨mkUpperUnipotentGL (Matrix.transvection (1 : Fin 3) (2 : Fin 3) (1 : ℤ))
      (isUpperUnipotentMat_transvection_of_lt (by simp) 1),
    mkUpperUnipotentGL_mem _ _⟩

/-- Definitional unfolding of `heisenbergRightGL`. -/
theorem heisenbergRightGL_def :
    heisenbergRightGL.1.val = Matrix.transvection (1 : Fin 3) (2 : Fin 3) (1 : ℤ) :=
  rfl

/-- Central Heisenberg commutator $I_3 + E_{0,2} \in U_3(\mathbb{Z})$. -/
@[expose] def heisenbergCenterGL : upperUnipotentSubgroup 3 ℤ :=
  ⟨mkUpperUnipotentGL (Matrix.transvection (0 : Fin 3) (2 : Fin 3) (1 : ℤ))
      (isUpperUnipotentMat_transvection_of_lt (by simp) 1),
    mkUpperUnipotentGL_mem _ _⟩

/-- Definitional unfolding of `heisenbergCenterGL`. -/
theorem heisenbergCenterGL_def :
    heisenbergCenterGL.1.val = Matrix.transvection (0 : Fin 3) (2 : Fin 3) (1 : ℤ) :=
  rfl

private lemma heisenberg_mul_entry (i j : Fin 3) :
    (heisenbergLeftGL.1.val * heisenbergRightGL.1.val) i j =
      (heisenbergCenterGL.1.val * heisenbergRightGL.1.val * heisenbergLeftGL.1.val) i j := by
  fin_cases i
  · fin_cases j
    · simp [heisenbergLeftGL_def, heisenbergRightGL_def, heisenbergCenterGL_def,
        Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [heisenbergLeftGL_def, heisenbergRightGL_def, heisenbergCenterGL_def,
        Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [heisenbergLeftGL_def, heisenbergRightGL_def, heisenbergCenterGL_def,
        Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
  · fin_cases j
    · simp [heisenbergLeftGL_def, heisenbergRightGL_def, heisenbergCenterGL_def,
        Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [heisenbergLeftGL_def, heisenbergRightGL_def, heisenbergCenterGL_def,
        Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [heisenbergLeftGL_def, heisenbergRightGL_def, heisenbergCenterGL_def,
        Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
  · fin_cases j
    · simp [heisenbergLeftGL_def, heisenbergRightGL_def, heisenbergCenterGL_def,
        Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [heisenbergLeftGL_def, heisenbergRightGL_def, heisenbergCenterGL_def,
        Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [heisenbergLeftGL_def, heisenbergRightGL_def, heisenbergCenterGL_def,
        Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three]

/-- Exact Heisenberg commutator relation
$[I_3 + E_{0,1},\, I_3 + E_{1,2}] = I_3 + E_{0,2} \ne I_3$ in $U_3(\mathbb{Z})$. -/
theorem heisenberg_commutator_upperUnipotent_three_int :
    heisenbergLeftGL * heisenbergRightGL * heisenbergLeftGL⁻¹ * heisenbergRightGL⁻¹ =
        heisenbergCenterGL ∧
      heisenbergCenterGL ≠ 1 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · have hsub :
        heisenbergLeftGL * heisenbergRightGL =
          heisenbergCenterGL * heisenbergRightGL * heisenbergLeftGL :=
      Subtype.ext (Units.ext (Matrix.ext heisenberg_mul_entry))
    rw [hsub, mul_inv_cancel_right, mul_inv_cancel_right]
  · have h02 := congrArg (fun x : upperUnipotentSubgroup 3 ℤ ↦ x.1.val 0 2) h
    simp [heisenbergCenterGL_def, Matrix.transvection] at h02

/-- **Sharpness Counterexample 2**: The maximal upper unipotent subgroup $U_3(\mathbb{Z})$ is
**non-abelian**, contrasting with the commutativity of the mirabolic root radical
$V_{n+1}(R)$. -/
theorem exists_mul_ne_mul_upperUnipotentSubgroup_three_int :
    ∃ u v : upperUnipotentSubgroup 3 ℤ, u * v ≠ v * u := by
  refine ⟨heisenbergLeftGL, heisenbergRightGL, fun hcomm ↦ ?_⟩
  obtain ⟨hcalc, hne⟩ := heisenberg_commutator_upperUnipotent_three_int
  apply hne
  rw [← hcalc, hcomm, mul_inv_cancel_right, mul_inv_cancel]

end RadicalWitnesses

end PaperLib.Automorphic.MirabolicGroup
