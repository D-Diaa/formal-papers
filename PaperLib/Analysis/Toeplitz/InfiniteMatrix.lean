/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Doubly Infinite Matrix Algebra, Triangularity, and Decay Classes

This module develops doubly infinite matrix algebra on `ℤ × ℤ`, entrywise and cut-respecting block
triangularity predicates, finite lower-triangular products `ltMul`, general `tsum` products `zMul`,
canonical matrix generators (`idMat`, `shiftMat`, `shiftPowMat`, `diagMat`, `psiMat`, `psiInvMat`,
`bidiagMat`), exponential-decay and polynomial-growth classes (`HasExpDecay`, `HasPolyGrowth`),
associativity and closure theorems, and a rate-sharpness counterexample.

## Main declarations

- `PaperLib.Widom.IsLowerTriangularZ`, `PaperLib.Widom.IsUpperTriangularZ`,
  `PaperLib.Widom.IsBlockLowerAt`, `PaperLib.Widom.IsBlockUpperAt`: entrywise
  and cut-respecting block triangularity predicates on `ℤ → ℤ → R`.
- `PaperLib.Widom.ltMul`, `PaperLib.Widom.zMul`: finite lower-triangular product
  and doubly infinite `tsum` matrix product, with associativity and unitality.
- `PaperLib.Widom.idMat`, `PaperLib.Widom.shiftMat`,
  `PaperLib.Widom.shiftPowMat`, `PaperLib.Widom.diagMat`,
  `PaperLib.Widom.psiMat`, `PaperLib.Widom.psiInvMat`,
  `PaperLib.Widom.bidiagMat`, `PaperLib.Widom.midIdx`,
  `PaperLib.Widom.block22`: canonical generators, finite principal submatrix extraction,
  and exact algebraic identities (`ltMul_psi_psiInv`, `ltMul_psiInv_psi`, `zMul_shiftPowMat_right`,
  `zMul_shiftPowMat_left`, `zMul_diagMat_left`, `zMul_diagMat_right`, `bidiagMat_eq_add`).
- `PaperLib.Widom.HasExpDecay`, `PaperLib.Widom.HasPolyGrowth`,
  `PaperLib.Widom.summable_int_geom`, `PaperLib.Widom.HasExpDecay.zMul_of_lt`,
  `PaperLib.Widom.exists_expDecay_selfMul_not_same_rate`: exponential-decay closure under
  strictly looser decay rate, absolute convergence against polynomial-growth matrices, and rate
  sharpness counterexample.
-/

open scoped BigOperators
open Filter Finset Matrix

namespace PaperLib.Widom

public section

/-! ### Doubly infinite matrix algebra, triangularity, and generators -/

section AlgebraicMatrices

variable {R : Type*}

/-- Lower triangularity on `ℤ × ℤ`: `A i j = 0` whenever `i < j`. -/
def IsLowerTriangularZ [Zero R] (A : ℤ → ℤ → R) : Prop := ∀ i j : ℤ, i < j → A i j = 0

/-- Upper triangularity on `ℤ × ℤ`: `A i j = 0` whenever `j < i`. -/
def IsUpperTriangularZ [Zero R] (A : ℤ → ℤ → R) : Prop := ∀ i j : ℤ, j < i → A i j = 0

/-- Cut-respecting block lower triangularity at cuts `a, b : ℤ`. -/
def IsBlockLowerAt [Zero R] (a b : ℤ) (A : ℤ → ℤ → R) : Prop :=
  (∀ i j : ℤ, i < a → a ≤ j → A i j = 0) ∧ (∀ i j : ℤ, i < b → b ≤ j → A i j = 0)

/-- Cut-respecting block upper triangularity at cuts `a, b : ℤ`. -/
def IsBlockUpperAt [Zero R] (a b : ℤ) (A : ℤ → ℤ → R) : Prop :=
  (∀ i j : ℤ, a ≤ i → j < a → A i j = 0) ∧ (∀ i j : ℤ, b ≤ i → j < b → A i j = 0)

/-- Characterization of entrywise lower triangularity on `ℤ × ℤ`. -/
theorem isLowerTriangularZ_iff [Zero R] {A : ℤ → ℤ → R} :
    IsLowerTriangularZ A ↔ ∀ i j : ℤ, i < j → A i j = 0 := Iff.rfl

/-- Characterization of entrywise upper triangularity on `ℤ × ℤ`. -/
theorem isUpperTriangularZ_iff [Zero R] {A : ℤ → ℤ → R} :
    IsUpperTriangularZ A ↔ ∀ i j : ℤ, j < i → A i j = 0 := Iff.rfl

/-- Characterization of cut-respecting block lower triangularity at cuts `a, b : ℤ`. -/
theorem isBlockLowerAt_iff [Zero R] {a b : ℤ} {A : ℤ → ℤ → R} :
    IsBlockLowerAt a b A ↔
      (∀ i j : ℤ, i < a → a ≤ j → A i j = 0) ∧ (∀ i j : ℤ, i < b → b ≤ j → A i j = 0) := Iff.rfl

/-- Characterization of cut-respecting block upper triangularity at cuts `a, b : ℤ`. -/
theorem isBlockUpperAt_iff [Zero R] {a b : ℤ} {A : ℤ → ℤ → R} :
    IsBlockUpperAt a b A ↔
      (∀ i j : ℤ, a ≤ i → j < a → A i j = 0) ∧ (∀ i j : ℤ, b ≤ i → j < b → A i j = 0) := Iff.rfl

/-- Entrywise lower triangularity implies cut-respecting block lower triangularity at `(a, b)`. -/
theorem IsLowerTriangularZ.isBlockLowerAt [Zero R] {A : ℤ → ℤ → R}
    (hA : IsLowerTriangularZ A) (a b : ℤ) : IsBlockLowerAt a b A :=
  ⟨fun i j hi hj ↦ hA i j (lt_of_lt_of_le hi hj), fun i j hi hj ↦ hA i j (lt_of_lt_of_le hi hj)⟩

/-- Entrywise upper triangularity implies cut-respecting block upper triangularity at `(a, b)`. -/
theorem IsUpperTriangularZ.isBlockUpperAt [Zero R] {A : ℤ → ℤ → R}
    (hA : IsUpperTriangularZ A) (a b : ℤ) : IsBlockUpperAt a b A :=
  ⟨fun i j hi hj ↦ hA i j (lt_of_lt_of_le hj hi), fun i j hi hj ↦ hA i j (lt_of_lt_of_le hj hi)⟩

/-- Finite lower-triangular product `(ltMul A B) i k = ∑ m ∈ Finset.Icc k i, A i m * B m k`. -/
def ltMul [Semiring R] (A B : ℤ → ℤ → R) (i k : ℤ) : R :=
  ∑ m ∈ Finset.Icc k i, A i m * B m k

/-- Definitional expansion of `ltMul`. -/
theorem ltMul_def [Semiring R] (A B : ℤ → ℤ → R) (i k : ℤ) :
    ltMul A B i k = ∑ m ∈ Finset.Icc k i, A i m * B m k := by rfl

/-- The doubly infinite identity matrix `idMat i j = δ_{i, j}`. -/
def idMat [Zero R] [One R] (i j : ℤ) : R := if i = j then 1 else 0

/-- The doubly infinite lower shift matrix `shiftMat i j = δ_{i, j + 1}`. -/
def shiftMat [Zero R] [One R] (i j : ℤ) : R := if i = j + 1 then 1 else 0

/-- The `k`-th shift power matrix `shiftPowMat k i j = δ_{i, j + k}`. -/
def shiftPowMat [Zero R] [One R] (k i j : ℤ) : R := if i = j + k then 1 else 0

/-- The doubly infinite diagonal matrix `diagMat a i j = a i * δ_{i, j}`. -/
def diagMat [Zero R] (a : ℤ → R) (i j : ℤ) : R := if i = j then a i else 0

/-- The lower all-ones triangular matrix `psiMat i j = 1` if `j ≤ i` and `0` otherwise. -/
def psiMat [Zero R] [One R] (i j : ℤ) : R := if j ≤ i then 1 else 0

/-- The inverse difference matrix `psiInvMat i j = δ_{i, j} - δ_{i, j + 1}`. -/
def psiInvMat [Ring R] (i j : ℤ) : R := if i = j then 1 else if i = j + 1 then -1 else 0

/-- The bidiagonal transition matrix `bidiagMat a b = diagMat a + diagMat b · shiftMat`. -/
def bidiagMat [Zero R] (a b : ℤ → R) (i j : ℤ) : R :=
  if i = j then a i else if i = j + 1 then b i else 0

/-- Integer index in `[a, b - 1]` corresponding to `r : Fin m`. -/
def midIdx (a : ℤ) {m : ℕ} (r : Fin m) : ℤ := a + (r.1 : ℤ)

/-- Principal finite submatrix of `M : ℤ → ℤ → R` on the middle block `[a, b - 1]`. -/
def block22 (a b : ℤ) (M : ℤ → ℤ → R) :
    Matrix (Fin (b - a).toNat) (Fin (b - a).toNat) R :=
  Matrix.of fun r s ↦ M (midIdx a r) (midIdx a s)

@[simp, grind =] theorem idMat_apply [Zero R] [One R] (i j : ℤ) :
    idMat (R := R) i j = if i = j then 1 else 0 := by rfl

@[simp, grind =] theorem shiftMat_apply [Zero R] [One R] (i j : ℤ) :
    shiftMat (R := R) i j = if i = j + 1 then 1 else 0 := by rfl

@[simp, grind =] theorem shiftPowMat_apply [Zero R] [One R] (k i j : ℤ) :
    shiftPowMat (R := R) k i j = if i = j + k then 1 else 0 := by rfl

@[simp, grind =] theorem diagMat_apply [Zero R] (a : ℤ → R) (i j : ℤ) :
    diagMat a i j = if i = j then a i else 0 := by rfl

@[simp, grind =] theorem psiMat_apply [Zero R] [One R] (i j : ℤ) :
    psiMat (R := R) i j = if j ≤ i then 1 else 0 := by rfl

@[simp, grind =] theorem psiInvMat_apply [Ring R] (i j : ℤ) :
    psiInvMat (R := R) i j = if i = j then 1 else if i = j + 1 then -1 else 0 := by rfl

@[simp, grind =] theorem bidiagMat_apply [Zero R] (a b : ℤ → R) (i j : ℤ) :
    bidiagMat a b i j = if i = j then a i else if i = j + 1 then b i else 0 := by rfl

@[simp, grind =] theorem midIdx_apply (a : ℤ) {m : ℕ} (r : Fin m) :
    midIdx a r = a + (r.1 : ℤ) := by rfl

@[simp, grind =] theorem block22_apply (a b : ℤ) (M : ℤ → ℤ → R) (r s : Fin (b - a).toNat) :
    block22 a b M r s = M (a + (r.1 : ℤ)) (a + (s.1 : ℤ)) := by rfl

/-- `idMat` is lower triangular. -/
theorem isLowerTriangularZ_idMat [Zero R] [One R] : IsLowerTriangularZ (idMat (R := R)) :=
  fun i j hij ↦ by simp [hij.ne]

/-- `idMat` is upper triangular. -/
theorem isUpperTriangularZ_idMat [Zero R] [One R] : IsUpperTriangularZ (idMat (R := R)) :=
  fun i j hij ↦ by simp [hij.ne']

/-- `diagMat a` is lower triangular. -/
theorem isLowerTriangularZ_diagMat [Zero R] (a : ℤ → R) : IsLowerTriangularZ (diagMat a) :=
  fun i j hij ↦ by simp [hij.ne]

/-- `diagMat a` is upper triangular. -/
theorem isUpperTriangularZ_diagMat [Zero R] (a : ℤ → R) : IsUpperTriangularZ (diagMat a) :=
  fun i j hij ↦ by simp [hij.ne']

/-- `shiftMat` is lower triangular. -/
theorem isLowerTriangularZ_shiftMat [Zero R] [One R] : IsLowerTriangularZ (shiftMat (R := R)) :=
  fun i j hij ↦ by simp [show i ≠ j + 1 by omega]

/-- `shiftPowMat k` is lower triangular whenever `0 ≤ k`. -/
theorem isLowerTriangularZ_shiftPowMat_of_nonneg [Zero R] [One R] {k : ℤ} (hk : 0 ≤ k) :
    IsLowerTriangularZ (shiftPowMat (R := R) k) :=
  fun i j hij ↦ by simp [show i ≠ j + k by omega]

/-- `shiftPowMat k` is upper triangular whenever `k ≤ 0`. -/
theorem isUpperTriangularZ_shiftPowMat_of_nonpos [Zero R] [One R] {k : ℤ} (hk : k ≤ 0) :
    IsUpperTriangularZ (shiftPowMat (R := R) k) :=
  fun i j hij ↦ by simp [show i ≠ j + k by omega]

/-- `psiMat` is lower triangular. -/
theorem isLowerTriangularZ_psiMat [Zero R] [One R] : IsLowerTriangularZ (psiMat (R := R)) :=
  fun i j hij ↦ by simp [not_le.mpr hij]

/-- `psiInvMat` is lower triangular. -/
theorem isLowerTriangularZ_psiInvMat [Ring R] : IsLowerTriangularZ (psiInvMat (R := R)) :=
  fun i j hij ↦ by simp [show i ≠ j by omega, show i ≠ j + 1 by omega]

/-- `bidiagMat a b` is lower triangular. -/
theorem isLowerTriangularZ_bidiagMat [Zero R] (a b : ℤ → R) :
    IsLowerTriangularZ (bidiagMat a b) :=
  fun i j hij ↦ by simp [show i ≠ j by omega, show i ≠ j + 1 by omega]

/-- `ltMul` always produces a lower-triangular matrix. -/
theorem ltMul_isLowerTriangularZ [Semiring R] (A B : ℤ → ℤ → R) :
    IsLowerTriangularZ (ltMul A B) := fun i k hik ↦ by
  rw [ltMul_def, Finset.Icc_eq_empty_of_lt hik, Finset.sum_empty]

/-- Associativity of `ltMul` for all doubly infinite matrices over a semiring. -/
theorem ltMul_assoc [Semiring R] (A B C : ℤ → ℤ → R) :
    ltMul (ltMul A B) C = ltMul A (ltMul B C) := by
  funext i k; simp only [ltMul_def, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_sigma (Finset.Icc k i) (fun m ↦ Finset.Icc m i)
        (fun p ↦ A i p.2 * B p.2 p.1 * C p.1 k),
      ← Finset.sum_sigma (Finset.Icc k i) (fun j ↦ Finset.Icc k j)
        (fun q ↦ A i q.1 * (B q.1 q.2 * C q.2 k))]
  refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ mul_assoc _ _ _)
  · intro ⟨m, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega
  · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Sigma.ext h.2 (heq_of_eq h.1)
  · intro ⟨j, m⟩ hq; simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hq
    exact ⟨⟨m, j⟩, by simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc]; omega, rfl⟩

/-- Left identity law for `ltMul` on lower-triangular matrices. -/
theorem ltMul_idMat_left [Semiring R] {A : ℤ → ℤ → R} (hA : IsLowerTriangularZ A) :
    ltMul idMat A = A := by
  funext i k; rw [ltMul_def]
  by_cases hki : k ≤ i
  · rw [Finset.sum_eq_single i]; · simp
    · intro m _ hmi; simp [Ne.symm hmi]
    · exact fun hi ↦ absurd (Finset.mem_Icc.mpr ⟨hki, le_rfl⟩) hi
  · rw [Finset.Icc_eq_empty_of_lt (not_le.mp hki), Finset.sum_empty, hA i k (not_le.mp hki)]

/-- Right identity law for `ltMul` on lower-triangular matrices. -/
theorem ltMul_idMat_right [Semiring R] {A : ℤ → ℤ → R} (hA : IsLowerTriangularZ A) :
    ltMul A idMat = A := by
  funext i k; rw [ltMul_def]
  by_cases hki : k ≤ i
  · rw [Finset.sum_eq_single k]; · simp
    · intro m _ hmk; simp [hmk]
    · exact fun hk ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hki⟩) hk
  · rw [Finset.Icc_eq_empty_of_lt (not_le.mp hki), Finset.sum_empty, hA i k (not_le.mp hki)]

/-- Left `diagMat` scaling in the lower-triangular algebra. -/
theorem ltMul_diagMat_left [Semiring R] (a : ℤ → R) {A : ℤ → ℤ → R}
    (hA : IsLowerTriangularZ A) (i k : ℤ) : ltMul (diagMat a) A i k = a i * A i k := by
  rw [ltMul_def]
  by_cases hki : k ≤ i
  · rw [Finset.sum_eq_single i]; · simp
    · intro m _ hmi; simp [Ne.symm hmi]
    · exact fun hi ↦ absurd (Finset.mem_Icc.mpr ⟨hki, le_rfl⟩) hi
  · rw [Finset.Icc_eq_empty_of_lt (not_le.mp hki), Finset.sum_empty,
      hA i k (not_le.mp hki), mul_zero]

/-- Right `diagMat` scaling in the lower-triangular algebra. -/
theorem ltMul_diagMat_right [Semiring R] {A : ℤ → ℤ → R} (hA : IsLowerTriangularZ A)
    (a : ℤ → R) (i k : ℤ) : ltMul A (diagMat a) i k = A i k * a k := by
  rw [ltMul_def]
  by_cases hki : k ≤ i
  · rw [Finset.sum_eq_single k]; · simp
    · intro m _ hmk; simp [hmk]
    · exact fun hk ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hki⟩) hk
  · rw [Finset.Icc_eq_empty_of_lt (not_le.mp hki), Finset.sum_empty,
      hA i k (not_le.mp hki), zero_mul]

/-- Exact right-inverse identity `Ψ · Ψ⁻¹ = I` in the lower-triangular algebra. -/
theorem ltMul_psi_psiInv [Ring R] :
    ltMul (psiMat (R := R)) (psiInvMat (R := R)) = idMat := by
  funext i k; rw [ltMul_def, idMat_apply]
  by_cases hki : k ≤ i
  · by_cases hik : i = k
    · subst hik; simp
    · have hk1 : k + 1 ≤ i := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]
      have hsub : ({k, k + 1} : Finset ℤ) ⊆ Finset.Icc k i := fun m hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rw [Finset.mem_Icc]; omega
      rw [← Finset.sum_subset hsub]
      · have hne : k ≠ k + 1 := by omega
        rw [Finset.sum_pair hne]; simp [hki, hk1, Ne.symm hne]
      · intro m _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [psiInvMat_apply, hnot.1, hnot.2]
  · rw [Finset.Icc_eq_empty_of_lt (not_le.mp hki), Finset.sum_empty,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

/-- Exact left-inverse identity `Ψ⁻¹ · Ψ = I` in the lower-triangular algebra. -/
theorem ltMul_psiInv_psi [Ring R] :
    ltMul (psiInvMat (R := R)) (psiMat (R := R)) = idMat := by
  funext i k; rw [ltMul_def, idMat_apply]
  by_cases hki : k ≤ i
  · by_cases hik : i = k
    · subst hik; simp
    · have hk1 : k ≤ i - 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]
      have hsub : ({i - 1, i} : Finset ℤ) ⊆ Finset.Icc k i := fun m hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rw [Finset.mem_Icc]; omega
      rw [← Finset.sum_subset hsub]
      · have hne : i - 1 ≠ i := by omega
        rw [Finset.sum_pair hne, psiInvMat_apply, psiInvMat_apply, psiMat_apply, psiMat_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hne)),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i = i - 1 + 1) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hki h)]
        simp
      · intro m _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [psiInvMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hnot.2)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_mul]
  · rw [Finset.Icc_eq_empty_of_lt (not_le.mp hki), Finset.sum_empty,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

end AlgebraicMatrices

/-! ### 2. Doubly infinite `tsum` products, decay classes, and closure lemmas -/

section AnalyticMatrices

variable {𝕜 : Type*} [RCLike 𝕜]

/-- General doubly infinite matrix product `(zMul A B) i k = ∑' m : ℤ, A i m * B m k`. -/
noncomputable def zMul (A B : ℤ → ℤ → 𝕜) (i k : ℤ) : 𝕜 := ∑' m : ℤ, A i m * B m k

/-- Definitional expansion of `zMul`. -/
theorem zMul_def (A B : ℤ → ℤ → 𝕜) (i k : ℤ) : zMul A B i k = ∑' m : ℤ, A i m * B m k := by rfl

/-- For lower-triangular matrices, the finite product `ltMul` agrees with `zMul`. -/
theorem ltMul_eq_zMul {A B : ℤ → ℤ → 𝕜} (hA : IsLowerTriangularZ A) (hB : IsLowerTriangularZ B) :
    ltMul A B = zMul A B := by
  funext i k; rw [ltMul_def, zMul_def]; symm
  refine tsum_eq_sum (s := Finset.Icc k i) fun m hm ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
  rcases hm with hmk | him
  · rw [hB m k hmk, mul_zero]
  · rw [hA i m him, zero_mul]

/-- The `zMul` product of two lower-triangular matrices is lower triangular. -/
theorem zMul_isLowerTriangularZ {A B : ℤ → ℤ → 𝕜} (hA : IsLowerTriangularZ A)
    (hB : IsLowerTriangularZ B) : IsLowerTriangularZ (zMul A B) := by
  rw [← ltMul_eq_zMul hA hB]; exact ltMul_isLowerTriangularZ A B

/-- Left identity law for `zMul` on arbitrary matrices. -/
theorem zMul_idMat_left (A : ℤ → ℤ → 𝕜) : zMul idMat A = A := by
  funext i k; rw [zMul_def, tsum_eq_single i]
  · simp
  · intro m hm; simp [Ne.symm hm]

/-- Right identity law for `zMul` on arbitrary matrices. -/
theorem zMul_idMat_right (A : ℤ → ℤ → 𝕜) : zMul A idMat = A := by
  funext i k; rw [zMul_def, tsum_eq_single k]
  · simp
  · intro m hm; simp [hm]

/-- Exact right-inverse identity `Ψ · Ψ⁻¹ = I` under `zMul`. -/
theorem zMul_psi_psiInv : zMul (psiMat (R := 𝕜)) (psiInvMat (R := 𝕜)) = idMat := by
  rw [← ltMul_eq_zMul isLowerTriangularZ_psiMat isLowerTriangularZ_psiInvMat]
  exact ltMul_psi_psiInv

/-- Exact left-inverse identity `Ψ⁻¹ · Ψ = I` under `zMul`. -/
theorem zMul_psiInv_psi : zMul (psiInvMat (R := 𝕜)) (psiMat (R := 𝕜)) = idMat := by
  rw [← ltMul_eq_zMul isLowerTriangularZ_psiInvMat isLowerTriangularZ_psiMat]
  exact ltMul_psiInv_psi

/-- Right multiplication by a shift power `S^d` shifts column indices by `d`. -/
theorem zMul_shiftPowMat_right (A : ℤ → ℤ → 𝕜) (d i k : ℤ) :
    zMul A (shiftPowMat d) i k = A i (k + d) := by
  rw [zMul_def, tsum_eq_single (k + d)]; · simp
  · intro m hm; simp [hm]

/-- Left multiplication by a shift power `S^d` shifts row indices by `-d`. -/
theorem zMul_shiftPowMat_left (A : ℤ → ℤ → 𝕜) (d i k : ℤ) :
    zMul (shiftPowMat d) A i k = A (i - d) k := by
  rw [zMul_def, tsum_eq_single (i - d)]; · simp
  · intro m hm; simp [show i ≠ m + d by omega]

/-- Left multiplication by a diagonal matrix scales rows. -/
theorem zMul_diagMat_left (a : ℤ → 𝕜) (A : ℤ → ℤ → 𝕜) (i k : ℤ) :
    zMul (diagMat a) A i k = a i * A i k := by
  rw [zMul_def, tsum_eq_single i]; · simp
  · intro m hm; simp [Ne.symm hm]

/-- Right multiplication by a diagonal matrix scales columns. -/
theorem zMul_diagMat_right (A : ℤ → ℤ → 𝕜) (a : ℤ → 𝕜) (i k : ℤ) :
    zMul A (diagMat a) i k = A i k * a k := by
  rw [zMul_def, tsum_eq_single k]; · simp
  · intro m hm; simp [hm]

/-- Bidiagonal transition matrix decomposition `Φ(a, b) = D(a) + D(b) · S`. -/
theorem bidiagMat_eq_add (a b : ℤ → 𝕜) (i j : ℤ) :
    bidiagMat a b i j = diagMat a i j + zMul (diagMat b) shiftMat i j := by
  rw [bidiagMat_apply, diagMat_apply, zMul_diagMat_left, shiftMat_apply]
  split_ifs with h1 h2 <;> first | omega | simp

/-- Fubini associativity of `zMul` whenever the double sum of triple products is absolutely
summable. -/
theorem zMul_assoc_of_summable_prod {A B C : ℤ → ℤ → 𝕜} (i k : ℤ)
    (hsum : Summable (Function.uncurry fun m₁ m₂ : ℤ ↦ ‖A i m₁ * B m₁ m₂ * C m₂ k‖)) :
    zMul (zMul A B) C i k = zMul A (zMul B C) i k := by
  have hprod : Summable (Function.uncurry fun m₁ m₂ : ℤ ↦ A i m₁ * B m₁ m₂ * C m₂ k) := hsum.of_norm
  simp only [zMul_def]
  have hL : (∑' m₂ : ℤ, (∑' m₁ : ℤ, A i m₁ * B m₁ m₂) * C m₂ k) =
      ∑' m₂ : ℤ, ∑' m₁ : ℤ, A i m₁ * B m₁ m₂ * C m₂ k :=
    tsum_congr fun m₂ ↦ tsum_mul_right.symm
  have hR : (∑' m₁ : ℤ, A i m₁ * ∑' m₂ : ℤ, B m₁ m₂ * C m₂ k) =
      ∑' m₁ : ℤ, ∑' m₂ : ℤ, A i m₁ * B m₁ m₂ * C m₂ k :=
    tsum_congr fun m₁ ↦ by
      rw [← tsum_mul_left]; exact tsum_congr fun m₂ ↦ (mul_assoc _ _ _).symm
  rw [hL, hR]
  exact hprod.tsum_comm' (fun m₁ ↦ hprod.prod_factor m₁)
    (fun m₂ ↦ hprod.prod_symm.prod_factor m₂)

/-- Exponential off-diagonal decay of a doubly infinite matrix with constant `R` and rate `ρ`. -/
def HasExpDecay (A : ℤ → ℤ → 𝕜) (R ρ : ℝ) : Prop :=
  ∀ i j : ℤ, ‖A i j‖ ≤ R * ρ ^ (i - j).natAbs

/-- Polynomial off-diagonal growth of a doubly infinite matrix with constant `C` and degree `d`. -/
def HasPolyGrowth (A : ℤ → ℤ → 𝕜) (C : ℝ) (d : ℕ) : Prop :=
  ∀ i j : ℤ, ‖A i j‖ ≤ C * (1 + ((i - j).natAbs : ℝ)) ^ d

@[grind =] theorem hasExpDecay_iff {A : ℤ → ℤ → 𝕜} {R ρ : ℝ} :
    HasExpDecay A R ρ ↔ ∀ i j : ℤ, ‖A i j‖ ≤ R * ρ ^ (i - j).natAbs := Iff.rfl

@[grind =] theorem hasPolyGrowth_iff {A : ℤ → ℤ → 𝕜} {C : ℝ} {d : ℕ} :
    HasPolyGrowth A C d ↔ ∀ i j : ℤ, ‖A i j‖ ≤ C * (1 + ((i - j).natAbs : ℝ)) ^ d := Iff.rfl

/-- The constant `R` of an exponential-decay bound is nonnegative. -/
theorem HasExpDecay.nonneg {A : ℤ → ℤ → 𝕜} {R ρ : ℝ} (hA : HasExpDecay A R ρ) : 0 ≤ R := by
  have h0 := hA 0 0; simp only [sub_self, Int.natAbs_zero, pow_zero, mul_one] at h0
  exact le_trans (norm_nonneg _) h0

/-- The constant `C` of a polynomial-growth bound is nonnegative. -/
theorem HasPolyGrowth.nonneg {A : ℤ → ℤ → 𝕜} {C : ℝ} {d : ℕ}
    (hA : HasPolyGrowth A C d) : 0 ≤ C := by
  have h0 := hA 0 0
  simp only [sub_self, Int.natAbs_zero, Nat.cast_zero, add_zero, one_pow, mul_one] at h0
  exact le_trans (norm_nonneg _) h0

/-- Every matrix with exponential decay (`0 ≤ ρ ≤ 1`) has degree-0 polynomial growth. -/
theorem HasExpDecay.hasPolyGrowth_zero {A : ℤ → ℤ → 𝕜} {R ρ : ℝ}
    (hA : HasExpDecay A R ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : HasPolyGrowth A R 0 := fun i j ↦ by
  calc ‖A i j‖ ≤ R * ρ ^ (i - j).natAbs := hA i j
    _ ≤ R * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0 hρ1) hA.nonneg
    _ = R * (1 + ((i - j).natAbs : ℝ)) ^ 0 := by simp

/-- Monotonicity of `HasExpDecay` in the decay rate `ρ ≤ ρ'` and constant `R ≤ R'`. -/
theorem HasExpDecay.mono {A : ℤ → ℤ → 𝕜} {R R' ρ ρ' : ℝ} (hA : HasExpDecay A R ρ)
    (hR : R ≤ R') (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρ') : HasExpDecay A R' ρ' := fun i j ↦
  le_trans (hA i j) <| mul_le_mul hR (pow_le_pow_left₀ hρ0 hρ _) (pow_nonneg hρ0 _)
    (le_trans hA.nonneg hR)

/-- Sum of two exponential-decay matrices has exponential decay. -/
theorem HasExpDecay.add {A B : ℤ → ℤ → 𝕜} {R₁ R₂ ρ : ℝ} (hA : HasExpDecay A R₁ ρ)
    (hB : HasExpDecay B R₂ ρ) : HasExpDecay (fun i j ↦ A i j + B i j) (R₁ + R₂) ρ :=
  fun i j ↦ calc ‖A i j + B i j‖ ≤ ‖A i j‖ + ‖B i j‖ := norm_add_le _ _
    _ ≤ R₁ * ρ ^ (i - j).natAbs + R₂ * ρ ^ (i - j).natAbs := add_le_add (hA i j) (hB i j)
    _ = (R₁ + R₂) * ρ ^ (i - j).natAbs := by ring

/-- Shifting rows/columns by a bounded offset preserves `HasExpDecay`. -/
theorem HasExpDecay.shift_left_right {A : ℤ → ℤ → 𝕜} {R ρ : ℝ} (hA : HasExpDecay A R ρ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (p q : ℤ) :
    HasExpDecay (fun i j ↦ A (i + p) (j + q)) (R * ρ ^ (-(p - q).natAbs : ℤ)) ρ := fun i j ↦ by
  have hR := hA.nonneg
  have htri : (i - j).natAbs ≤ ((i + p) - (j + q)).natAbs + (p - q).natAbs := by omega
  have hpow : ρ ^ ((i + p) - (j + q)).natAbs ≤ ρ ^ (-(p - q).natAbs : ℤ) * ρ ^ (i - j).natAbs := by
    rw [zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ (pow_pos hρ0 _), ← pow_add]
    exact pow_le_pow_of_le_one hρ0.le hρ1 htri
  calc ‖A (i + p) (j + q)‖ ≤ R * ρ ^ ((i + p) - (j + q)).natAbs := hA (i + p) (j + q)
    _ ≤ R * (ρ ^ (-(p - q).natAbs : ℤ) * ρ ^ (i - j).natAbs) :=
        mul_le_mul_of_nonneg_left hpow hR
    _ = (R * ρ ^ (-(p - q).natAbs : ℤ)) * ρ ^ (i - j).natAbs := by ring

/-- Every bounded matrix has polynomial growth of degree `0`. -/
theorem hasPolyGrowth_zero_of_bdd {A : ℤ → ℤ → 𝕜} {M : ℝ} (hA : ∀ i j : ℤ, ‖A i j‖ ≤ M) :
    HasPolyGrowth A M 0 := fun i j ↦ by simpa using hA i j

/-- `psiMat` has polynomial growth of degree `0`. -/
theorem hasPolyGrowth_psiMat : HasPolyGrowth (psiMat (R := 𝕜)) 1 0 := fun i j ↦ by
  simp only [psiMat_apply, pow_zero, mul_one]
  split_ifs <;> simp

/-- A lower-triangular product of two polynomial-growth matrices has polynomial growth of degree
`d₁ + d₂ + 1`. -/
theorem HasPolyGrowth.ltMul {A B : ℤ → ℤ → 𝕜} {C₁ C₂ : ℝ} {d₁ d₂ : ℕ}
    (hA : HasPolyGrowth A C₁ d₁) (hB : HasPolyGrowth B C₂ d₂) :
    HasPolyGrowth (ltMul A B) (C₁ * C₂) (d₁ + d₂ + 1) := by
  have hC₁ := hA.nonneg; have hC₂ := hB.nonneg
  intro i k; rw [ltMul_def]
  by_cases hki : k ≤ i
  · have hsum_le : ∑ m ∈ Finset.Icc k i, ‖A i m * B m k‖ ≤
        ∑ _m ∈ Finset.Icc k i, (C₁ * (1 + ((i - k).natAbs : ℝ)) ^ d₁) *
          (C₂ * (1 + ((i - k).natAbs : ℝ)) ^ d₂) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm; rw [norm_mul]
      have hm1 : (i - m).natAbs ≤ (i - k).natAbs := by omega
      have hm2 : (m - k).natAbs ≤ (i - k).natAbs := by omega
      refine mul_le_mul
        (le_trans (hA i m) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (by omega : 1 + (i - m).natAbs ≤ 1 + (i - k).natAbs)) d₁) hC₁))
        (le_trans (hB m k) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (by omega : 1 + (m - k).natAbs ≤ 1 + (i - k).natAbs)) d₂) hC₂))
        (norm_nonneg _) (by positivity)
    have hcard : ((Finset.Icc k i).card : ℝ) = (1 + ((i - k).natAbs : ℝ)) := by
      rw [Int.card_Icc]; exact_mod_cast (by omega : ((i + 1 - k).toNat : ℤ) = 1 + (i - k).natAbs)
    calc ‖∑ m ∈ Finset.Icc k i, A i m * B m k‖
        ≤ ∑ m ∈ Finset.Icc k i, ‖A i m * B m k‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc k i, (C₁ * (1 + ((i - k).natAbs : ℝ)) ^ d₁) *
            (C₂ * (1 + ((i - k).natAbs : ℝ)) ^ d₂) := hsum_le
      _ = ((Finset.Icc k i).card : ℝ) * ((C₁ * (1 + ((i - k).natAbs : ℝ)) ^ d₁) *
            (C₂ * (1 + ((i - k).natAbs : ℝ)) ^ d₂)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = C₁ * C₂ * (1 + ((i - k).natAbs : ℝ)) ^ (d₁ + d₂ + 1) := by
            rw [hcard, pow_add, pow_add, pow_one]; ring
  · rw [Finset.Icc_eq_empty_of_lt (not_le.mp hki), Finset.sum_empty, norm_zero]
    positivity

private lemma natAbs_sub_le_add (i m k : ℤ) :
    (i - k).natAbs ≤ (i - m).natAbs + (m - k).natAbs := by
  rw [show i - k = (i - m) + (m - k) by ring]; exact Int.natAbs_add_le (i - m) (m - k)

private lemma natAbs_sub_symm (i j : ℤ) : (i - j).natAbs = (j - i).natAbs := by
  rw [show i - j = -(j - i) by ring, Int.natAbs_neg]

private lemma one_add_natAbs_sub_le (i m k : ℤ) :
    (1 + ((i - m).natAbs : ℝ)) ≤
      (1 + ((i - k).natAbs : ℝ)) * (1 + ((m - k).natAbs : ℝ)) := by
  have h1 : (i - m).natAbs ≤ (i - k).natAbs + (m - k).natAbs := by
    rw [← natAbs_sub_symm k m]; exact natAbs_sub_le_add i k m
  have htri : ((i - m).natAbs : ℝ) ≤ ((i - k).natAbs : ℝ) + ((m - k).natAbs : ℝ) := by
    exact_mod_cast h1
  nlinarith [show 0 ≤ ((i - k).natAbs : ℝ) * ((m - k).natAbs : ℝ) by positivity]

/-- Summability of `(1 + n)^d * ρ^n` over `ℕ` for `0 ≤ ρ < 1`. -/
theorem summable_one_add_pow_mul_geom {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (d : ℕ) :
    Summable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ d * ρ ^ n) := by
  have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ d * ρ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one d (by rwa [Real.norm_of_nonneg hρ0])
  have hshift := (summable_nat_add_iff 1 (f := fun n : ℕ ↦ (n : ℝ) ^ d * ρ ^ n)).mpr hbase
  by_cases hρz : ρ = 0
  · subst hρz
    exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [zero_pow (by simpa using hn)]
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
    refine (hshift.mul_right ρ⁻¹).congr fun n ↦ ?_
    rw [show ((n + 1 : ℕ) : ℝ) = 1 + (n : ℝ) by push_cast; ring, pow_succ, mul_assoc, mul_assoc,
      mul_inv_cancel₀ hρpos.ne', mul_one]

/-- Summability of `(1 + |m - k|)^d * ρ^|m - k|` over `ℤ` for `0 ≤ ρ < 1`. -/
theorem summable_int_one_add_pow_mul_geom {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (d : ℕ) (k : ℤ) :
    Summable (fun m : ℤ ↦ (1 + ((m - k).natAbs : ℝ)) ^ d * ρ ^ (m - k).natAbs) := by
  have h0 : Summable (fun t : ℤ ↦ (1 + (t.natAbs : ℝ)) ^ d * ρ ^ t.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using summable_one_add_pow_mul_geom hρ0 hρ1 d,
           by simpa using summable_one_add_pow_mul_geom hρ0 hρ1 d⟩
  exact (Equiv.subRight k).summable_iff.mpr h0

/-- Summability of `ρ^|m - k|` over `ℤ` for `0 ≤ ρ < 1`. -/
theorem summable_int_geom {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℤ) :
    Summable (fun m : ℤ ↦ ρ ^ (m - k).natAbs) := by
  simpa using summable_int_one_add_pow_mul_geom hρ0 hρ1 0 k

/-- Upper bound `2 * (1 - ρ)⁻¹` for `∑' m : ℤ, ρ^|m - k|`. -/
theorem tsum_int_geom_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℤ) :
    (∑' m : ℤ, ρ ^ (m - k).natAbs) ≤ 2 * (1 - ρ)⁻¹ := by
  have hshift : (∑' m : ℤ, ρ ^ (m - k).natAbs) = ∑' t : ℤ, ρ ^ t.natAbs :=
    (Equiv.subRight k).tsum_eq (fun t : ℤ ↦ ρ ^ t.natAbs)
  rw [hshift]
  have hnat := summable_geometric_of_lt_one hρ0 hρ1
  have hshift1 := (summable_nat_add_iff 1 (f := fun n : ℕ ↦ ρ ^ n)).mpr hnat
  have hrec : (fun t : ℤ ↦ ρ ^ t.natAbs) = Int.rec (fun n ↦ ρ ^ n) (fun n ↦ ρ ^ (n + 1)) := by
    funext t; cases t <;> rfl
  rw [hrec, tsum_int_rec hnat hshift1]
  have hle1 := hshift1.tsum_le_tsum (fun n ↦ by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hρ0 n) hρ1.le) hnat
  rw [tsum_geometric_of_lt_one hρ0 hρ1] at hle1 ⊢; linarith

private lemma tsum_int_double_geom_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (i k : ℤ) :
    (∑' m : ℤ, ρ ^ (i - m).natAbs * ρ ^ (m - k).natAbs) ≤
      ((i - k).natAbs + 1 + 4 * (1 - ρ)⁻¹) * ρ ^ (i - k).natAbs := by
  have hsum_all : Summable (fun m : ℤ ↦ ρ ^ (i - m).natAbs * ρ ^ (m - k).natAbs) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun _ ↦ mul_le_of_le_one_left (pow_nonneg hρ0 _) (pow_le_one₀ hρ0 hρ1.le))
      (summable_int_geom hρ0 hρ1 k)
  set a := min i k; set b := max i k; let s : Finset ℤ := Finset.Icc a b
  have hsplit := hsum_all.sum_add_tsum_subtype_compl s
  have hfin : ∑ m ∈ s, ρ ^ (i - m).natAbs * ρ ^ (m - k).natAbs ≤
      ((i - k).natAbs + 1 : ℝ) * ρ ^ (i - k).natAbs := by
    have hcard : s.card = (i - k).natAbs + 1 := by dsimp only [s, a, b]; rw [Int.card_Icc]; omega
    calc ∑ m ∈ s, ρ ^ (i - m).natAbs * ρ ^ (m - k).natAbs
        ≤ ∑ _m ∈ s, ρ ^ (i - k).natAbs := Finset.sum_le_sum fun m _ ↦ by
          rw [← pow_add]; exact pow_le_pow_of_le_one hρ0 hρ1.le (natAbs_sub_le_add i m k)
      _ = ((i - k).natAbs + 1 : ℝ) * ρ ^ (i - k).natAbs := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
  have hmaj_int : Summable (fun m : ℤ ↦
      (ρ ^ (m - a).natAbs + ρ ^ (m - b).natAbs) * ρ ^ (i - k).natAbs) :=
    ((summable_int_geom hρ0 hρ1 a).add (summable_int_geom hρ0 hρ1 b)).mul_right _
  have hdom : ∀ m : {x : ℤ // x ∉ s}, ρ ^ (i - (m : ℤ)).natAbs * ρ ^ ((m : ℤ) - k).natAbs ≤
      (ρ ^ ((m : ℤ) - a).natAbs + ρ ^ ((m : ℤ) - b).natAbs) * ρ ^ (i - k).natAbs := by
    intro ⟨m, hm⟩
    simp only [s, Finset.mem_Icc, not_and_or, not_le] at hm; rw [← pow_add]
    rcases hm with hma | hbm
    · have hineq : (i - k).natAbs + (m - a).natAbs ≤ (i - m).natAbs + (m - k).natAbs := by
        dsimp only [a] at hma ⊢; omega
      calc ρ ^ ((i - m).natAbs + (m - k).natAbs)
          ≤ ρ ^ (m - a).natAbs * ρ ^ (i - k).natAbs := by
            rw [mul_comm, ← pow_add]; exact pow_le_pow_of_le_one hρ0 hρ1.le hineq
        _ ≤ (ρ ^ (m - a).natAbs + ρ ^ (m - b).natAbs) * ρ ^ (i - k).natAbs := by
            nlinarith [pow_nonneg hρ0 (m - b).natAbs, pow_nonneg hρ0 (i - k).natAbs]
    · have hineq : (i - k).natAbs + (m - b).natAbs ≤ (i - m).natAbs + (m - k).natAbs := by
        dsimp only [b] at hbm ⊢; omega
      calc ρ ^ ((i - m).natAbs + (m - k).natAbs)
          ≤ ρ ^ (m - b).natAbs * ρ ^ (i - k).natAbs := by
            rw [mul_comm, ← pow_add]; exact pow_le_pow_of_le_one hρ0 hρ1.le hineq
        _ ≤ (ρ ^ (m - a).natAbs + ρ ^ (m - b).natAbs) * ρ ^ (i - k).natAbs := by
            nlinarith [pow_nonneg hρ0 (m - a).natAbs, pow_nonneg hρ0 (i - k).natAbs]
  have h1 := (hsum_all.subtype _).tsum_le_tsum hdom (hmaj_int.subtype _)
  have hsp := hmaj_int.sum_add_tsum_subtype_compl s
  have hnn : 0 ≤ ∑ m ∈ s, (ρ ^ (m - a).natAbs + ρ ^ (m - b).natAbs) * ρ ^ (i - k).natAbs :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have h3 : (∑' m : ℤ, (ρ ^ (m - a).natAbs + ρ ^ (m - b).natAbs) * ρ ^ (i - k).natAbs) =
      ((∑' m : ℤ, ρ ^ (m - a).natAbs) + (∑' m : ℤ, ρ ^ (m - b).natAbs)) * ρ ^ (i - k).natAbs := by
    rw [tsum_mul_right, (summable_int_geom hρ0 hρ1 a).tsum_add (summable_int_geom hρ0 hρ1 b)]
  have h4 : ((∑' m : ℤ, ρ ^ (m - a).natAbs) + (∑' m : ℤ, ρ ^ (m - b).natAbs)) *
      ρ ^ (i - k).natAbs ≤ 4 * (1 - ρ)⁻¹ * ρ ^ (i - k).natAbs :=
    mul_le_mul_of_nonneg_right
      (by linarith [tsum_int_geom_le hρ0 hρ1 a, tsum_int_geom_le hρ0 hρ1 b]) (pow_nonneg hρ0 _)
  linarith

/-- Absolute convergence of the doubly infinite matrix product of a polynomial-growth matrix
and an exponential-decay matrix. -/
theorem HasPolyGrowth.summable_mul_of_hasExpDecay {A B : ℤ → ℤ → 𝕜} {C R ρ : ℝ} {d : ℕ}
    (hA : HasPolyGrowth A C d) (hB : HasExpDecay B R ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (i k : ℤ) : Summable (fun m : ℤ ↦ ‖A i m * B m k‖) := by
  have hC := hA.nonneg; have hR := hB.nonneg
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_int_one_add_pow_mul_geom hρ0 hρ1 d k).mul_left
      (C * R * (1 + ((i - k).natAbs : ℝ)) ^ d))
  calc ‖A i m * B m k‖ = ‖A i m‖ * ‖B m k‖ := norm_mul _ _
    _ ≤ (C * (1 + ((i - m).natAbs : ℝ)) ^ d) * (R * ρ ^ (m - k).natAbs) :=
        mul_le_mul (hA i m) (hB m k) (norm_nonneg _) (by positivity)
    _ ≤ (C * ((1 + ((i - k).natAbs : ℝ)) * (1 + ((m - k).natAbs : ℝ))) ^ d) *
        (R * ρ ^ (m - k).natAbs) := by gcongr; exact one_add_natAbs_sub_le i m k
    _ = (C * R * (1 + ((i - k).natAbs : ℝ)) ^ d) *
        ((1 + ((m - k).natAbs : ℝ)) ^ d * ρ ^ (m - k).natAbs) := by rw [mul_pow]; ring

/-- Absolute convergence of the doubly infinite matrix product of an exponential-decay matrix
and a polynomial-growth matrix. -/
theorem HasExpDecay.summable_mul_of_hasPolyGrowth {A B : ℤ → ℤ → 𝕜} {R ρ C : ℝ} {d : ℕ}
    (hA : HasExpDecay A R ρ) (hB : HasPolyGrowth B C d) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (i k : ℤ) : Summable (fun m : ℤ ↦ ‖A i m * B m k‖) := by
  have hR := hA.nonneg; have hC := hB.nonneg
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_int_one_add_pow_mul_geom hρ0 hρ1 d i).mul_left
      (R * C * (1 + ((i - k).natAbs : ℝ)) ^ d))
  have hmk : (1 + ((m - k).natAbs : ℝ)) ≤
      (1 + ((i - k).natAbs : ℝ)) * (1 + ((m - i).natAbs : ℝ)) := by
    have h1 := natAbs_sub_le_add m i k
    have htri : ((m - k).natAbs : ℝ) ≤ ((i - k).natAbs : ℝ) + ((m - i).natAbs : ℝ) := by
      exact_mod_cast (by omega : (m - k).natAbs ≤ (i - k).natAbs + (m - i).natAbs)
    nlinarith [show 0 ≤ ((i - k).natAbs : ℝ) * ((m - i).natAbs : ℝ) by positivity]
  calc ‖A i m * B m k‖ = ‖A i m‖ * ‖B m k‖ := norm_mul _ _
    _ ≤ (R * ρ ^ (i - m).natAbs) * (C * (1 + ((m - k).natAbs : ℝ)) ^ d) :=
        mul_le_mul (hA i m) (hB m k) (norm_nonneg _) (by positivity)
    _ ≤ (R * ρ ^ (m - i).natAbs) *
        (C * ((1 + ((i - k).natAbs : ℝ)) * (1 + ((m - i).natAbs : ℝ))) ^ d) := by
        rw [natAbs_sub_symm i m]; gcongr
    _ = (R * C * (1 + ((i - k).natAbs : ℝ)) ^ d) *
        ((1 + ((m - i).natAbs : ℝ)) ^ d * ρ ^ (m - i).natAbs) := by rw [mul_pow]; ring

/-- Absolute convergence of the doubly infinite matrix product of two exponential-decay matrices. -/
theorem HasExpDecay.summable_mul {A B : ℤ → ℤ → 𝕜} {R₁ R₂ ρ : ℝ}
    (hA : HasExpDecay A R₁ ρ) (hB : HasExpDecay B R₂ ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (i k : ℤ) : Summable (fun m : ℤ ↦ ‖A i m * B m k‖) :=
  (hA.hasPolyGrowth_zero hρ0 hρ1.le).summable_mul_of_hasExpDecay hB hρ0 hρ1 i k

/-- Closure of exponential decay under doubly infinite matrix multiplication at any strictly looser
decay rate `ρ' ∈ (ρ, 1)`. -/
theorem HasExpDecay.zMul_of_lt {A B : ℤ → ℤ → 𝕜} {R₁ R₂ ρ ρ' : ℝ}
    (hA : HasExpDecay A R₁ ρ) (hB : HasExpDecay B R₂ ρ)
    (hρ0 : 0 ≤ ρ) (hρρ' : ρ < ρ') (hρ'1 : ρ' < 1) :
    ∃ R' ≥ 0, HasExpDecay (zMul A B) R' ρ' := by
  have hρ1 : ρ < 1 := lt_trans hρρ' hρ'1
  have hρ'pos : 0 < ρ' := lt_of_le_of_lt hρ0 hρρ'
  have _h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hR₁ := hA.nonneg; have hR₂ := hB.nonneg
  obtain ⟨M0, hM0⟩ := (tendsto_self_mul_const_pow_of_lt_one (div_nonneg hρ0 hρ'pos.le)
    ((div_lt_one hρ'pos).mpr hρρ')).bddAbove_range
  set M := max M0 0
  have hM : ∀ n : ℕ, (n : ℝ) * (ρ / ρ') ^ n ≤ M := fun n ↦ le_trans (hM0 ⟨n, rfl⟩) (le_max_left _ _)
  have _hMnn : 0 ≤ M := le_max_right _ _
  refine ⟨R₁ * R₂ * (M + 1 + 4 * (1 - ρ)⁻¹), by positivity, fun i k ↦ ?_⟩
  rw [zMul_def]
  have hsn := hA.summable_mul hB hρ0 hρ1 i k
  have hsg : Summable (fun m : ℤ ↦ R₁ * R₂ * (ρ ^ (i - m).natAbs * ρ ^ (m - k).natAbs)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun _ ↦ mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (pow_nonneg hρ0 _) (pow_le_one₀ hρ0 hρ1.le)) (by positivity))
      ((summable_int_geom hρ0 hρ1 k).mul_left (R₁ * R₂))
  have hnorm_le : ‖∑' m : ℤ, A i m * B m k‖ ≤
      R₁ * R₂ * ∑' m : ℤ, ρ ^ (i - m).natAbs * ρ ^ (m - k).natAbs := by
    calc ‖∑' m : ℤ, A i m * B m k‖ ≤ ∑' m : ℤ, ‖A i m * B m k‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' m : ℤ, R₁ * R₂ * (ρ ^ (i - m).natAbs * ρ ^ (m - k).natAbs) :=
          hsn.tsum_le_tsum (fun m ↦ by
            rw [norm_mul]
            calc ‖A i m‖ * ‖B m k‖ ≤ (R₁ * ρ ^ (i - m).natAbs) * (R₂ * ρ ^ (m - k).natAbs) :=
                  mul_le_mul (hA i m) (hB m k) (norm_nonneg _) (by positivity)
              _ = R₁ * R₂ * (ρ ^ (i - m).natAbs * ρ ^ (m - k).natAbs) := by ring) hsg
      _ = R₁ * R₂ * ∑' m : ℤ, ρ ^ (i - m).natAbs * ρ ^ (m - k).natAbs := tsum_mul_left
  set n : ℕ := (i - k).natAbs
  have hpow : ((n : ℝ) + 1 + 4 * (1 - ρ)⁻¹) * ρ ^ n ≤ (M + 1 + 4 * (1 - ρ)⁻¹) * ρ' ^ n := by
    have h1 : (n : ℝ) * ρ ^ n ≤ M * ρ' ^ n := by
      rw [show ρ ^ n = (ρ / ρ') ^ n * ρ' ^ n by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hρ'pos.ne')], ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hM n) (pow_nonneg hρ'pos.le n)
    have h2 : ρ ^ n ≤ ρ' ^ n := pow_le_pow_left₀ hρ0 hρρ'.le n
    have h4 : 0 ≤ 1 + 4 * (1 - ρ)⁻¹ := by positivity
    nlinarith
  calc ‖∑' m : ℤ, A i m * B m k‖
      ≤ R₁ * R₂ * (((n : ℝ) + 1 + 4 * (1 - ρ)⁻¹) * ρ ^ n) :=
        le_trans hnorm_le (mul_le_mul_of_nonneg_left (tsum_int_double_geom_le hρ0 hρ1 i k)
          (by positivity))
    _ ≤ R₁ * R₂ * ((M + 1 + 4 * (1 - ρ)⁻¹) * ρ' ^ n) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = R₁ * R₂ * (M + 1 + 4 * (1 - ρ)⁻¹) * ρ' ^ n := by ring

/-- Joint absolute summability of triple products when the left factor has polynomial growth and
both remaining factors have exponential decay. -/
theorem summable_prod_poly_exp_exp {A B C : ℤ → ℤ → 𝕜} {M R ρ : ℝ} {d : ℕ}
    (hA : HasPolyGrowth A M d) (hB : HasExpDecay B R ρ) (hC : HasExpDecay C R ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (i s : ℤ) :
    Summable (Function.uncurry fun p₁ p₂ : ℤ ↦ ‖A i p₁ * B p₁ p₂ * C p₂ s‖) := by
  have hM := hA.nonneg; have hR := hB.nonneg
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 - p.2, p.2 - s), invFun := fun q ↦ (q.1 + q.2 + s, q.2 + s),
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> ring, right_inv := fun ⟨_, _⟩ ↦ by ext <;> ring }
  have h1 : Summable (fun u : ℤ ↦ (1 + (u.natAbs : ℝ)) ^ d * ρ ^ u.natAbs) := by
    simpa using summable_int_one_add_pow_mul_geom hρ0 hρ1 d 0
  have hbase := h1.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨m, k⟩ ↦ ?_)
    ((e.summable_iff.mpr hbase).mul_left (M * R * R * (1 + ((i - s).natAbs : ℝ)) ^ d))
  have htri2 : (1 + ((m - s).natAbs : ℝ)) ≤
      (1 + ((m - k).natAbs : ℝ)) * (1 + ((k - s).natAbs : ℝ)) := by
    have h1r : ((m - s).natAbs : ℝ) ≤ ((m - k).natAbs : ℝ) + ((k - s).natAbs : ℝ) := by
      exact_mod_cast natAbs_sub_le_add m k s
    nlinarith [show 0 ≤ ((m - k).natAbs : ℝ) * ((k - s).natAbs : ℝ) by positivity]
  have htri : (1 + ((i - m).natAbs : ℝ)) ≤
      (1 + ((i - s).natAbs : ℝ)) * (1 + ((m - k).natAbs : ℝ)) * (1 + ((k - s).natAbs : ℝ)) := by
    calc 1 + ((i - m).natAbs : ℝ)
        ≤ (1 + ((i - s).natAbs : ℝ)) * (1 + ((m - s).natAbs : ℝ)) := one_add_natAbs_sub_le i m s
      _ ≤ (1 + ((i - s).natAbs : ℝ)) *
            ((1 + ((m - k).natAbs : ℝ)) * (1 + ((k - s).natAbs : ℝ))) := by gcongr
      _ = _ := by ring
  calc ‖A i m * B m k * C k s‖ = ‖A i m‖ * ‖B m k‖ * ‖C k s‖ := by rw [norm_mul, norm_mul]
    _ ≤ (M * (1 + ((i - m).natAbs : ℝ)) ^ d) * (R * ρ ^ (m - k).natAbs) *
        (R * ρ ^ (k - s).natAbs) := by gcongr; exacts [hA i m, hB m k, hC k s]
    _ ≤ (M * ((1 + ((i - s).natAbs : ℝ)) * (1 + ((m - k).natAbs : ℝ)) *
          (1 + ((k - s).natAbs : ℝ))) ^ d) * (R * ρ ^ (m - k).natAbs) *
        (R * ρ ^ (k - s).natAbs) := by gcongr
    _ = (M * R * R * (1 + ((i - s).natAbs : ℝ)) ^ d) *
        (((1 + ((m - k).natAbs : ℝ)) ^ d * ρ ^ (m - k).natAbs) *
         ((1 + ((k - s).natAbs : ℝ)) ^ d * ρ ^ (k - s).natAbs)) := by rw [mul_pow, mul_pow]; ring

/-- Associativity of `zMul` when the left factor has polynomial growth and the middle and right
factors have exponential decay. -/
theorem zMul_assoc_poly_exp_exp {A B C : ℤ → ℤ → 𝕜} {M R₁ R₂ ρ : ℝ} {d : ℕ}
    (hA : HasPolyGrowth A M d) (hB : HasExpDecay B R₁ ρ) (hC : HasExpDecay C R₂ ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    zMul (zMul A B) C = zMul A (zMul B C) :=
  funext fun i ↦ funext fun k ↦ zMul_assoc_of_summable_prod i k <|
    summable_prod_poly_exp_exp hA (hB.mono (le_max_left R₁ R₂) hρ0 le_rfl)
      (hC.mono (le_max_right R₁ R₂) hρ0 le_rfl) hρ0 hρ1 i k

/-- Associativity of `zMul` for three exponential-decay matrices. -/
theorem zMul_assoc_exp {A B C : ℤ → ℤ → 𝕜} {R₁ R₂ R₃ ρ : ℝ}
    (hA : HasExpDecay A R₁ ρ) (hB : HasExpDecay B R₂ ρ) (hC : HasExpDecay C R₃ ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    zMul (zMul A B) C = zMul A (zMul B C) :=
  zMul_assoc_poly_exp_exp (hA.hasPolyGrowth_zero hρ0 hρ1.le) hB hC hρ0 hρ1

/-- Rate sharpness of `HasExpDecay.zMul_of_lt`: for `0 < ρ < 1`, `A i j = ρ ^ |i - j|` satisfies
`(zMul A A) 0 k ≥ (k + 1) * ρ ^ k`, so `zMul A A` fails `HasExpDecay` at the same rate `ρ`. -/
theorem exists_expDecay_selfMul_not_same_rate {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let A : ℤ → ℤ → ℝ := fun i j ↦ ρ ^ (i - j).natAbs
    HasExpDecay A 1 ρ ∧
      (∀ k : ℕ, ((k : ℝ) + 1) * ρ ^ k ≤ zMul A A 0 (k : ℤ)) ∧
      ¬ ∃ R : ℝ, HasExpDecay (zMul A A) R ρ := by
  intro A
  have hA : HasExpDecay A 1 ρ := fun i j ↦ by
    simp only [A, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hρ0.le _), one_mul, le_rfl]
  have hlower : ∀ k : ℕ, ((k : ℝ) + 1) * ρ ^ k ≤ zMul A A 0 (k : ℤ) := fun k ↦ by
    rw [zMul_def]
    have hge := ((hA.summable_mul hA hρ0.le hρ1 0 (k : ℤ)).of_norm).sum_le_tsum
      (Finset.Icc (0 : ℤ) (k : ℤ)) (fun _ _ ↦ by dsimp only [A]; positivity)
    have hterm : ∀ m ∈ Finset.Icc (0 : ℤ) (k : ℤ), A 0 m * A m (k : ℤ) = ρ ^ k := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm; dsimp only [A]; rw [← pow_add]; congr 1; omega
    have hfin : ∑ m ∈ Finset.Icc (0 : ℤ) (k : ℤ), A 0 m * A m (k : ℤ) = ((k : ℝ) + 1) * ρ ^ k := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Int.card_Icc,
        show ((k : ℤ) + 1 - 0).toNat = k + 1 by omega, nsmul_eq_mul]
      push_cast; ring
    linarith
  refine ⟨hA, hlower, ?_⟩
  rintro ⟨R, hR⟩
  obtain ⟨k, hk⟩ := exists_nat_gt R
  have h1 := hlower k; have h2 := hR 0 (k : ℤ)
  rw [show ((0 : ℤ) - (k : ℤ)).natAbs = k by simp, Real.norm_eq_abs,
    abs_of_nonneg (le_trans (by positivity) h1)] at h2
  linarith [le_of_mul_le_mul_right (le_trans h1 h2) (pow_pos hρ0 k)]

end AnalyticMatrices

end

end PaperLib.Widom
