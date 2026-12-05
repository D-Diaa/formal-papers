module

public import PaperLib.LinearAlgebra.StructuredTensor.SymmetricTrace

import Mathlib.Data.Rat.Init
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Irreducible Rank-4 Symmetric Tensor Trace Decomposition

Orthogonal $O(d)$-equivariant irreducible trace decomposition of rank-4 symmetric cubic tensors
over a field `K` into completely traceless, deviatoric-trace, and isotropic-trace components,
built on `PaperLib.LinearAlgebra.StructuredTensor.SymmetricTrace`.

## Main declarations

* `CubicTensor.doubleTrace4`, `CubicTensor.doubleTrace4_def`, `CubicTensor.doubleTrace4_apply`,
  `CubicTensor.traceMat4`, `CubicTensor.traceMat4_def`, `CubicTensor.traceMat4_apply`,
  `CubicTensor.isTraceless_traceMat4`, `CubicTensor.IsSymmetric.traceMat4`,
  `CubicTensor.IsSymmetric.isTraceless_traceMat4`: double scalar trace and deviatoric rank-2
  trace matrix of a rank-4 cubic tensor.
* `CubicTensor.devTracePart4`, `CubicTensor.devTracePart4_def`, `CubicTensor.devTracePart4_apply`,
  `CubicTensor.isoTracePart4`, `CubicTensor.isoTracePart4_def`, `CubicTensor.isoTracePart4_apply`,
  `CubicTensor.tracelessPart4`, `CubicTensor.tracelessPart4_def`,
  `CubicTensor.tracelessPart4_apply`: the three irreducible rank-4 trace components.
* `CubicTensor.decomp4_eq`, `CubicTensor.isSymmetric_isoTracePart4`,
  `CubicTensor.IsSymmetric.isSymmetric_devTracePart4`, `CubicTensor.IsSymmetric.tracelessPart4`,
  `CubicTensor.IsSymmetric.isTraceless_tracelessPart4`: rank-4 decomposition identity, index
  symmetry, and complete tracelessness.
* `CubicTensor.IsSymmetric.frobInner_tracelessPart4_devTracePart4`,
  `CubicTensor.IsSymmetric.frobInner_tracelessPart4_isoTracePart4`,
  `CubicTensor.frobInner_devTracePart4_isoTracePart4`: pairwise Frobenius orthogonality
  of the three rank-4 irreducible components.
* `CubicTensor.doubleTrace4_allModeMatrixProd`, `CubicTensor.traceMat4_allModeMatrixProd`,
  `CubicTensor.devTracePart4_allModeMatrixProd`, `CubicTensor.isoTracePart4_allModeMatrixProd`,
  `CubicTensor.tracelessPart4_allModeMatrixProd`: $O(d)$-equivariance under orthogonal mode
  actions `Q * Qᵀ = 1`.
* `CubicTensor.symmTraceWitness4`, `CubicTensor.symmTraceWitness4_def`,
  `CubicTensor.symmTraceWitness4_apply`, `CubicTensor.symmTraceWitness4_decomp`: dimension-2
  non-degenerate rank-4 symmetric trace decomposition witness.
-/

@[expose] public section

open scoped Matrix

namespace CubicTensor

/-! ### Private combinatorial, indexing, and Kronecker helpers -/

private def kron {d : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin d) : R :=
  if i = j then 1 else 0

private lemma kron_self {d : ℕ} {R : Type*} [Zero R] [One R] (i : Fin d) :
    kron (R := R) i i = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma kron_comm {d : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin d) :
    kron (R := R) i j = kron j i := by
  simp only [kron, eq_comm]

private lemma kron_eq_ite {d : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin d) :
    (if i = j then (1 : R) else 0) = kron i j := rfl

private lemma sum_kron_mul {d : ℕ} {R : Type*} [NonAssocSemiring R] (i : Fin d) (f : Fin d → R) :
    ∑ j : Fin d, kron i j * f j = f i := by
  have h1 : ∑ j : Fin d, kron i j * f j = kron i i * f i :=
    Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [kron, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ i) h)
  rw [h1, kron_self, one_mul]

private lemma sum_mul_kron {d : ℕ} {R : Type*} [NonAssocSemiring R] (i : Fin d) (f : Fin d → R) :
    ∑ j : Fin d, f j * kron j i = f i := by
  have h1 : ∑ j : Fin d, f j * kron j i = f i * kron i i :=
    Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [kron, ite_eq_right_iff.mpr fun h ↦ absurd h hji, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h)
  rw [h1, kron_self, mul_one]

private lemma vec2_zero {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 0 = a := rfl

private lemma vec2_one {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 1 = b := rfl

private lemma vec4_zero {α : Type*} (a b c e : α) : (![a, b, c, e] : Fin 4 → α) 0 = a := rfl

private lemma vec4_one {α : Type*} (a b c e : α) : (![a, b, c, e] : Fin 4 → α) 1 = b := rfl

private lemma vec4_two {α : Type*} (a b c e : α) : (![a, b, c, e] : Fin 4 → α) 2 = c := rfl

private lemma vec4_three {α : Type*} (a b c e : α) : (![a, b, c, e] : Fin 4 → α) 3 = e := rfl

private lemma sum_mul_transpose_of_eq_one {d : ℕ} {K : Type*} [CommRing K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (i j : Fin d) :
    ∑ p : Fin d, Q i p * Q j p = kron i j := by
  have h := congrFun (congrFun hQ i) j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, kron] using h

private lemma sum_transpose_mul_of_eq_one {d : ℕ} {K : Type*} [CommRing K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (i j : Fin d) :
    ∑ p : Fin d, Q p i * Q p j = kron i j := by
  have hQt : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  have h := congrFun (congrFun hQt i) j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, kron] using h

private lemma sub_allModeMatrixProd {m d : ℕ} {R : Type*} [CommRing R]
    (A B : CubicTensor m d R) (Q : Matrix (Fin d) (Fin d) R) :
    (A - B).allModeMatrixProd Q = A.allModeMatrixProd Q - B.allModeMatrixProd Q := by
  funext idx
  simp only [allModeMatrixProd_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private def fin2ProdEquiv (d : ℕ) : (Fin d × Fin d) ≃ (Fin 2 → Fin d) where
  toFun p := ![p.1, p.2]
  invFun idx := (idx 0, idx 1)
  left_inv _ := rfl
  right_inv idx := funext fun k ↦ by fin_cases k <;> rfl

private lemma sum_fin2_eq {d : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin d) → M) :
    ∑ idx : Fin 2 → Fin d, f idx = ∑ i : Fin d, ∑ j : Fin d, f ![i, j] := by
  rw [← (fin2ProdEquiv d).sum_comp, Fintype.sum_prod_type]
  rfl

private def fin4ProdEquiv (d : ℕ) : (Fin d × Fin d × Fin d × Fin d) ≃ (Fin 4 → Fin d) where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun idx := (idx 0, idx 1, idx 2, idx 3)
  left_inv _ := rfl
  right_inv idx := funext fun k ↦ by fin_cases k <;> rfl

private lemma sum_fin4_eq {d : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin 4 → Fin d) → M) :
    ∑ idx : Fin 4 → Fin d, f idx =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, f ![i, j, k, l] := by
  rw [← (fin4ProdEquiv d).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

private lemma sum_kron_mul_pair2 {d : ℕ} {K : Type*} [CommRing K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (B : CubicTensor 2 d K)
    (u₀ u₁ v₀ v₁ : Fin d) :
    ∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d, ∑ s : Fin d,
      (kron p q * B ![r, s]) * (Q u₀ p * Q u₁ q * Q v₀ r * Q v₁ s) =
    kron u₀ u₁ * (B.allModeMatrixProd Q) ![v₀, v₁] := by
  have h1 : ∀ p : Fin d, ∑ q : Fin d, ∑ r : Fin d, ∑ s : Fin d,
      (kron p q * B ![r, s]) * (Q u₀ p * Q u₁ q * Q v₀ r * Q v₁ s) =
      (Q u₀ p * Q u₁ p) * ∑ r : Fin d, ∑ s : Fin d, B ![r, s] * (Q v₀ r * Q v₁ s) := by
    intro p
    have hq : ∀ q : Fin d, ∑ r : Fin d, ∑ s : Fin d,
        (kron p q * B ![r, s]) * (Q u₀ p * Q u₁ q * Q v₀ r * Q v₁ s) =
        kron p q * ((Q u₀ p * Q u₁ q) *
          ∑ r : Fin d, ∑ s : Fin d, B ![r, s] * (Q v₀ r * Q v₁ s)) := by
      intro q
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    simp_rw [hq]
    exact sum_kron_mul p _
  simp_rw [h1, ← Finset.sum_mul, sum_mul_transpose_of_eq_one hQ u₀ u₁, allModeMatrixProd_apply,
    sum_fin2_eq]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Fin.prod_univ_two, vec2_zero, vec2_one]

private lemma sum_kron_mul_kron {d : ℕ} {K : Type*} [CommRing K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1)
    (u₀ u₁ v₀ v₁ : Fin d) :
    ∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d, ∑ s : Fin d,
      (kron p q * kron r s) * (Q u₀ p * Q u₁ q * Q v₀ r * Q v₁ s) =
    kron u₀ u₁ * kron v₀ v₁ := by
  have hB := sum_kron_mul_pair2 hQ (fun idx : Fin 2 → Fin d ↦ kron (idx 0) (idx 1)) u₀ u₁ v₀ v₁
  refine hB.trans ?_
  congr 1
  rw [allModeMatrixProd_apply, sum_fin2_eq]
  have hr : ∀ r : Fin d, ∑ s : Fin d,
      kron ((![r, s] : Fin 2 → Fin d) 0) ((![r, s] : Fin 2 → Fin d) 1) *
        ∏ k : Fin 2, Q ((![v₀, v₁] : Fin 2 → Fin d) k) ((![r, s] : Fin 2 → Fin d) k) =
      Q v₀ r * Q v₁ r := by
    intro r
    have hs : ∀ s : Fin d,
        kron ((![r, s] : Fin 2 → Fin d) 0) ((![r, s] : Fin 2 → Fin d) 1) *
          ∏ k : Fin 2, Q ((![v₀, v₁] : Fin 2 → Fin d) k) ((![r, s] : Fin 2 → Fin d) k) =
        kron r s * (Q v₀ r * Q v₁ s) := by
      intro s; simp only [vec2_zero, vec2_one, Fin.prod_univ_two]
    simp_rw [hs]
    exact sum_kron_mul r _
  simp_rw [hr]
  exact sum_mul_transpose_of_eq_one hQ v₀ v₁

/-! ### Rank-4 irreducible trace decomposition -/

section Rank4

/-- Double scalar trace `∑ p, ∑ q, A ![p, p, q, q]` of a rank-4 cubic tensor. -/
def doubleTrace4 {d : ℕ} {R : Type*} [AddCommMonoid R] (A : CubicTensor 4 d R) : R :=
  ∑ p : Fin d, ∑ q : Fin d, A ![p, p, q, q]

/-- Definitional unfolding of `CubicTensor.doubleTrace4`. -/
theorem doubleTrace4_def {d : ℕ} {R : Type*} [AddCommMonoid R] (A : CubicTensor 4 d R) :
    doubleTrace4 A = ∑ p : Fin d, ∑ q : Fin d, A ![p, p, q, q] := rfl

/-- Explicit sum formula for `CubicTensor.doubleTrace4`. -/
@[simp, grind =] theorem doubleTrace4_apply {d : ℕ} {R : Type*} [AddCommMonoid R]
    (A : CubicTensor 4 d R) :
    doubleTrace4 A = ∑ p : Fin d, ∑ q : Fin d, A ![p, p, q, q] := rfl

/-- Deviatoric (trace-free) matrix trace `a''_{ppij} = a_{ppij} - d⁻¹ a_{ppqq} δ_{ij}` of a
rank-4 cubic tensor. -/
def traceMat4 {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 4 d K) : CubicTensor 2 d K :=
  fun idx ↦ (∑ p : Fin d, A ![p, p, idx 0, idx 1]) -
    (d : K)⁻¹ * doubleTrace4 A * (if idx 0 = idx 1 then 1 else 0)

/-- Definitional unfolding of `CubicTensor.traceMat4`. -/
theorem traceMat4_def {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 4 d K) :
    traceMat4 A = fun idx ↦ (∑ p : Fin d, A ![p, p, idx 0, idx 1]) -
      (d : K)⁻¹ * doubleTrace4 A * (if idx 0 = idx 1 then 1 else 0) := rfl

/-- Entry formula for `CubicTensor.traceMat4`. -/
@[simp, grind =] theorem traceMat4_apply {d : ℕ} {K : Type*} [Field K]
    (A : CubicTensor 4 d K) (idx : Fin 2 → Fin d) :
    traceMat4 A idx = (∑ p : Fin d, A ![p, p, idx 0, idx 1]) -
      (d : K)⁻¹ * doubleTrace4 A * (if idx 0 = idx 1 then 1 else 0) := rfl

/-- For `(d : K) ≠ 0`, the deviatoric trace matrix `traceMat4 A` is completely traceless. -/
theorem isTraceless_traceMat4 {d : ℕ} {K : Type*} [Field K]
    (hd : (d : K) ≠ 0) (A : CubicTensor 4 d K) : (traceMat4 A).IsTraceless := by
  intro a b hab idx
  have hupd : ∀ q : Fin d, Function.update (Function.update idx a q) b q = ![q, q] := by
    intro q; funext k; fin_cases a <;> fin_cases b <;> fin_cases k <;> simp_all
  simp_rw [hupd, traceMat4_apply, vec2_zero, vec2_one]
  simp only [↓reduceIte, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_comm, ← doubleTrace4_def, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, sub_self]

/-- Symmetry of `traceMat4 A` when `A` is symmetric. -/
theorem IsSymmetric.traceMat4 {d : ℕ} {K : Type*} [Field K]
    {A : CubicTensor 4 d K} (hA : A.IsSymmetric) : (traceMat4 A).IsSymmetric := by
  intro π idx
  simp only [traceMat4_apply, Function.comp_apply]
  have h0 := (π 0).isLt; have h1 := (π 1).isLt
  have hne : (π 0).val ≠ (π 1).val := fun e ↦ absurd (π.injective (Fin.ext e)) (by decide)
  rcases (by omega : (π 0).val = 0 ∨ (π 0).val = 1) with hv | hv
  · have hπ0 : π 0 = 0 := Fin.ext hv
    have hπ1 : π 1 = 1 := Fin.ext (by omega)
    simp only [hπ0, hπ1]
  · have hπ0 : π 0 = 1 := Fin.ext hv
    have hπ1 : π 1 = 0 := Fin.ext (by omega)
    have hswap : ∀ p : Fin d, A ![p, p, idx 1, idx 0] = A ![p, p, idx 0, idx 1] := by
      intro p
      rw [← hA (Equiv.swap 2 3) ![p, p, idx 0, idx 1]]
      congr 1; funext k; fin_cases k <;> rfl
    simp [hπ0, hπ1, hswap, eq_comm]

/-- When `A` is symmetric and `(d : K) ≠ 0`, `traceMat4 A` is completely traceless. -/
theorem IsSymmetric.isTraceless_traceMat4 {d : ℕ} {K : Type*} [Field K]
    (hd : (d : K) ≠ 0) {A : CubicTensor 4 d K} (hA : A.IsSymmetric) :
    (CubicTensor.traceMat4 A).IsTraceless :=
  (fun _ ↦ CubicTensor.isTraceless_traceMat4 hd A) hA

/-- Deviatoric (2-tensor) trace component of a rank-4 cubic tensor. -/
def devTracePart4 {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 4 d K) : CubicTensor 4 d K :=
  fun idx ↦ ((d + 4 : ℕ) : K)⁻¹ *
    (traceMat4 A ![idx 0, idx 1] * (if idx 2 = idx 3 then 1 else 0) +
     traceMat4 A ![idx 0, idx 2] * (if idx 1 = idx 3 then 1 else 0) +
     traceMat4 A ![idx 0, idx 3] * (if idx 1 = idx 2 then 1 else 0) +
     traceMat4 A ![idx 1, idx 2] * (if idx 0 = idx 3 then 1 else 0) +
     traceMat4 A ![idx 1, idx 3] * (if idx 0 = idx 2 then 1 else 0) +
     traceMat4 A ![idx 2, idx 3] * (if idx 0 = idx 1 then 1 else 0))

/-- Definitional unfolding of `CubicTensor.devTracePart4`. -/
theorem devTracePart4_def {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 4 d K) :
    devTracePart4 A = fun idx ↦ ((d + 4 : ℕ) : K)⁻¹ *
      (traceMat4 A ![idx 0, idx 1] * (if idx 2 = idx 3 then 1 else 0) +
       traceMat4 A ![idx 0, idx 2] * (if idx 1 = idx 3 then 1 else 0) +
       traceMat4 A ![idx 0, idx 3] * (if idx 1 = idx 2 then 1 else 0) +
       traceMat4 A ![idx 1, idx 2] * (if idx 0 = idx 3 then 1 else 0) +
       traceMat4 A ![idx 1, idx 3] * (if idx 0 = idx 2 then 1 else 0) +
       traceMat4 A ![idx 2, idx 3] * (if idx 0 = idx 1 then 1 else 0)) := rfl

/-- Entry formula for `CubicTensor.devTracePart4`. -/
@[simp, grind =] theorem devTracePart4_apply {d : ℕ} {K : Type*} [Field K]
    (A : CubicTensor 4 d K) (idx : Fin 4 → Fin d) :
    devTracePart4 A idx = ((d + 4 : ℕ) : K)⁻¹ *
      (traceMat4 A ![idx 0, idx 1] * (if idx 2 = idx 3 then 1 else 0) +
       traceMat4 A ![idx 0, idx 2] * (if idx 1 = idx 3 then 1 else 0) +
       traceMat4 A ![idx 0, idx 3] * (if idx 1 = idx 2 then 1 else 0) +
       traceMat4 A ![idx 1, idx 2] * (if idx 0 = idx 3 then 1 else 0) +
       traceMat4 A ![idx 1, idx 3] * (if idx 0 = idx 2 then 1 else 0) +
       traceMat4 A ![idx 2, idx 3] * (if idx 0 = idx 1 then 1 else 0)) := rfl

/-- Isotropic scalar trace component of a rank-4 cubic tensor. -/
def isoTracePart4 {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 4 d K) : CubicTensor 4 d K :=
  fun idx ↦ ((d : K) * ((d + 2 : ℕ) : K))⁻¹ * doubleTrace4 A *
    ((if idx 0 = idx 1 then 1 else 0) * (if idx 2 = idx 3 then 1 else 0) +
     (if idx 0 = idx 2 then 1 else 0) * (if idx 1 = idx 3 then 1 else 0) +
     (if idx 0 = idx 3 then 1 else 0) * (if idx 1 = idx 2 then 1 else 0))

/-- Definitional unfolding of `CubicTensor.isoTracePart4`. -/
theorem isoTracePart4_def {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 4 d K) :
    isoTracePart4 A = fun idx ↦ ((d : K) * ((d + 2 : ℕ) : K))⁻¹ * doubleTrace4 A *
      ((if idx 0 = idx 1 then 1 else 0) * (if idx 2 = idx 3 then 1 else 0) +
       (if idx 0 = idx 2 then 1 else 0) * (if idx 1 = idx 3 then 1 else 0) +
       (if idx 0 = idx 3 then 1 else 0) * (if idx 1 = idx 2 then 1 else 0)) := rfl

/-- Entry formula for `CubicTensor.isoTracePart4`. -/
@[simp, grind =] theorem isoTracePart4_apply {d : ℕ} {K : Type*} [Field K]
    (A : CubicTensor 4 d K) (idx : Fin 4 → Fin d) :
    isoTracePart4 A idx = ((d : K) * ((d + 2 : ℕ) : K))⁻¹ * doubleTrace4 A *
      ((if idx 0 = idx 1 then 1 else 0) * (if idx 2 = idx 3 then 1 else 0) +
       (if idx 0 = idx 2 then 1 else 0) * (if idx 1 = idx 3 then 1 else 0) +
       (if idx 0 = idx 3 then 1 else 0) * (if idx 1 = idx 2 then 1 else 0)) := rfl

/-- Completely traceless component `A - devTracePart4 A - isoTracePart4 A` of a rank-4 tensor. -/
def tracelessPart4 {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 4 d K) : CubicTensor 4 d K :=
  A - devTracePart4 A - isoTracePart4 A

/-- Definitional unfolding of `CubicTensor.tracelessPart4`. -/
theorem tracelessPart4_def {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 4 d K) :
    tracelessPart4 A = A - devTracePart4 A - isoTracePart4 A := rfl

/-- Entry formula for `CubicTensor.tracelessPart4`. -/
@[simp, grind =] theorem tracelessPart4_apply {d : ℕ} {K : Type*} [Field K]
    (A : CubicTensor 4 d K) (idx : Fin 4 → Fin d) :
    tracelessPart4 A idx = A idx - devTracePart4 A idx - isoTracePart4 A idx := rfl

/-- Exact additive decomposition `A = tracelessPart4 A + devTracePart4 A + isoTracePart4 A`. -/
theorem decomp4_eq {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 4 d K) :
    A = tracelessPart4 A + devTracePart4 A + isoTracePart4 A := by
  funext idx
  simp only [Pi.add_apply, tracelessPart4_apply]
  ring

private lemma fin4_swap_cases {P : Equiv.Perm (Fin 4) → Prop}
    (h1 : P 1)
    (h01 : P (Equiv.swap 0 1)) (h02 : P (Equiv.swap 0 2)) (h03 : P (Equiv.swap 0 3))
    (h12 : P (Equiv.swap 1 2)) (h13 : P (Equiv.swap 1 3)) (h23 : P (Equiv.swap 2 3))
    (x y : Fin 4) : P (Equiv.swap x y) := by
  fin_cases x <;> fin_cases y
  · rw [Equiv.swap_self]; exact h1
  · exact h01
  · exact h02
  · exact h03
  · rw [Equiv.swap_comm]; exact h01
  · rw [Equiv.swap_self]; exact h1
  · exact h12
  · exact h13
  · rw [Equiv.swap_comm]; exact h02
  · rw [Equiv.swap_comm]; exact h12
  · rw [Equiv.swap_self]; exact h1
  · exact h23
  · rw [Equiv.swap_comm]; exact h03
  · rw [Equiv.swap_comm]; exact h13
  · rw [Equiv.swap_comm]; exact h23
  · rw [Equiv.swap_self]; exact h1

private lemma kron_iso4_symm {d : ℕ} {R : Type*} [CommRing R]
    (π : Equiv.Perm (Fin 4)) (idx : Fin 4 → Fin d) :
    kron (R := R) (idx (π 0)) (idx (π 1)) * kron (idx (π 2)) (idx (π 3)) +
      kron (idx (π 0)) (idx (π 2)) * kron (idx (π 1)) (idx (π 3)) +
      kron (idx (π 0)) (idx (π 3)) * kron (idx (π 1)) (idx (π 2)) =
    kron (idx 0) (idx 1) * kron (idx 2) (idx 3) +
      kron (idx 0) (idx 2) * kron (idx 1) (idx 3) +
      kron (idx 0) (idx 3) * kron (idx 1) (idx 2) := by
  induction π using Equiv.Perm.swap_induction_on generalizing idx with
  | one => rfl
  | swap_mul σ x y _ ih =>
    have hswap : ∀ (x y : Fin 4) (idx : Fin 4 → Fin d),
        kron (R := R) (idx (Equiv.swap x y 0)) (idx (Equiv.swap x y 1)) *
            kron (idx (Equiv.swap x y 2)) (idx (Equiv.swap x y 3)) +
          kron (idx (Equiv.swap x y 0)) (idx (Equiv.swap x y 2)) *
            kron (idx (Equiv.swap x y 1)) (idx (Equiv.swap x y 3)) +
          kron (idx (Equiv.swap x y 0)) (idx (Equiv.swap x y 3)) *
            kron (idx (Equiv.swap x y 1)) (idx (Equiv.swap x y 2)) =
        kron (idx 0) (idx 1) * kron (idx 2) (idx 3) +
          kron (idx 0) (idx 2) * kron (idx 1) (idx 3) +
          kron (idx 0) (idx 3) * kron (idx 1) (idx 2) := by
      intro x y idx
      refine fin4_swap_cases (P := fun τ ↦
        kron (R := R) (idx (τ 0)) (idx (τ 1)) * kron (idx (τ 2)) (idx (τ 3)) +
          kron (idx (τ 0)) (idx (τ 2)) * kron (idx (τ 1)) (idx (τ 3)) +
          kron (idx (τ 0)) (idx (τ 3)) * kron (idx (τ 1)) (idx (τ 2)) =
        kron (idx 0) (idx 1) * kron (idx 2) (idx 3) +
          kron (idx 0) (idx 2) * kron (idx 1) (idx 3) +
          kron (idx 0) (idx 3) * kron (idx 1) (idx 2))
        rfl ?_ ?_ ?_ ?_ ?_ ?_ x y
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
          Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)]
        rw [kron_comm (R := R) (idx 1) (idx 0)]; ring
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2),
          Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 2)]
        rw [kron_comm (R := R) (idx 1) (idx 0), kron_comm (R := R) (idx 2) (idx 0),
          kron_comm (R := R) (idx 2) (idx 1)]; ring
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 3),
          Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 3)]
        rw [kron_comm (R := R) (idx 1) (idx 0), kron_comm (R := R) (idx 2) (idx 0),
          kron_comm (R := R) (idx 3) (idx 0), kron_comm (R := R) (idx 3) (idx 1),
          kron_comm (R := R) (idx 3) (idx 2)]; ring
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
          Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2)]
        rw [kron_comm (R := R) (idx 2) (idx 1)]; ring
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3),
          Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3)]
        rw [kron_comm (R := R) (idx 2) (idx 1), kron_comm (R := R) (idx 3) (idx 1),
          kron_comm (R := R) (idx 3) (idx 2)]; ring
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
          Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)]
        rw [kron_comm (R := R) (idx 3) (idx 2)]; ring
    have hih := ih (idx ∘ Equiv.swap x y)
    simp only [Equiv.Perm.mul_apply, Function.comp_apply] at hih ⊢
    exact hih.trans (hswap x y idx)

/-- `isoTracePart4 A` is always symmetric. -/
theorem isSymmetric_isoTracePart4 {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 4 d K) :
    (isoTracePart4 A).IsSymmetric := by
  intro π idx
  simp only [isoTracePart4_apply, Function.comp_apply, kron_eq_ite, kron_iso4_symm]

/-- If `A` is symmetric, then `devTracePart4 A` is symmetric. -/
theorem IsSymmetric.isSymmetric_devTracePart4 {d : ℕ} {K : Type*} [Field K]
    {A : CubicTensor 4 d K} (hA : A.IsSymmetric) : (devTracePart4 A).IsSymmetric := by
  let M : CubicTensor 2 d K := CubicTensor.traceMat4 A
  have hM : ∀ u v : Fin d, M ![u, v] = M ![v, u] := by
    intro u v
    have h := hA.traceMat4 (Equiv.swap 0 1) ![v, u]
    simpa [M, Function.comp_def] using h
  have hswap : ∀ (x y : Fin 4) (idx : Fin 4 → Fin d),
      devTracePart4 A (idx ∘ Equiv.swap x y) = devTracePart4 A idx := by
    intro x y idx
    have hrw : ∀ j : Fin 4 → Fin d,
        devTracePart4 A j = ((d + 4 : ℕ) : K)⁻¹ *
          (M ![j 0, j 1] * kron (j 2) (j 3) +
           M ![j 0, j 2] * kron (j 1) (j 3) +
           M ![j 0, j 3] * kron (j 1) (j 2) +
           M ![j 1, j 2] * kron (j 0) (j 3) +
           M ![j 1, j 3] * kron (j 0) (j 2) +
           M ![j 2, j 3] * kron (j 0) (j 1)) := fun j ↦ rfl
    rw [hrw, hrw]
    congr 1
    refine fin4_swap_cases (P := fun τ ↦
      M ![idx (τ 0), idx (τ 1)] * kron (idx (τ 2)) (idx (τ 3)) +
        M ![idx (τ 0), idx (τ 2)] * kron (idx (τ 1)) (idx (τ 3)) +
        M ![idx (τ 0), idx (τ 3)] * kron (idx (τ 1)) (idx (τ 2)) +
        M ![idx (τ 1), idx (τ 2)] * kron (idx (τ 0)) (idx (τ 3)) +
        M ![idx (τ 1), idx (τ 3)] * kron (idx (τ 0)) (idx (τ 2)) +
        M ![idx (τ 2), idx (τ 3)] * kron (idx (τ 0)) (idx (τ 1)) =
      M ![idx 0, idx 1] * kron (idx 2) (idx 3) +
        M ![idx 0, idx 2] * kron (idx 1) (idx 3) +
        M ![idx 0, idx 3] * kron (idx 1) (idx 2) +
        M ![idx 1, idx 2] * kron (idx 0) (idx 3) +
        M ![idx 1, idx 3] * kron (idx 0) (idx 2) +
        M ![idx 2, idx 3] * kron (idx 0) (idx 1))
      rfl ?_ ?_ ?_ ?_ ?_ ?_ x y
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
        Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)]
      rw [hM (idx 1) (idx 0), kron_comm (R := K) (idx 1) (idx 0)]; ring
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 2)]
      rw [hM (idx 2) (idx 1), hM (idx 1) (idx 0), hM (idx 2) (idx 0),
        kron_comm (R := K) (idx 1) (idx 0), kron_comm (R := K) (idx 2) (idx 0),
        kron_comm (R := K) (idx 2) (idx 1)]; ring
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 3)]
      rw [hM (idx 3) (idx 1), hM (idx 3) (idx 2), hM (idx 3) (idx 0), hM (idx 1) (idx 0),
        hM (idx 2) (idx 0), kron_comm (R := K) (idx 1) (idx 0),
        kron_comm (R := K) (idx 2) (idx 0), kron_comm (R := K) (idx 3) (idx 0),
        kron_comm (R := K) (idx 3) (idx 1), kron_comm (R := K) (idx 3) (idx 2)]; ring
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2)]
      rw [hM (idx 2) (idx 1), kron_comm (R := K) (idx 2) (idx 1)]; ring
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3)]
      rw [hM (idx 3) (idx 2), hM (idx 3) (idx 1), hM (idx 2) (idx 1),
        kron_comm (R := K) (idx 2) (idx 1), kron_comm (R := K) (idx 3) (idx 1),
        kron_comm (R := K) (idx 3) (idx 2)]; ring
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)]
      rw [hM (idx 3) (idx 2), kron_comm (R := K) (idx 3) (idx 2)]; ring
  intro π idx
  induction π using Equiv.Perm.swap_induction_on generalizing idx with
  | one => rfl
  | swap_mul σ x y _ ih =>
    have hih := ih (idx ∘ Equiv.swap x y)
    have hcomp : idx ∘ ⇑(Equiv.swap x y * σ) = (idx ∘ Equiv.swap x y) ∘ ⇑σ := by
      funext k; simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    rw [hcomp, hih]
    exact hswap x y idx

/-- If `A` is symmetric, then `tracelessPart4 A` is symmetric. -/
theorem IsSymmetric.tracelessPart4 {d : ℕ} {K : Type*} [Field K]
    {A : CubicTensor 4 d K} (hA : A.IsSymmetric) : (CubicTensor.tracelessPart4 A).IsSymmetric :=
  isSymmetric_sub (isSymmetric_sub hA hA.isSymmetric_devTracePart4) (isSymmetric_isoTracePart4 A)

private lemma traceMat4_diag_sum {d : ℕ} {K : Type*} [Field K]
    (hd : (d : K) ≠ 0) (A : CubicTensor 4 d K) :
    ∑ p : Fin d, CubicTensor.traceMat4 A ![p, p] = 0 := by
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  let z : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
  have h0 := isTraceless_traceMat4 hd A 0 1 (by decide) (fun _ ↦ z)
  have hupd : ∀ p : Fin d,
      Function.update (Function.update (fun _ : Fin 2 ↦ z) 0 p) 1 p = ![p, p] := by
    intro p; funext r; fin_cases r <;> rfl
  simp_rw [hupd] at h0; exact h0

private lemma sum_devTracePart4_zero_one {d : ℕ} {K : Type*} [Field K]
    (hd : (d : K) ≠ 0) (hd4 : ((d + 4 : ℕ) : K) ≠ 0)
    {A : CubicTensor 4 d K} (hA : A.IsSymmetric) (k l : Fin d) :
    ∑ p : Fin d, devTracePart4 A ![p, p, k, l] = CubicTensor.traceMat4 A ![k, l] := by
  have hM : ∀ u v : Fin d, CubicTensor.traceMat4 A ![u, v] = CubicTensor.traceMat4 A ![v, u] := by
    intro u v
    have h := hA.traceMat4 (Equiv.swap 0 1) ![v, u]
    simpa [Function.comp_def] using h
  have hterm : ∀ p : Fin d,
      devTracePart4 A ![p, p, k, l] =
        ((d + 4 : ℕ) : K)⁻¹ *
          (CubicTensor.traceMat4 A ![p, p] * kron k l +
           CubicTensor.traceMat4 A ![k, p] * kron p l +
           CubicTensor.traceMat4 A ![l, p] * kron p k +
           CubicTensor.traceMat4 A ![k, p] * kron p l +
           CubicTensor.traceMat4 A ![l, p] * kron p k +
           CubicTensor.traceMat4 A ![k, l]) := by
    intro p
    rw [devTracePart4_apply, vec4_zero, vec4_one, vec4_two, vec4_three, hM p k, hM p l]
    simp only [↓reduceIte, mul_one, kron_eq_ite]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    traceMat4_diag_sum hd A, zero_mul, zero_add,
    sum_mul_kron l (fun p ↦ CubicTensor.traceMat4 A ![k, p]),
    sum_mul_kron k (fun p ↦ CubicTensor.traceMat4 A ![l, p]), hM l k,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcomb : CubicTensor.traceMat4 A ![k, l] + CubicTensor.traceMat4 A ![k, l] +
      CubicTensor.traceMat4 A ![k, l] + CubicTensor.traceMat4 A ![k, l] +
      (d : K) * CubicTensor.traceMat4 A ![k, l] =
      ((d + 4 : ℕ) : K) * CubicTensor.traceMat4 A ![k, l] := by push_cast; ring
  rw [hcomb, ← mul_assoc, inv_mul_cancel₀ hd4, one_mul]

private lemma sum_isoTracePart4_zero_one {d : ℕ} {K : Type*} [Field K]
    (hd2 : ((d + 2 : ℕ) : K) ≠ 0) (A : CubicTensor 4 d K) (k l : Fin d) :
    ∑ p : Fin d, isoTracePart4 A ![p, p, k, l] =
      (d : K)⁻¹ * doubleTrace4 A * kron k l := by
  have hterm : ∀ p : Fin d,
      isoTracePart4 A ![p, p, k, l] =
        ((d : K) * ((d + 2 : ℕ) : K))⁻¹ * doubleTrace4 A *
          (kron k l + kron k p * kron p l + kron l p * kron p k) := by
    intro p
    rw [isoTracePart4_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
    simp only [↓reduceIte, one_mul, kron_eq_ite, kron_comm p k, kron_comm p l]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_kron_mul k (fun p ↦ kron p l), sum_kron_mul l (fun p ↦ kron p k), kron_comm l k,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcomb : (d : K) * kron k l + kron k l + kron k l =
      ((d + 2 : ℕ) : K) * kron k l := by push_cast; ring
  rw [hcomb]
  have hrw : ((d : K) * ((d + 2 : ℕ) : K))⁻¹ * doubleTrace4 A * (((d + 2 : ℕ) : K) * kron k l) =
      (((d + 2 : ℕ) : K)⁻¹ * ((d + 2 : ℕ) : K)) * ((d : K)⁻¹ * doubleTrace4 A * kron k l) := by
    rw [mul_inv]; ring
  rw [hrw, inv_mul_cancel₀ hd2, one_mul]

/-- If `A` is symmetric and `d`, `d + 2`, `d + 4` are nonzero in `K`, then `tracelessPart4 A` is
completely traceless. -/
theorem IsSymmetric.isTraceless_tracelessPart4 {d : ℕ} {K : Type*} [Field K]
    (hd : (d : K) ≠ 0) (hd2 : ((d + 2 : ℕ) : K) ≠ 0) (hd4 : ((d + 4 : ℕ) : K) ≠ 0)
    {A : CubicTensor 4 d K} (hA : A.IsSymmetric) :
    (CubicTensor.tracelessPart4 A).IsTraceless := by
  rw [(hA.tracelessPart4).isTraceless_iff_contract_zero_one (by decide : 2 ≤ 4)]
  intro idx
  have hupd : ∀ p : Fin d,
      Function.update (Function.update idx ⟨0, by decide⟩ p) ⟨1, by decide⟩ p =
        ![p, p, idx 2, idx 3] := by
    intro p; funext r; fin_cases r <;> rfl
  simp_rw [hupd, tracelessPart4_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_devTracePart4_zero_one hd hd4 hA (idx 2) (idx 3),
    sum_isoTracePart4_zero_one hd2 A (idx 2) (idx 3),
    traceMat4_apply, vec2_zero, vec2_one, kron_eq_ite]
  ring

private lemma frobInner_traceless_kron_pair4 {d : ℕ} {K : Type*} [CommRing K]
    {T : CubicTensor 4 d K} (hT : T.IsTraceless) (M : CubicTensor 2 d K) :
    ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      T ![i, j, k, l] *
        (M ![i, j] * kron k l + M ![i, k] * kron j l + M ![i, l] * kron j k +
         M ![j, k] * kron i l + M ![j, l] * kron i k + M ![k, l] * kron i j) = 0 := by
  have hc01 : ∀ k l : Fin d, ∑ p : Fin d, T ![p, p, k, l] = 0 := by
    intro k l
    have h := hT 0 1 (by decide) ![k, k, k, l]
    have hupd : ∀ p : Fin d,
        Function.update (Function.update (![k, k, k, l] : Fin 4 → Fin d) 0 p) 1 p =
          ![p, p, k, l] := by intro p; funext r; fin_cases r <;> rfl
    simp_rw [hupd] at h; exact h
  have hc02 : ∀ j l : Fin d, ∑ p : Fin d, T ![p, j, p, l] = 0 := by
    intro j l
    have h := hT 0 2 (by decide) ![j, j, j, l]
    have hupd : ∀ p : Fin d,
        Function.update (Function.update (![j, j, j, l] : Fin 4 → Fin d) 0 p) 2 p =
          ![p, j, p, l] := by intro p; funext r; fin_cases r <;> rfl
    simp_rw [hupd] at h; exact h
  have hc03 : ∀ j k : Fin d, ∑ p : Fin d, T ![p, j, k, p] = 0 := by
    intro j k
    have h := hT 0 3 (by decide) ![j, j, k, j]
    have hupd : ∀ p : Fin d,
        Function.update (Function.update (![j, j, k, j] : Fin 4 → Fin d) 0 p) 3 p =
          ![p, j, k, p] := by intro p; funext r; fin_cases r <;> rfl
    simp_rw [hupd] at h; exact h
  have hc12 : ∀ i l : Fin d, ∑ p : Fin d, T ![i, p, p, l] = 0 := by
    intro i l
    have h := hT 1 2 (by decide) ![i, i, i, l]
    have hupd : ∀ p : Fin d,
        Function.update (Function.update (![i, i, i, l] : Fin 4 → Fin d) 1 p) 2 p =
          ![i, p, p, l] := by intro p; funext r; fin_cases r <;> rfl
    simp_rw [hupd] at h; exact h
  have hc13 : ∀ i k : Fin d, ∑ p : Fin d, T ![i, p, k, p] = 0 := by
    intro i k
    have h := hT 1 3 (by decide) ![i, i, k, i]
    have hupd : ∀ p : Fin d,
        Function.update (Function.update (![i, i, k, i] : Fin 4 → Fin d) 1 p) 3 p =
          ![i, p, k, p] := by intro p; funext r; fin_cases r <;> rfl
    simp_rw [hupd] at h; exact h
  have hc23 : ∀ i j : Fin d, ∑ p : Fin d, T ![i, j, p, p] = 0 := by
    intro i j
    have h := hT 2 3 (by decide) ![i, j, i, i]
    have hupd : ∀ p : Fin d,
        Function.update (Function.update (![i, j, i, i] : Fin 4 → Fin d) 2 p) 3 p =
          ![i, j, p, p] := by intro p; funext r; fin_cases r <;> rfl
    simp_rw [hupd] at h; exact h
  have hsplit : ∀ i j k l : Fin d,
      T ![i, j, k, l] *
        (M ![i, j] * kron k l + M ![i, k] * kron j l + M ![i, l] * kron j k +
         M ![j, k] * kron i l + M ![j, l] * kron i k + M ![k, l] * kron i j) =
      kron k l * (T ![i, j, k, l] * M ![i, j]) +
      kron j l * (T ![i, j, k, l] * M ![i, k]) +
      kron j k * (T ![i, j, k, l] * M ![i, l]) +
      kron i l * (T ![i, j, k, l] * M ![j, k]) +
      kron i k * (T ![i, j, k, l] * M ![j, l]) +
      kron i j * (T ![i, j, k, l] * M ![k, l]) := fun _ _ _ _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hs23 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      kron k l * (T ![i, j, k, l] * M ![i, j]) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hk : ∀ k : Fin d, ∑ l : Fin d, kron k l * (T ![i, j, k, l] * M ![i, j]) =
        T ![i, j, k, k] * M ![i, j] := fun k ↦
      sum_kron_mul k (fun l ↦ T ![i, j, k, l] * M ![i, j])
    simp_rw [hk, ← Finset.sum_mul, hc23 i j, zero_mul]
  have hs13 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      kron j l * (T ![i, j, k, l] * M ![i, k]) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hj : ∀ j : Fin d, ∑ l : Fin d, kron j l * (T ![i, j, k, l] * M ![i, k]) =
        T ![i, j, k, j] * M ![i, k] := fun j ↦
      sum_kron_mul j (fun l ↦ T ![i, j, k, l] * M ![i, k])
    simp_rw [hj, ← Finset.sum_mul, hc13 i k, zero_mul]
  have hs12 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      kron j k * (T ![i, j, k, l] * M ![i, l]) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hj : ∀ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, kron j k * (T ![i, j, k, l] * M ![i, l]) =
        ∑ l : Fin d, T ![i, j, j, l] * M ![i, l] := fun j ↦ by
      have hrewrite : ∀ k : Fin d, ∑ l : Fin d, kron j k * (T ![i, j, k, l] * M ![i, l]) =
          kron j k * ∑ l : Fin d, T ![i, j, k, l] * M ![i, l] := fun k ↦
        (Finset.mul_sum _ _ _).symm
      simp_rw [hrewrite]
      exact sum_kron_mul j (fun k ↦ ∑ l : Fin d, T ![i, j, k, l] * M ![i, l])
    simp_rw [hj]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [← Finset.sum_mul, hc12 i l, zero_mul]
  have hs03 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      kron i l * (T ![i, j, k, l] * M ![j, k]) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hi : ∀ i : Fin d, ∑ l : Fin d, kron i l * (T ![i, j, k, l] * M ![j, k]) =
        T ![i, j, k, i] * M ![j, k] := fun i ↦
      sum_kron_mul i (fun l ↦ T ![i, j, k, l] * M ![j, k])
    simp_rw [hi, ← Finset.sum_mul, hc03 j k, zero_mul]
  have hs02 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      kron i k * (T ![i, j, k, l] * M ![j, l]) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hi : ∀ i : Fin d, ∑ k : Fin d, ∑ l : Fin d, kron i k * (T ![i, j, k, l] * M ![j, l]) =
        ∑ l : Fin d, T ![i, j, i, l] * M ![j, l] := fun i ↦ by
      have hrewrite : ∀ k : Fin d, ∑ l : Fin d, kron i k * (T ![i, j, k, l] * M ![j, l]) =
          kron i k * ∑ l : Fin d, T ![i, j, k, l] * M ![j, l] := fun k ↦
        (Finset.mul_sum _ _ _).symm
      simp_rw [hrewrite]
      exact sum_kron_mul i (fun k ↦ ∑ l : Fin d, T ![i, j, k, l] * M ![j, l])
    simp_rw [hi]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [← Finset.sum_mul, hc02 j l, zero_mul]
  have hs01 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      kron i j * (T ![i, j, k, l] * M ![k, l]) = 0 := by
    have hi : ∀ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        kron i j * (T ![i, j, k, l] * M ![k, l]) =
        ∑ k : Fin d, ∑ l : Fin d, T ![i, i, k, l] * M ![k, l] := fun i ↦ by
      have hrewrite : ∀ j : Fin d,
          ∑ k : Fin d, ∑ l : Fin d, kron i j * (T ![i, j, k, l] * M ![k, l]) =
          kron i j * ∑ k : Fin d, ∑ l : Fin d, T ![i, j, k, l] * M ![k, l] := fun j ↦ by
        simp_rw [← Finset.mul_sum]
      simp_rw [hrewrite]
      exact sum_kron_mul i (fun j ↦ ∑ k : Fin d, ∑ l : Fin d, T ![i, j, k, l] * M ![k, l])
    simp_rw [hi]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [← Finset.sum_mul, hc01 k l, zero_mul]
  rw [hs23, hs13, hs12, hs03, hs02, hs01, add_zero, add_zero, add_zero, add_zero, add_zero]

/-- Mutual Frobenius orthogonality of `tracelessPart4 A` and `devTracePart4 A` for symmetric `A`. -/
theorem IsSymmetric.frobInner_tracelessPart4_devTracePart4 {d : ℕ} {K : Type*} [Field K]
    (hd : (d : K) ≠ 0) (hd2 : ((d + 2 : ℕ) : K) ≠ 0) (hd4 : ((d + 4 : ℕ) : K) ≠ 0)
    {A : CubicTensor 4 d K} (hA : A.IsSymmetric) :
    frobInner (CubicTensor.tracelessPart4 A) (devTracePart4 A) = 0 := by
  rw [frobInner_def, sum_fin4_eq]
  have hterm : ∀ i j k l : Fin d,
      CubicTensor.tracelessPart4 A ![i, j, k, l] * devTracePart4 A ![i, j, k, l] =
        ((d + 4 : ℕ) : K)⁻¹ *
          (CubicTensor.tracelessPart4 A ![i, j, k, l] *
            (CubicTensor.traceMat4 A ![i, j] * kron k l +
             CubicTensor.traceMat4 A ![i, k] * kron j l +
             CubicTensor.traceMat4 A ![i, l] * kron j k +
             CubicTensor.traceMat4 A ![j, k] * kron i l +
             CubicTensor.traceMat4 A ![j, l] * kron i k +
             CubicTensor.traceMat4 A ![k, l] * kron i j)) := by
    intro i j k l
    rw [devTracePart4_apply, vec4_zero, vec4_one, vec4_two, vec4_three, kron_eq_ite,
      kron_eq_ite, kron_eq_ite, kron_eq_ite, kron_eq_ite, kron_eq_ite]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [frobInner_traceless_kron_pair4 (hA.isTraceless_tracelessPart4 hd hd2 hd4)
    (CubicTensor.traceMat4 A), mul_zero]

/-- Mutual Frobenius orthogonality of `tracelessPart4 A` and `isoTracePart4 A` for symmetric `A`. -/
theorem IsSymmetric.frobInner_tracelessPart4_isoTracePart4 {d : ℕ} {K : Type*} [Field K]
    (hd : (d : K) ≠ 0) (hd2 : ((d + 2 : ℕ) : K) ≠ 0) (hd4 : ((d + 4 : ℕ) : K) ≠ 0)
    {A : CubicTensor 4 d K} (hA : A.IsSymmetric) :
    frobInner (CubicTensor.tracelessPart4 A) (isoTracePart4 A) = 0 := by
  rw [frobInner_def, sum_fin4_eq]
  let c : K := ((d : K) * ((d + 2 : ℕ) : K))⁻¹ * doubleTrace4 A
  have hterm : ∀ i j k l : Fin d,
      CubicTensor.tracelessPart4 A ![i, j, k, l] * isoTracePart4 A ![i, j, k, l] =
        c *
          (CubicTensor.tracelessPart4 A ![i, j, k, l] *
            (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k)) := by
    intro i j k l
    rw [isoTracePart4_apply, vec4_zero, vec4_one, vec4_two, vec4_three, kron_eq_ite,
      kron_eq_ite, kron_eq_ite, kron_eq_ite, kron_eq_ite, kron_eq_ite]
    simp only [c]
    ring
  have hsplit : ∀ i j k l : Fin d,
      CubicTensor.tracelessPart4 A ![i, j, k, l] *
        (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k) =
      kron k l * (CubicTensor.tracelessPart4 A ![i, j, k, l] * kron i j) +
      kron j l * (CubicTensor.tracelessPart4 A ![i, j, k, l] * kron i k) +
      kron j k * (CubicTensor.tracelessPart4 A ![i, j, k, l] * kron i l) := fun _ _ _ _ ↦ by ring
  have htr : (CubicTensor.tracelessPart4 A).IsTraceless := hA.isTraceless_tracelessPart4 hd hd2 hd4
  have hc12 : ∀ i l : Fin d, ∑ p : Fin d, CubicTensor.tracelessPart4 A ![i, p, p, l] = 0 := by
    intro i l
    have h := htr 1 2 (by decide) ![i, i, i, l]
    have hupd : ∀ p : Fin d,
        Function.update (Function.update (![i, i, i, l] : Fin 4 → Fin d) 1 p) 2 p =
          ![i, p, p, l] := by intro p; funext r; fin_cases r <;> rfl
    simp_rw [hupd] at h; exact h
  have hc13 : ∀ i k : Fin d, ∑ p : Fin d, CubicTensor.tracelessPart4 A ![i, p, k, p] = 0 := by
    intro i k
    have h := htr 1 3 (by decide) ![i, i, k, i]
    have hupd : ∀ p : Fin d,
        Function.update (Function.update (![i, i, k, i] : Fin 4 → Fin d) 1 p) 3 p =
          ![i, p, k, p] := by intro p; funext r; fin_cases r <;> rfl
    simp_rw [hupd] at h; exact h
  have hc23 : ∀ i j : Fin d, ∑ p : Fin d, CubicTensor.tracelessPart4 A ![i, j, p, p] = 0 := by
    intro i j
    have h := htr 2 3 (by decide) ![i, j, i, i]
    have hupd : ∀ p : Fin d,
        Function.update (Function.update (![i, j, i, i] : Fin 4 → Fin d) 2 p) 3 p =
          ![i, j, p, p] := by intro p; funext r; fin_cases r <;> rfl
    simp_rw [hupd] at h; exact h
  simp_rw [hterm, ← Finset.mul_sum, hsplit, Finset.sum_add_distrib]
  have hs1 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      kron k l * (CubicTensor.tracelessPart4 A ![i, j, k, l] * kron i j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hk : ∀ k : Fin d, ∑ l : Fin d,
        kron k l * (CubicTensor.tracelessPart4 A ![i, j, k, l] * kron i j) =
        CubicTensor.tracelessPart4 A ![i, j, k, k] * kron i j := fun k ↦
      sum_kron_mul k (fun l ↦ CubicTensor.tracelessPart4 A ![i, j, k, l] * kron i j)
    simp_rw [hk, ← Finset.sum_mul, hc23 i j, zero_mul]
  have hs2 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      kron j l * (CubicTensor.tracelessPart4 A ![i, j, k, l] * kron i k) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hj : ∀ j : Fin d, ∑ l : Fin d,
        kron j l * (CubicTensor.tracelessPart4 A ![i, j, k, l] * kron i k) =
        CubicTensor.tracelessPart4 A ![i, j, k, j] * kron i k := fun j ↦
      sum_kron_mul j (fun l ↦ CubicTensor.tracelessPart4 A ![i, j, k, l] * kron i k)
    simp_rw [hj, ← Finset.sum_mul, hc13 i k, zero_mul]
  have hs3 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      kron j k * (CubicTensor.tracelessPart4 A ![i, j, k, l] * kron i l) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hj : ∀ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        kron j k * (CubicTensor.tracelessPart4 A ![i, j, k, l] * kron i l) =
        ∑ l : Fin d, CubicTensor.tracelessPart4 A ![i, j, j, l] * kron i l := fun j ↦ by
      have hrewrite : ∀ k : Fin d, ∑ l : Fin d,
          kron j k * (CubicTensor.tracelessPart4 A ![i, j, k, l] * kron i l) =
          kron j k * ∑ l : Fin d, CubicTensor.tracelessPart4 A ![i, j, k, l] * kron i l :=
        fun k ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [hrewrite]
      exact sum_kron_mul j
        (fun k ↦ ∑ l : Fin d, CubicTensor.tracelessPart4 A ![i, j, k, l] * kron i l)
    simp_rw [hj]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [← Finset.sum_mul, hc12 i l, zero_mul]
  rw [hs1, hs2, hs3, add_zero, add_zero, mul_zero]

private lemma sum_pair_iso_base {d : ℕ} {K : Type*} [CommRing K]
    (M : CubicTensor 2 d K) (hM : ∑ p : Fin d, M ![p, p] = 0) :
    ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      (M ![i, j] * kron k l) *
        (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k) = 0 := by
  have hk : ∀ i j k : Fin d, ∑ l : Fin d,
      (M ![i, j] * kron k l) *
        (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k) =
      M ![i, j] * (kron i j * kron k k + kron i k * kron j k + kron i k * kron j k) := by
    intro i j k
    have hl : ∀ l : Fin d,
        (M ![i, j] * kron k l) *
          (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k) =
        kron k l * (M ![i, j] *
          (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k)) := fun _ ↦ by ring
    simp_rw [hl, sum_kron_mul]
  simp_rw [hk, kron_self, mul_one, mul_add, Finset.sum_add_distrib]
  have ha : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, M ![i, j] * kron i j = 0 := by
    have hi : ∀ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, M ![i, j] * kron i j =
        (d : K) * M ![i, i] := by
      intro i
      have hj : ∀ j : Fin d, ∑ k : Fin d, M ![i, j] * kron i j =
          kron i j * ((d : K) * M ![i, j]) := by
        intro j
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      simp_rw [hj]
      exact sum_kron_mul i (fun j ↦ (d : K) * M ![i, j])
    simp_rw [hi, ← Finset.mul_sum, hM, mul_zero]
  have hb : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, M ![i, j] * (kron i k * kron j k) = 0 := by
    have hsum : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, M ![i, j] * (kron i k * kron j k) =
        ∑ i : Fin d, M ![i, i] := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      have hk' : ∀ k : Fin d, ∑ j : Fin d, M ![i, j] * (kron i k * kron j k) =
          kron i k * M ![i, k] := by
        intro k
        have hj : ∀ j : Fin d, M ![i, j] * (kron i k * kron j k) =
            (M ![i, j] * kron i k) * kron j k := fun _ ↦ by ring
        simp_rw [hj, sum_mul_kron]
        ring
      simp_rw [hk']
      exact sum_kron_mul i (fun k ↦ M ![i, k])
    rw [hsum, hM]
  rw [ha, hb, add_zero, add_zero]

private lemma sum_pair_iso_perm {d : ℕ} {K : Type*} [CommRing K]
    (M : CubicTensor 2 d K) (hM : ∑ p : Fin d, M ![p, p] = 0)
    (π : Equiv.Perm (Fin 4)) :
    ∑ idx : Fin 4 → Fin d,
      (M ![idx (π 0), idx (π 1)] * kron (idx (π 2)) (idx (π 3))) *
        (kron (idx 0) (idx 1) * kron (idx 2) (idx 3) +
         kron (idx 0) (idx 2) * kron (idx 1) (idx 3) +
         kron (idx 0) (idx 3) * kron (idx 1) (idx 2)) = 0 := by
  have hrew : ∀ idx : Fin 4 → Fin d,
      (M ![idx (π 0), idx (π 1)] * kron (idx (π 2)) (idx (π 3))) *
        (kron (idx 0) (idx 1) * kron (idx 2) (idx 3) +
         kron (idx 0) (idx 2) * kron (idx 1) (idx 3) +
         kron (idx 0) (idx 3) * kron (idx 1) (idx 2)) =
      (M ![(idx ∘ π) 0, (idx ∘ π) 1] * kron ((idx ∘ π) 2) ((idx ∘ π) 3)) *
        (kron ((idx ∘ π) 0) ((idx ∘ π) 1) * kron ((idx ∘ π) 2) ((idx ∘ π) 3) +
         kron ((idx ∘ π) 0) ((idx ∘ π) 2) * kron ((idx ∘ π) 1) ((idx ∘ π) 3) +
         kron ((idx ∘ π) 0) ((idx ∘ π) 3) * kron ((idx ∘ π) 1) ((idx ∘ π) 2)) := by
    intro idx
    simp only [Function.comp_apply, kron_iso4_symm π idx]
  simp_rw [hrew]
  rw [← (Equiv.piCongrLeft (fun _ : Fin 4 ↦ Fin d) π).sum_comp]
  have hpi : ∀ x : Fin 4 → Fin d,
      Equiv.piCongrLeft (fun _ : Fin 4 ↦ Fin d) π x ∘ π = x := by
    intro x; funext k; simp
  simp_rw [hpi]
  rw [sum_fin4_eq]
  simp only [vec4_zero, vec4_one, vec4_two, vec4_three]
  exact sum_pair_iso_base M hM

private lemma sum_mat_kron_iso_zero {d : ℕ} {K : Type*} [CommRing K]
    (M : CubicTensor 2 d K) (hM : ∑ p : Fin d, M ![p, p] = 0) :
    ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      (M ![i, j] * kron k l + M ![i, k] * kron j l + M ![i, l] * kron j k +
       M ![j, k] * kron i l + M ![j, l] * kron i k + M ![k, l] * kron i j) *
      (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k) = 0 := by
  have hfin4 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      (M ![i, j] * kron k l + M ![i, k] * kron j l + M ![i, l] * kron j k +
       M ![j, k] * kron i l + M ![j, l] * kron i k + M ![k, l] * kron i j) *
      (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k) =
      ∑ idx : Fin 4 → Fin d,
        (M ![idx 0, idx 1] * kron (idx 2) (idx 3) +
         M ![idx 0, idx 2] * kron (idx 1) (idx 3) +
         M ![idx 0, idx 3] * kron (idx 1) (idx 2) +
         M ![idx 1, idx 2] * kron (idx 0) (idx 3) +
         M ![idx 1, idx 3] * kron (idx 0) (idx 2) +
         M ![idx 2, idx 3] * kron (idx 0) (idx 1)) *
        (kron (idx 0) (idx 1) * kron (idx 2) (idx 3) +
         kron (idx 0) (idx 2) * kron (idx 1) (idx 3) +
         kron (idx 0) (idx 3) * kron (idx 1) (idx 2)) :=
    (sum_fin4_eq (fun idx : Fin 4 → Fin d ↦
      (M ![idx 0, idx 1] * kron (idx 2) (idx 3) +
       M ![idx 0, idx 2] * kron (idx 1) (idx 3) +
       M ![idx 0, idx 3] * kron (idx 1) (idx 2) +
       M ![idx 1, idx 2] * kron (idx 0) (idx 3) +
       M ![idx 1, idx 3] * kron (idx 0) (idx 2) +
       M ![idx 2, idx 3] * kron (idx 0) (idx 1)) *
      (kron (idx 0) (idx 1) * kron (idx 2) (idx 3) +
       kron (idx 0) (idx 2) * kron (idx 1) (idx 3) +
       kron (idx 0) (idx 3) * kron (idx 1) (idx 2)))).symm
  rw [hfin4]
  have h1 := sum_pair_iso_perm M hM 1
  have h2 := sum_pair_iso_perm M hM (Equiv.swap 1 2)
  have h3 := sum_pair_iso_perm M hM (Equiv.swap 1 3 * Equiv.swap 2 3)
  have h4 := sum_pair_iso_perm M hM (Equiv.swap 0 1 * Equiv.swap 1 2)
  have h5 := sum_pair_iso_perm M hM (Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3)
  have h6 := sum_pair_iso_perm M hM (Equiv.swap 0 2 * Equiv.swap 1 3)
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte] at h1 h2 h3 h4 h5 h6
  have hdist : ∀ idx : Fin 4 → Fin d,
      (M ![idx 0, idx 1] * kron (idx 2) (idx 3) +
       M ![idx 0, idx 2] * kron (idx 1) (idx 3) +
       M ![idx 0, idx 3] * kron (idx 1) (idx 2) +
       M ![idx 1, idx 2] * kron (idx 0) (idx 3) +
       M ![idx 1, idx 3] * kron (idx 0) (idx 2) +
       M ![idx 2, idx 3] * kron (idx 0) (idx 1)) *
      (kron (idx 0) (idx 1) * kron (idx 2) (idx 3) +
       kron (idx 0) (idx 2) * kron (idx 1) (idx 3) +
       kron (idx 0) (idx 3) * kron (idx 1) (idx 2)) =
      (M ![idx 0, idx 1] * kron (idx 2) (idx 3)) *
        (kron (idx 0) (idx 1) * kron (idx 2) (idx 3) +
         kron (idx 0) (idx 2) * kron (idx 1) (idx 3) +
         kron (idx 0) (idx 3) * kron (idx 1) (idx 2)) +
      (M ![idx 0, idx 2] * kron (idx 1) (idx 3)) *
        (kron (idx 0) (idx 1) * kron (idx 2) (idx 3) +
         kron (idx 0) (idx 2) * kron (idx 1) (idx 3) +
         kron (idx 0) (idx 3) * kron (idx 1) (idx 2)) +
      (M ![idx 0, idx 3] * kron (idx 1) (idx 2)) *
        (kron (idx 0) (idx 1) * kron (idx 2) (idx 3) +
         kron (idx 0) (idx 2) * kron (idx 1) (idx 3) +
         kron (idx 0) (idx 3) * kron (idx 1) (idx 2)) +
      (M ![idx 1, idx 2] * kron (idx 0) (idx 3)) *
        (kron (idx 0) (idx 1) * kron (idx 2) (idx 3) +
         kron (idx 0) (idx 2) * kron (idx 1) (idx 3) +
         kron (idx 0) (idx 3) * kron (idx 1) (idx 2)) +
      (M ![idx 1, idx 3] * kron (idx 0) (idx 2)) *
        (kron (idx 0) (idx 1) * kron (idx 2) (idx 3) +
         kron (idx 0) (idx 2) * kron (idx 1) (idx 3) +
         kron (idx 0) (idx 3) * kron (idx 1) (idx 2)) +
      (M ![idx 2, idx 3] * kron (idx 0) (idx 1)) *
        (kron (idx 0) (idx 1) * kron (idx 2) (idx 3) +
         kron (idx 0) (idx 2) * kron (idx 1) (idx 3) +
         kron (idx 0) (idx 3) * kron (idx 1) (idx 2)) := fun _ ↦ by ring
  simp_rw [hdist, Finset.sum_add_distrib]
  rw [h1, h2, h3, h4, h5, h6, add_zero, add_zero, add_zero, add_zero, add_zero]

/-- Mutual Frobenius orthogonality of `devTracePart4 A` and `isoTracePart4 A` when
`(d : K) ≠ 0`. -/
theorem frobInner_devTracePart4_isoTracePart4 {d : ℕ} {K : Type*} [Field K]
    (hd : (d : K) ≠ 0) (A : CubicTensor 4 d K) :
    frobInner (devTracePart4 A) (isoTracePart4 A) = 0 := by
  rw [frobInner_def, sum_fin4_eq]
  have hterm : ∀ i j k l : Fin d,
      devTracePart4 A ![i, j, k, l] * isoTracePart4 A ![i, j, k, l] =
        (((d + 4 : ℕ) : K)⁻¹ * (((d : K) * ((d + 2 : ℕ) : K))⁻¹ * doubleTrace4 A)) *
          ((CubicTensor.traceMat4 A ![i, j] * kron k l +
            CubicTensor.traceMat4 A ![i, k] * kron j l +
            CubicTensor.traceMat4 A ![i, l] * kron j k +
            CubicTensor.traceMat4 A ![j, k] * kron i l +
            CubicTensor.traceMat4 A ![j, l] * kron i k +
            CubicTensor.traceMat4 A ![k, l] * kron i j) *
           (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k)) := by
    intro i j k l
    rw [devTracePart4_apply, isoTracePart4_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
      kron_eq_ite, kron_eq_ite, kron_eq_ite, kron_eq_ite, kron_eq_ite, kron_eq_ite]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_mat_kron_iso_zero (CubicTensor.traceMat4 A) (traceMat4_diag_sum hd A), mul_zero]

/-- Orthogonal invariance of `doubleTrace4` under `Q * Qᵀ = 1`. -/
theorem doubleTrace4_allModeMatrixProd {d : ℕ} {K : Type*} [CommRing K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (A : CubicTensor 4 d K) :
    doubleTrace4 (A.allModeMatrixProd Q) = doubleTrace4 A := by
  simp only [doubleTrace4_apply, allModeMatrixProd_apply]
  rw [Finset.sum_comm]
  have hp : ∀ p : Fin d, ∑ jdx : Fin 4 → Fin d, ∑ q : Fin d,
      A jdx * ∏ k : Fin 4, Q ((![p, p, q, q] : Fin 4 → Fin d) k) (jdx k) =
      ∑ jdx : Fin 4 → Fin d,
        (A jdx * (Q p (jdx 0) * Q p (jdx 1))) * kron (jdx 2) (jdx 3) := by
    intro p
    refine Finset.sum_congr rfl fun jdx _ ↦ ?_
    have hq : ∀ q : Fin d,
        A jdx * ∏ k : Fin 4, Q ((![p, p, q, q] : Fin 4 → Fin d) k) (jdx k) =
          (A jdx * (Q p (jdx 0) * Q p (jdx 1))) * (Q q (jdx 2) * Q q (jdx 3)) := by
      intro q
      rw [Fin.prod_univ_four, vec4_zero, vec4_one, vec4_two, vec4_three]
      ring
    simp_rw [hq, ← Finset.mul_sum]
    rw [sum_transpose_mul_of_eq_one hQ (jdx 2) (jdx 3)]
  have hcomm_lhs : (∑ q : Fin d, ∑ p : Fin d, ∑ jdx : Fin 4 → Fin d,
        A jdx * ∏ k : Fin 4, Q ((![p, p, q, q] : Fin 4 → Fin d) k) (jdx k)) =
      ∑ p : Fin d, ∑ jdx : Fin 4 → Fin d, ∑ q : Fin d,
        A jdx * ∏ k : Fin 4, Q ((![p, p, q, q] : Fin 4 → Fin d) k) (jdx k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
  rw [hcomm_lhs]
  have hsum_hp : (∑ p : Fin d, ∑ jdx : Fin 4 → Fin d, ∑ q : Fin d,
        A jdx * ∏ k : Fin 4, Q ((![p, p, q, q] : Fin 4 → Fin d) k) (jdx k)) =
      ∑ p : Fin d, ∑ jdx : Fin 4 → Fin d,
        (A jdx * (Q p (jdx 0) * Q p (jdx 1))) * kron (jdx 2) (jdx 3) :=
    Finset.sum_congr rfl fun p _ ↦ hp p
  rw [hsum_hp]
  rw [Finset.sum_comm]
  have hjdx : ∀ jdx : Fin 4 → Fin d,
      ∑ p : Fin d, (A jdx * (Q p (jdx 0) * Q p (jdx 1))) * kron (jdx 2) (jdx 3) =
        A jdx * (kron (jdx 0) (jdx 1) * kron (jdx 2) (jdx 3)) := by
    intro jdx
    have hp' : ∀ p : Fin d,
        (A jdx * (Q p (jdx 0) * Q p (jdx 1))) * kron (jdx 2) (jdx 3) =
          (A jdx * kron (jdx 2) (jdx 3)) * (Q p (jdx 0) * Q p (jdx 1)) := fun _ ↦ by ring
    simp_rw [hp', ← Finset.mul_sum, sum_transpose_mul_of_eq_one hQ (jdx 0) (jdx 1)]
    ring
  simp_rw [hjdx, sum_fin4_eq, vec4_zero, vec4_one, vec4_two, vec4_three]
  have ha : ∀ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      A ![a, b, c, e] * (kron a b * kron c e) =
      ∑ c : Fin d, A ![a, a, c, c] := by
    intro a
    have hb : ∀ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        A ![a, b, c, e] * (kron a b * kron c e) =
        kron a b * ∑ c : Fin d, A ![a, b, c, c] := by
      intro b
      have hc : ∀ c : Fin d, ∑ e : Fin d, A ![a, b, c, e] * (kron a b * kron c e) =
          kron a b * A ![a, b, c, c] := by
        intro c
        have he : ∀ e : Fin d, A ![a, b, c, e] * (kron a b * kron c e) =
            kron c e * (kron a b * A ![a, b, c, e]) := fun _ ↦ by ring
        simp_rw [he]
        exact sum_kron_mul c (fun e ↦ kron a b * A ![a, b, c, e])
      simp_rw [hc, ← Finset.mul_sum]
    simp_rw [hb]
    exact sum_kron_mul a (fun b ↦ ∑ c : Fin d, A ![a, b, c, c])
  simp_rw [ha]

/-- Orthogonal equivariance of `traceMat4` under `Q * Qᵀ = 1`. -/
theorem traceMat4_allModeMatrixProd {d : ℕ} {K : Type*} [Field K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (A : CubicTensor 4 d K) :
    (A.allModeMatrixProd Q).traceMat4 = (A.traceMat4).allModeMatrixProd Q := by
  funext idx
  rw [traceMat4_apply, doubleTrace4_allModeMatrixProd hQ, allModeMatrixProd_apply, sum_fin2_eq]
  have hfirst : ∑ p : Fin d, (A.allModeMatrixProd Q) ![p, p, idx 0, idx 1] =
      ∑ c : Fin d, ∑ e : Fin d,
        (∑ a : Fin d, A ![a, a, c, e]) * (Q (idx 0) c * Q (idx 1) e) := by
    simp only [allModeMatrixProd_apply]
    rw [Finset.sum_comm]
    have hjdx : ∀ jdx : Fin 4 → Fin d,
        ∑ p : Fin d, A jdx * ∏ k : Fin 4, Q ((![p, p, idx 0, idx 1] : Fin 4 → Fin d) k) (jdx k) =
          kron (jdx 0) (jdx 1) * (A jdx * (Q (idx 0) (jdx 2) * Q (idx 1) (jdx 3))) := by
      intro jdx
      have hp : ∀ p : Fin d,
          A jdx * ∏ k : Fin 4, Q ((![p, p, idx 0, idx 1] : Fin 4 → Fin d) k) (jdx k) =
            (A jdx * (Q (idx 0) (jdx 2) * Q (idx 1) (jdx 3))) *
              (Q p (jdx 0) * Q p (jdx 1)) := by
        intro p
        simp only [Fin.prod_univ_four, vec4_zero, vec4_one, vec4_two, vec4_three]
        ring
      simp_rw [hp, ← Finset.mul_sum, sum_transpose_mul_of_eq_one hQ (jdx 0) (jdx 1)]
      ring
    simp_rw [hjdx, sum_fin4_eq, vec4_zero, vec4_one, vec4_two, vec4_three]
    have ha : ∀ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        kron a b * (A ![a, b, c, e] * (Q (idx 0) c * Q (idx 1) e)) =
        ∑ c : Fin d, ∑ e : Fin d, A ![a, a, c, e] * (Q (idx 0) c * Q (idx 1) e) := by
      intro a
      have h := sum_kron_mul a (fun b ↦ ∑ c : Fin d, ∑ e : Fin d,
        A ![a, b, c, e] * (Q (idx 0) c * Q (idx 1) e))
      simp_rw [Finset.mul_sum] at h
      exact h
    simp_rw [ha]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_mul]
  have hsecond : (d : K)⁻¹ * doubleTrace4 A * (if idx 0 = idx 1 then 1 else 0) =
      ∑ c : Fin d, ∑ e : Fin d,
        ((d : K)⁻¹ * doubleTrace4 A * kron c e) * (Q (idx 0) c * Q (idx 1) e) := by
    have hc : ∀ c : Fin d, ∑ e : Fin d,
        ((d : K)⁻¹ * doubleTrace4 A * kron c e) * (Q (idx 0) c * Q (idx 1) e) =
        ((d : K)⁻¹ * doubleTrace4 A) * (Q (idx 0) c * Q (idx 1) c) := by
      intro c
      have he : ∀ e : Fin d,
          ((d : K)⁻¹ * doubleTrace4 A * kron c e) * (Q (idx 0) c * Q (idx 1) e) =
            kron c e * (((d : K)⁻¹ * doubleTrace4 A) * (Q (idx 0) c * Q (idx 1) e)) :=
        fun _ ↦ by ring
      simp_rw [he, sum_kron_mul]
    simp_rw [hc, ← Finset.mul_sum, sum_mul_transpose_of_eq_one hQ (idx 0) (idx 1), kron_eq_ite]
  rw [hfirst, hsecond]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  rw [traceMat4_apply, vec2_zero, vec2_one, Fin.prod_univ_two, vec2_zero, vec2_one, kron_eq_ite]
  ring

private lemma sum_kron_pair4_perm {d : ℕ} {K : Type*} [CommRing K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (B : CubicTensor 2 d K)
    (idx : Fin 4 → Fin d) (π : Equiv.Perm (Fin 4)) :
    ∑ jdx : Fin 4 → Fin d,
      (kron (jdx (π 0)) (jdx (π 1)) * B ![jdx (π 2), jdx (π 3)]) *
        ∏ k : Fin 4, Q (idx k) (jdx k) =
    kron (idx (π 0)) (idx (π 1)) *
      (B.allModeMatrixProd Q) ![idx (π 2), idx (π 3)] := by
  have hprod : ∀ jdx : Fin 4 → Fin d,
      ∏ k : Fin 4, Q (idx k) (jdx k) =
        Q (idx (π 0)) (jdx (π 0)) * Q (idx (π 1)) (jdx (π 1)) *
          Q (idx (π 2)) (jdx (π 2)) * Q (idx (π 3)) (jdx (π 3)) := by
    intro jdx
    rw [← Fintype.prod_equiv π (fun k ↦ Q (idx (π k)) (jdx (π k)))
      (fun k ↦ Q (idx k) (jdx k)) (fun _ ↦ rfl), Fin.prod_univ_four]
  simp_rw [hprod]
  rw [← (Equiv.piCongrLeft (fun _ : Fin 4 ↦ Fin d) π).sum_comp]
  simp only [Equiv.piCongrLeft_apply_apply]
  rw [sum_fin4_eq]
  simp only [vec4_zero, vec4_one, vec4_two, vec4_three]
  exact sum_kron_mul_pair2 hQ B (idx (π 0)) (idx (π 1)) (idx (π 2)) (idx (π 3))

/-- Orthogonal equivariance of `devTracePart4` under `Q * Qᵀ = 1`. -/
theorem devTracePart4_allModeMatrixProd {d : ℕ} {K : Type*} [Field K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (A : CubicTensor 4 d K) :
    (A.allModeMatrixProd Q).devTracePart4 = (A.devTracePart4).allModeMatrixProd Q := by
  funext idx
  rw [allModeMatrixProd_apply, devTracePart4_apply, traceMat4_allModeMatrixProd hQ]
  have hterm : ∀ jdx : Fin 4 → Fin d,
      devTracePart4 A jdx * ∏ k : Fin 4, Q (idx k) (jdx k) =
        ((d + 4 : ℕ) : K)⁻¹ *
          ((kron (jdx 2) (jdx 3) * CubicTensor.traceMat4 A ![jdx 0, jdx 1]) *
             ∏ k : Fin 4, Q (idx k) (jdx k) +
           (kron (jdx 1) (jdx 3) * CubicTensor.traceMat4 A ![jdx 0, jdx 2]) *
             ∏ k : Fin 4, Q (idx k) (jdx k) +
           (kron (jdx 1) (jdx 2) * CubicTensor.traceMat4 A ![jdx 0, jdx 3]) *
             ∏ k : Fin 4, Q (idx k) (jdx k) +
           (kron (jdx 0) (jdx 3) * CubicTensor.traceMat4 A ![jdx 1, jdx 2]) *
             ∏ k : Fin 4, Q (idx k) (jdx k) +
           (kron (jdx 0) (jdx 2) * CubicTensor.traceMat4 A ![jdx 1, jdx 3]) *
             ∏ k : Fin 4, Q (idx k) (jdx k) +
           (kron (jdx 0) (jdx 1) * CubicTensor.traceMat4 A ![jdx 2, jdx 3]) *
             ∏ k : Fin 4, Q (idx k) (jdx k)) := by
    intro jdx
    rw [devTracePart4_apply, kron_eq_ite, kron_eq_ite, kron_eq_ite, kron_eq_ite,
      kron_eq_ite, kron_eq_ite]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 := sum_kron_pair4_perm hQ (CubicTensor.traceMat4 A) idx (Equiv.swap 0 2 * Equiv.swap 1 3)
  have h2 := sum_kron_pair4_perm hQ (CubicTensor.traceMat4 A) idx
    (Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3)
  have h3 := sum_kron_pair4_perm hQ (CubicTensor.traceMat4 A) idx (Equiv.swap 0 1 * Equiv.swap 1 2)
  have h4 := sum_kron_pair4_perm hQ (CubicTensor.traceMat4 A) idx (Equiv.swap 1 3 * Equiv.swap 2 3)
  have h5 := sum_kron_pair4_perm hQ (CubicTensor.traceMat4 A) idx (Equiv.swap 1 2)
  have h6 := sum_kron_pair4_perm hQ (CubicTensor.traceMat4 A) idx 1
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte] at h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6, kron_eq_ite, kron_eq_ite, kron_eq_ite, kron_eq_ite,
    kron_eq_ite, kron_eq_ite]
  ring

/-- Orthogonal equivariance of `isoTracePart4` under `Q * Qᵀ = 1`. -/
theorem isoTracePart4_allModeMatrixProd {d : ℕ} {K : Type*} [Field K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (A : CubicTensor 4 d K) :
    (A.allModeMatrixProd Q).isoTracePart4 = (A.isoTracePart4).allModeMatrixProd Q := by
  funext idx
  rw [allModeMatrixProd_apply, isoTracePart4_apply, doubleTrace4_allModeMatrixProd hQ]
  let B : CubicTensor 2 d K := fun p ↦ kron (p 0) (p 1)
  have hterm : ∀ jdx : Fin 4 → Fin d,
      isoTracePart4 A jdx * ∏ k : Fin 4, Q (idx k) (jdx k) =
        (((d : K) * ((d + 2 : ℕ) : K))⁻¹ * doubleTrace4 A) *
          ((kron (jdx 0) (jdx 1) * B ![jdx 2, jdx 3]) * ∏ k : Fin 4, Q (idx k) (jdx k) +
           (kron (jdx 0) (jdx 2) * B ![jdx 1, jdx 3]) * ∏ k : Fin 4, Q (idx k) (jdx k) +
           (kron (jdx 0) (jdx 3) * B ![jdx 1, jdx 2]) * ∏ k : Fin 4, Q (idx k) (jdx k)) := by
    intro jdx
    rw [isoTracePart4_apply, kron_eq_ite, kron_eq_ite, kron_eq_ite, kron_eq_ite,
      kron_eq_ite, kron_eq_ite]
    simp only [B, vec2_zero, vec2_one]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 := sum_kron_pair4_perm hQ B idx 1
  have h2 := sum_kron_pair4_perm hQ B idx (Equiv.swap 1 2)
  have h3 := sum_kron_pair4_perm hQ B idx (Equiv.swap 1 3 * Equiv.swap 2 3)
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte] at h1 h2 h3
  rw [h1, h2, h3]
  have hB : ∀ u v : Fin d, B.allModeMatrixProd Q ![u, v] = kron u v := by
    intro u v
    rw [allModeMatrixProd_apply, sum_fin2_eq]
    have hp : ∀ p : Fin d, ∑ q : Fin d,
        B ![p, q] * ∏ k : Fin 2, Q ((![u, v] : Fin 2 → Fin d) k) ((![p, q] : Fin 2 → Fin d) k) =
        Q u p * Q v p := by
      intro p
      have hq : ∀ q : Fin d,
          B ![p, q] *
            ∏ k : Fin 2, Q ((![u, v] : Fin 2 → Fin d) k) ((![p, q] : Fin 2 → Fin d) k) =
            kron p q * (Q u p * Q v q) := by
        intro q; simp only [B, Fin.prod_univ_two, vec2_zero, vec2_one]
      simp_rw [hq, sum_kron_mul]
    simp_rw [hp, sum_mul_transpose_of_eq_one hQ u v]
  rw [hB, hB, hB, kron_eq_ite, kron_eq_ite, kron_eq_ite, kron_eq_ite, kron_eq_ite, kron_eq_ite]

/-- Orthogonal equivariance of `tracelessPart4` under `Q * Qᵀ = 1`. -/
theorem tracelessPart4_allModeMatrixProd {d : ℕ} {K : Type*} [Field K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (A : CubicTensor 4 d K) :
    (A.allModeMatrixProd Q).tracelessPart4 = (A.tracelessPart4).allModeMatrixProd Q := by
  rw [tracelessPart4_def, tracelessPart4_def, sub_allModeMatrixProd, sub_allModeMatrixProd,
    devTracePart4_allModeMatrixProd hQ, isoTracePart4_allModeMatrixProd hQ]

end Rank4

/-! ### Section 6: Dimension-2 non-degenerate rank-4 decomposition witness -/

section Witnesses

private lemma isSymmetric_single_val {m d : ℕ} {R : Type*} [Zero R] (z : Fin d) (c : R) :
    IsSymmetric (fun idx : Fin m → Fin d ↦ if ∀ k : Fin m, idx k = z then c else 0) := by
  intro π idx
  have hall : (∀ k : Fin m, idx (π k) = z) ↔ (∀ k : Fin m, idx k = z) :=
    ⟨fun h k ↦ by simpa using h (π.symm k), fun h k ↦ h (π k)⟩
  by_cases h : ∀ k : Fin m, idx k = z
  · simp [Function.comp_apply, h]
  · have h' : ¬ ∀ k : Fin m, idx (π k) = z := fun x ↦ h (hall.mp x)
    simp [Function.comp_apply, h, h']

/-- Dimension-2, order-4 real symmetric tensor supported on `(0, 0, 0, 0)` with entry `24`. -/
def symmTraceWitness4 : CubicTensor 4 2 ℝ :=
  fun idx ↦ if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 0 then 24 else 0

/-- Definitional unfolding of `CubicTensor.symmTraceWitness4`. -/
theorem symmTraceWitness4_def :
    symmTraceWitness4 =
      fun idx ↦ if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 0 then 24 else 0 := rfl

/-- Entry formula for `CubicTensor.symmTraceWitness4`. -/
@[simp, grind =] theorem symmTraceWitness4_apply (idx : Fin 4 → Fin 2) :
    symmTraceWitness4 idx =
      if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 0 then 24 else 0 := rfl

/-- Non-degenerate rank-4 decomposition witness on `symmTraceWitness4`. -/
theorem symmTraceWitness4_decomp :
    symmTraceWitness4.IsSymmetric ∧
      CubicTensor.tracelessPart4 symmTraceWitness4 ≠ 0 ∧
      devTracePart4 symmTraceWitness4 ≠ 0 ∧
      isoTracePart4 symmTraceWitness4 ≠ 0 ∧
      (CubicTensor.tracelessPart4 symmTraceWitness4).IsTraceless ∧
      symmTraceWitness4 =
        CubicTensor.tracelessPart4 symmTraceWitness4 + devTracePart4 symmTraceWitness4 +
          isoTracePart4 symmTraceWitness4 ∧
      frobInner (CubicTensor.tracelessPart4 symmTraceWitness4)
        (devTracePart4 symmTraceWitness4) = 0 ∧
      frobInner (CubicTensor.tracelessPart4 symmTraceWitness4)
        (isoTracePart4 symmTraceWitness4) = 0 ∧
      frobInner (devTracePart4 symmTraceWitness4) (isoTracePart4 symmTraceWitness4) = 0 := by
  have hd : ((2 : ℕ) : ℝ) ≠ 0 := by norm_num
  have hd2 : (((2 + 2 : ℕ) : ℝ)) ≠ 0 := by norm_num
  have hd4 : (((2 + 4 : ℕ) : ℝ)) ≠ 0 := by norm_num
  have heq : symmTraceWitness4 =
      fun idx : Fin 4 → Fin 2 ↦ if ∀ k : Fin 4, idx k = 0 then (24 : ℝ) else 0 := by
    funext idx
    have h4 : (idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 0) ↔ ∀ k : Fin 4, idx k = 0 :=
      ⟨fun ⟨h0, h1, h2, h3⟩ k ↦ by fin_cases k <;> assumption,
       fun h ↦ ⟨h 0, h 1, h 2, h 3⟩⟩
    simp only [symmTraceWitness4_apply, h4]
  have hsym : symmTraceWitness4.IsSymmetric := heq ▸ isSymmetric_single_val (0 : Fin 2) (24 : ℝ)
  have hiso : isoTracePart4 symmTraceWitness4 ≠ 0 := by
    intro h
    have h0000 := congrFun h ![0, 0, 0, 0]
    norm_num [isoTracePart4_apply, doubleTrace4_apply, Fin.sum_univ_two] at h0000
  have hdev : devTracePart4 symmTraceWitness4 ≠ 0 := by
    intro h
    have h0000 := congrFun h ![0, 0, 0, 0]
    norm_num [devTracePart4_apply, traceMat4_apply, doubleTrace4_apply, Fin.sum_univ_two] at h0000
  have htl : CubicTensor.tracelessPart4 symmTraceWitness4 ≠ 0 := by
    intro h
    have h0000 := congrFun h ![0, 0, 0, 0]
    norm_num [tracelessPart4_apply, devTracePart4_apply, isoTracePart4_apply, traceMat4_apply,
      doubleTrace4_apply, Fin.sum_univ_two] at h0000
  exact ⟨hsym, htl, hdev, hiso, hsym.isTraceless_tracelessPart4 hd hd2 hd4, decomp4_eq _,
    hsym.frobInner_tracelessPart4_devTracePart4 hd hd2 hd4,
    hsym.frobInner_tracelessPart4_isoTracePart4 hd hd2 hd4,
    frobInner_devTracePart4_isoTracePart4 hd _⟩

end Witnesses

end CubicTensor

