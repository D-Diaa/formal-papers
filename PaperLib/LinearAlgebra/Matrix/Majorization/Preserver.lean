/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.Majorization.AndoPreserver

/-!
# Linear Preservers of Strong Matrix Majorization and Li–Poon's Theorem

This module develops the theory of linear operators preserving strong matrix majorization
(`LinearMap.PreservesStrongMajorization`, `LinearMap.PreservesStrongMajorizationOn`):

1. **Strong matrix preserver predicates and block components**:
   `LinearMap.PreservesStrongMajorizationOn`, `LinearMap.PreservesStrongMajorization`, and
   `LinearMap.blockComponent`, with definitional, simplification, monotonicity, identity,
   composition, and column-sum reconstruction / uniqueness APIs.
2. **Li–Poon's theorem**: a linear operator
   `Φ : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ` preserves strong matrix
   majorization iff either `Φ X = ∑ j, (∑ i, X i j) • S j` or
   `Φ X = σ.permMatrix ℝ * X * R + J * X * S` where `J = Matrix.of (fun _ _ ↦ 1)` (together with
   the general `Fintype` version via `Matrix.reindex`).
3. **Matrix preserver witnesses**: explicit low-dimensional witnesses separating the two Li–Poon
   types, a non-preserver, and an operator whose block components preserve vector majorization
   while the matrix operator fails `LinearMap.PreservesStrongMajorization`.

## Main declarations

* `LinearMap.PreservesStrongMajorizationOn`, `LinearMap.PreservesStrongMajorization`.
* `LinearMap.blockComponent`, `LinearMap.eq_sum_blockComponent_col`,
  `LinearMap.eq_blockComponent_of_col_eq`, `LinearMap.blockComponent_unique_iff`.
* `LinearMap.preservesStrongMajorization_iff_liPoon`,
  `LinearMap.preservesStrongMajorization_iff_liPoon_fintype`.
* `LinearMap.exists_preservesStrongMajorization_type1_not_type2_fin2`,
  `LinearMap.exists_preservesStrongMajorization_type2_not_type1_fin2`,
  `LinearMap.exists_not_preservesStrongMajorization_fin2`,
  `LinearMap.exists_blockwise_preservesMajorization_not_preservesStrongMajorization_fin2`.
-/

public section

open Finset Matrix

namespace LinearMap

/-! ### 1. Strong matrix preserver predicates and block components -/

section StrongMatrixPreserver

variable {ι m : Type*} [Fintype ι] [DecidableEq ι]
variable {Φ Ψ : Matrix ι m ℝ →ₗ[ℝ] Matrix ι m ℝ} {S T : Set (Matrix ι m ℝ)}

/-- A linear map `Φ` preserves strong matrix majorization on `S ⊆ Matrix ι m ℝ` if `A ≺^s B`
with `A, B ∈ S` implies `Φ A ≺^s Φ B`. -/
def PreservesStrongMajorizationOn (Φ : Matrix ι m ℝ →ₗ[ℝ] Matrix ι m ℝ)
    (S : Set (Matrix ι m ℝ)) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, Matrix.StrongMajorizedBy A B → Matrix.StrongMajorizedBy (Φ A) (Φ B)

/-- Definitional expansion of `LinearMap.PreservesStrongMajorizationOn`. -/
theorem preservesStrongMajorizationOn_def :
    Φ.PreservesStrongMajorizationOn S ↔
      ∀ A ∈ S, ∀ B ∈ S,
        Matrix.StrongMajorizedBy A B → Matrix.StrongMajorizedBy (Φ A) (Φ B) := by
  rw [PreservesStrongMajorizationOn]

@[simp, grind =]
theorem preservesStrongMajorizationOn_iff :
    Φ.PreservesStrongMajorizationOn S ↔
      ∀ A ∈ S, ∀ B ∈ S,
        Matrix.StrongMajorizedBy A B → Matrix.StrongMajorizedBy (Φ A) (Φ B) :=
  preservesStrongMajorizationOn_def

theorem PreservesStrongMajorizationOn.mono_on (h : Φ.PreservesStrongMajorizationOn T)
    (hST : S ⊆ T) : Φ.PreservesStrongMajorizationOn S :=
  preservesStrongMajorizationOn_def.mpr fun A hA B hB hAB ↦
    preservesStrongMajorizationOn_def.mp h A (hST hA) B (hST hB) hAB

theorem preservesStrongMajorizationOn_id :
    (LinearMap.id : Matrix ι m ℝ →ₗ[ℝ] Matrix ι m ℝ).PreservesStrongMajorizationOn S :=
  preservesStrongMajorizationOn_def.mpr fun _ _ _ _ hAB ↦ hAB

theorem PreservesStrongMajorizationOn.comp (hΨ : Ψ.PreservesStrongMajorizationOn (Φ '' S))
    (hΦ : Φ.PreservesStrongMajorizationOn S) :
    (Ψ.comp Φ).PreservesStrongMajorizationOn S :=
  preservesStrongMajorizationOn_def.mpr fun A hA B hB hAB ↦
    preservesStrongMajorizationOn_def.mp hΨ (Φ A) ⟨A, hA, rfl⟩ (Φ B) ⟨B, hB, rfl⟩
      (preservesStrongMajorizationOn_def.mp hΦ A hA B hB hAB)

/-- A linear map `Φ : Matrix ι m ℝ →ₗ[ℝ] Matrix ι m ℝ` preserves strong matrix majorization if
`A ≺^s B` implies `Φ A ≺^s Φ B` for all `A, B`. -/
def PreservesStrongMajorization (Φ : Matrix ι m ℝ →ₗ[ℝ] Matrix ι m ℝ) : Prop :=
  ∀ A B : Matrix ι m ℝ, Matrix.StrongMajorizedBy A B → Matrix.StrongMajorizedBy (Φ A) (Φ B)

/-- Definitional expansion of `LinearMap.PreservesStrongMajorization`. -/
theorem preservesStrongMajorization_def :
    Φ.PreservesStrongMajorization ↔
      ∀ A B : Matrix ι m ℝ,
        Matrix.StrongMajorizedBy A B → Matrix.StrongMajorizedBy (Φ A) (Φ B) := by
  rw [PreservesStrongMajorization]

@[simp, grind =]
theorem preservesStrongMajorization_iff :
    Φ.PreservesStrongMajorization ↔
      ∀ A B : Matrix ι m ℝ,
        Matrix.StrongMajorizedBy A B → Matrix.StrongMajorizedBy (Φ A) (Φ B) :=
  preservesStrongMajorization_def

theorem preservesStrongMajorizationOn_univ_iff :
    Φ.PreservesStrongMajorizationOn Set.univ ↔ Φ.PreservesStrongMajorization := by
  rw [preservesStrongMajorizationOn_def, preservesStrongMajorization_def]
  simp

theorem PreservesStrongMajorization.preservesStrongMajorizationOn
    (h : Φ.PreservesStrongMajorization) :
    Φ.PreservesStrongMajorizationOn S :=
  (preservesStrongMajorizationOn_univ_iff.mpr h).mono_on (Set.subset_univ S)

theorem preservesStrongMajorization_id :
    (LinearMap.id : Matrix ι m ℝ →ₗ[ℝ] Matrix ι m ℝ).PreservesStrongMajorization :=
  preservesStrongMajorization_def.mpr fun _ _ hAB ↦ hAB

theorem PreservesStrongMajorization.comp (hΨ : Ψ.PreservesStrongMajorization)
    (hΦ : Φ.PreservesStrongMajorization) :
    (Ψ.comp Φ).PreservesStrongMajorization :=
  preservesStrongMajorization_def.mpr fun A B hAB ↦
    preservesStrongMajorization_def.mp hΨ (Φ A) (Φ B)
      (preservesStrongMajorization_def.mp hΦ A B hAB)

end StrongMatrixPreserver

section BlockComponent

variable {ι m : Type*} [DecidableEq m]

/-- The `(j, i)` block component `(ι → ℝ) →ₗ[ℝ] (ι → ℝ)` of a linear operator
`Φ : Matrix ι m ℝ →ₗ[ℝ] Matrix ι m ℝ`, mapping `v` to column `i` of
`Φ (Matrix.vecMulVec v (Pi.single j 1))`. -/
def blockComponent (Φ : Matrix ι m ℝ →ₗ[ℝ] Matrix ι m ℝ) (j i : m) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun v := (Φ (Matrix.vecMulVec v (Pi.single j 1))).col i
  map_add' u v := by
    ext r
    simp [Matrix.add_vecMulVec]
  map_smul' c v := by
    ext r
    simp [Matrix.smul_vecMulVec]

/-- Definitional expansion of `LinearMap.blockComponent`. -/
theorem blockComponent_def (Φ : Matrix ι m ℝ →ₗ[ℝ] Matrix ι m ℝ) (j i : m) (v : ι → ℝ) :
    Φ.blockComponent j i v = (Φ (Matrix.vecMulVec v (Pi.single j 1))).col i := by
  rw [blockComponent]; rfl

@[simp, grind =]
theorem blockComponent_apply (Φ : Matrix ι m ℝ →ₗ[ℝ] Matrix ι m ℝ) (j i : m) (v : ι → ℝ) :
    Φ.blockComponent j i v = (Φ (Matrix.vecMulVec v (Pi.single j 1))).col i :=
  blockComponent_def Φ j i v

private lemma eq_sum_vecMulVec_col_single [Fintype m] (X : Matrix ι m ℝ) :
    X = ∑ j : m, Matrix.vecMulVec (X.col j) (Pi.single j (1 : ℝ)) := by
  ext r k
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.single_apply]

/-- Every output column `(Φ X).col i` decomposes as the sum over `j` of the block components
`Φ.blockComponent j i (X.col j)`. -/
theorem eq_sum_blockComponent_col [Fintype m] (Φ : Matrix ι m ℝ →ₗ[ℝ] Matrix ι m ℝ)
    (X : Matrix ι m ℝ) (i : m) :
    (Φ X).col i = ∑ j : m, Φ.blockComponent j i (X.col j) := by
  conv_lhs => rw [eq_sum_vecMulVec_col_single X, map_sum]
  ext r
  simp [Matrix.sum_apply, blockComponent_apply]

/-- Uniqueness of the block-component representation of `Φ` on matrix columns. -/
theorem eq_blockComponent_of_col_eq [Fintype m] (Φ : Matrix ι m ℝ →ₗ[ℝ] Matrix ι m ℝ)
    (ψ : m → m → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)))
    (hψ : ∀ X : Matrix ι m ℝ, ∀ i : m, (Φ X).col i = ∑ j : m, ψ j i (X.col j))
    (j i : m) :
    ψ j i = Φ.blockComponent j i := by
  ext v r
  have hcol := hψ (Matrix.vecMulVec v (Pi.single j 1)) i
  have hcol_j : (Matrix.vecMulVec v (Pi.single j 1)).col j = v := by
    ext t; simp [Matrix.vecMulVec_apply]
  have hcol_ne {k : m} (hk : k ≠ j) : (Matrix.vecMulVec v (Pi.single j 1)).col k = 0 := by
    ext t; simp [Matrix.vecMulVec_apply, hk]
  have hsum : ∑ k : m, ψ k i ((Matrix.vecMulVec v (Pi.single j 1)).col k) = ψ j i v := by
    rw [Finset.sum_eq_single j]
    · rw [hcol_j]
    · intro k _ hk
      rw [hcol_ne hk, map_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsum] at hcol
  rw [blockComponent_apply, hcol]

/-- A family of linear maps `ψ j i` represents `(Φ X).col i = ∑ j, ψ j i (X.col j)` for all
`X` and `i` iff `ψ j i = Φ.blockComponent j i` for all `j, i`. -/
theorem blockComponent_unique_iff [Fintype m] (Φ : Matrix ι m ℝ →ₗ[ℝ] Matrix ι m ℝ)
    (ψ : m → m → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) :
    (∀ X : Matrix ι m ℝ, ∀ i : m, (Φ X).col i = ∑ j : m, ψ j i (X.col j)) ↔
      ∀ j i : m, ψ j i = Φ.blockComponent j i :=
  ⟨fun h j i ↦ eq_blockComponent_of_col_eq Φ ψ h j i,
    fun h X i ↦ by simp_rw [h]; exact eq_sum_blockComponent_col Φ X i⟩

end BlockComponent

/-! ### 2. Li–Poon's theorem -/

section LiPoon

private lemma mul_vecMulVec {n m : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (w : Fin m → ℝ) :
    D * Matrix.vecMulVec v w = Matrix.vecMulVec (D *ᵥ v) w := by
  ext r k
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

private lemma mul_col_eq_mulVec {n m : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    (D * B).col i = D *ᵥ B.col i := by
  ext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma blockComponent_preservesMajorization {n m : ℕ}
    {Φ : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ}
    (hΦ : Φ.PreservesStrongMajorization) (j i : Fin m) :
    (Φ.blockComponent j i).PreservesMajorization := by
  rw [preservesMajorization_def]
  intro u v huv
  obtain ⟨D, hD, rfl⟩ := TauCeti.majorizedBy_iff_exists_doublyStochastic.mp huv
  let B := Matrix.vecMulVec v (Pi.single j (1 : ℝ))
  let A := Matrix.vecMulVec (D *ᵥ v) (Pi.single j (1 : ℝ))
  have hAB : Matrix.StrongMajorizedBy A B :=
    Matrix.strongMajorizedBy_def.mpr ⟨D, hD, (mul_vecMulVec D v _).symm⟩
  obtain ⟨D', hD', hΦeq⟩ := Matrix.strongMajorizedBy_def.mp (hΦ A B hAB)
  have hcol : Φ.blockComponent j i (D *ᵥ v) = D' *ᵥ Φ.blockComponent j i v := by
    calc Φ.blockComponent j i (D *ᵥ v)
        = (Φ A).col i := (blockComponent_apply Φ j i (D *ᵥ v)).symm
      _ = (D' * Φ B).col i := by rw [hΦeq]
      _ = D' *ᵥ (Φ B).col i := mul_col_eq_mulVec D' (Φ B) i
      _ = D' *ᵥ Φ.blockComponent j i v := by rw [blockComponent_apply]
  rw [TauCeti.majorizedBy_iff_exists_doublyStochastic]
  exact ⟨D', hD', hcol⟩

private lemma swap_permMatrix_mulVec_sub {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) {a b : Fin n}
    (hab : a ≠ b) :
    let v₀ : Fin n → ℝ := Pi.single (σ₀ a) 1 - Pi.single (σ₀ b) 1
    (Equiv.swap (σ₀ a) (σ₀ b)).permMatrix ℝ *ᵥ v₀ = -v₀ := by
  intro v₀
  have hne : σ₀ a ≠ σ₀ b := fun h ↦ hab (σ₀.injective h)
  ext r
  rw [Matrix.permMatrix_mulVec]
  simp only [Function.comp_apply, Pi.neg_apply, Pi.sub_apply, v₀, Pi.single_apply]
  by_cases ha : r = σ₀ a
  · subst ha; simp [hne, hne.symm]
  · by_cases hb : r = σ₀ b
    · subst hb; simp [hne, hne.symm]
    · simp [Equiv.swap_apply_of_ne_of_ne ha hb, ha, hb]

private lemma swap_permMatrix_mulVec_add {n : ℕ} (σ₀ : Equiv.Perm (Fin n)) {a b : Fin n}
    (hab : a ≠ b) :
    let v₁ : Fin n → ℝ := Pi.single (σ₀ a) 1 + Pi.single (σ₀ b) 1
    (Equiv.swap (σ₀ a) (σ₀ b)).permMatrix ℝ *ᵥ v₁ = v₁ := by
  intro v₁
  have hne : σ₀ a ≠ σ₀ b := fun h ↦ hab (σ₀.injective h)
  ext r
  rw [Matrix.permMatrix_mulVec]
  simp only [Function.comp_apply, Pi.add_apply, v₁, Pi.single_apply]
  by_cases ha : r = σ₀ a
  · subst ha; simp [hne, hne.symm]
  · by_cases hb : r = σ₀ b
    · subst hb; simp [hne, hne.symm]
    · simp [Equiv.swap_apply_of_ne_of_ne ha hb, ha, hb]

private lemma perm_col_eq_of_strong {n m : ℕ}
    {Φ : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ}
    (hΦ : Φ.PreservesStrongMajorization)
    {j₀ i₀ : Fin m} {α₀ β₀ : ℝ} (hα₀ : α₀ ≠ 0) {σ₀ : Equiv.Perm (Fin n)}
    (hcomp₀ : ∀ x, Φ.blockComponent j₀ i₀ x =
      α₀ • (σ₀.permMatrix ℝ *ᵥ x) + (β₀ * ∑ r, x r) • (fun _ ↦ 1))
    {a b : Fin n} (hab : a ≠ b) (j : Fin m) (v₁ : Fin n → ℝ)
    (hv₁ : (Equiv.swap (σ₀ a) (σ₀ b)).permMatrix ℝ *ᵥ v₁ = v₁) :
    ∃ P : Equiv.Perm (Fin n),
      P a = b ∧ P b = a ∧
      ∀ i : Fin m, Φ.blockComponent j i v₁ = P.permMatrix ℝ *ᵥ Φ.blockComponent j i v₁ := by
  let Q := Equiv.swap (σ₀ a) (σ₀ b)
  let v₀ : Fin n → ℝ := Pi.single (σ₀ a) 1 - Pi.single (σ₀ b) 1
  have hQv₀ : Q.permMatrix ℝ *ᵥ v₀ = -v₀ := swap_permMatrix_mulVec_sub σ₀ hab
  let M₀ := Matrix.vecMulVec v₀ (Pi.single j₀ (1 : ℝ))
  let M₁ := Matrix.vecMulVec v₁ (Pi.single j (1 : ℝ))
  let B (t : ℝ) := t • M₀ + M₁
  let A (t : ℝ) := Q.permMatrix ℝ * B t
  have hAB (t : ℝ) : Matrix.StrongMajorizedBy (A t) (B t) :=
    Matrix.StrongMajorizedBy.of_eq_permMatrix_mul Q rfl
  have hBA (t : ℝ) : Matrix.StrongMajorizedBy (B t) (A t) :=
    Matrix.StrongMajorizedBy.of_eq_permMatrix_mul Q⁻¹ (by
      simp only [A, ← Matrix.mul_assoc, ← Matrix.permMatrix_mul]
      simp)
  have hexP (t : ℝ) : ∃ P : Equiv.Perm (Fin n), Φ (A t) = P.permMatrix ℝ * Φ (B t) :=
    Matrix.strongMajorizedBy_antisymm_iff_exists_permMatrix.mp
      ⟨hΦ (A t) (B t) (hAB t), hΦ (B t) (A t) (hBA t)⟩
  let N := Fintype.card (Equiv.Perm (Fin n))
  let Pfn : Fin (N + 1) → Equiv.Perm (Fin n) := fun k ↦ Classical.choose (hexP (k : ℝ))
  have hcard : Fintype.card (Equiv.Perm (Fin n)) < Fintype.card (Fin (N + 1)) := by
    simp [N]
  obtain ⟨k₁, k₂, hkne, hPeq⟩ := Fintype.exists_ne_map_eq_of_card_lt Pfn hcard
  let P := Pfn k₁
  have h1 : Φ (A (k₁ : ℝ)) = P.permMatrix ℝ * Φ (B (k₁ : ℝ)) :=
    Classical.choose_spec (hexP (k₁ : ℝ))
  have h2 : Φ (A (k₂ : ℝ)) = P.permMatrix ℝ * Φ (B (k₂ : ℝ)) := by
    change Φ (A (k₂ : ℝ)) = (Pfn k₁).permMatrix ℝ * Φ (B (k₂ : ℝ))
    rw [hPeq]
    exact Classical.choose_spec (hexP (k₂ : ℝ))
  have hQM₀ : Q.permMatrix ℝ * M₀ = -M₀ := by
    rw [mul_vecMulVec, hQv₀, Matrix.neg_vecMulVec]
  have hQM₁ : Q.permMatrix ℝ * M₁ = M₁ := by
    rw [mul_vecMulVec, hv₁]
  have hA_eq (t : ℝ) : A t = (-t) • M₀ + M₁ := by
    simp only [A, B, Matrix.mul_add, Matrix.mul_smul, hQM₀, hQM₁, neg_smul, smul_neg]
  have hdiff_eq : (k₂ : ℝ) - (k₁ : ℝ) ≠ 0 := by
    intro hzero
    apply hkne
    exact Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp hzero).symm)
  have hΦ_M₀ : -Φ M₀ = P.permMatrix ℝ * Φ M₀ := by
    have hsub := congrArg₂ (· - ·) h2 h1
    have hLHS : A (k₂ : ℝ) - A (k₁ : ℝ) = -(((k₂ : ℝ) - (k₁ : ℝ)) • M₀) := by
      rw [hA_eq, hA_eq]; ext r c; simp; ring
    have hRHS : B (k₂ : ℝ) - B (k₁ : ℝ) = ((k₂ : ℝ) - (k₁ : ℝ)) • M₀ := by
      simp only [B]; ext r c; simp; ring
    rw [← map_sub, hLHS, map_neg, map_smul, ← Matrix.mul_sub, ← map_sub, hRHS, map_smul,
      Matrix.mul_smul, ← smul_neg] at hsub
    exact smul_right_injective (Matrix (Fin n) (Fin m) ℝ) hdiff_eq hsub
  have hΦ_M₁ : Φ M₁ = P.permMatrix ℝ * Φ M₁ := by
    have h1' := h1
    rw [hA_eq, map_add, map_smul] at h1'
    simp only [B, map_add, map_smul, Matrix.mul_add, Matrix.mul_smul, ← hΦ_M₀, smul_neg,
      ← neg_smul] at h1'
    exact add_left_cancel h1'
  have hv₀_sum : ∑ r, v₀ r = 0 := by
    simp [v₀]
  have hcomp_v₀ : Φ.blockComponent j₀ i₀ v₀ = α₀ • (Pi.single a 1 - Pi.single b 1) := by
    rw [hcomp₀ v₀, hv₀_sum, mul_zero, zero_smul, add_zero]
    congr 1
    ext r
    rw [Matrix.permMatrix_mulVec]
    simp only [Function.comp_apply, Pi.sub_apply, v₀, Pi.single_apply, σ₀.injective.eq_iff]
  have hcol₀ := congrArg (fun M ↦ M.col i₀) hΦ_M₀
  have hcol₀_neg : (-Φ M₀).col i₀ = -(Φ M₀).col i₀ := by ext r; simp
  rw [hcol₀_neg, mul_col_eq_mulVec] at hcol₀
  have hcol₀' : -(Φ.blockComponent j₀ i₀ v₀) = P.permMatrix ℝ *ᵥ Φ.blockComponent j₀ i₀ v₀ := by
    simpa [M₀, blockComponent_apply] using hcol₀
  rw [hcomp_v₀, Matrix.mulVec_smul, ← smul_neg] at hcol₀'
  have hPdiff := smul_right_injective (Fin n → ℝ) hα₀ hcol₀'
  have hPa : P a = b := by
    have ha := congr_fun hPdiff a
    rw [Matrix.permMatrix_mulVec] at ha
    simp only [Pi.neg_apply, Pi.sub_apply, Function.comp_apply, Pi.single_apply, ↓reduceIte,
      hab, ↓reduceIte, sub_zero] at ha
    by_contra hne
    have h1' : (if P a = a then (1 : ℝ) else 0) = 1 ∨ (if P a = a then (1 : ℝ) else 0) = 0 := by
      split_ifs <;> simp
    simp only [hne, ↓reduceIte, sub_zero] at ha
    rcases h1' with h | h <;> linarith
  have hPb : P b = a := by
    have hb := congr_fun hPdiff b
    rw [Matrix.permMatrix_mulVec] at hb
    simp only [Pi.neg_apply, Pi.sub_apply, Function.comp_apply, Pi.single_apply, hab.symm,
      ↓reduceIte, zero_sub, neg_neg] at hb
    by_contra hne
    have h2' : (if P b = b then (1 : ℝ) else 0) = 1 ∨ (if P b = b then (1 : ℝ) else 0) = 0 := by
      split_ifs <;> simp
    simp only [hne, ↓reduceIte, zero_sub] at hb
    rcases h2' with h | h <;> linarith
  refine ⟨P, hPa, hPb, fun i ↦ ?_⟩
  have hcoli := congrArg (fun M ↦ M.col i) hΦ_M₁
  rw [mul_col_eq_mulVec] at hcoli
  simpa [M₁, blockComponent_apply] using hcoli

private lemma liPoon_sufficiency {n m : ℕ}
    {Φ : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ}
    (h : (∃ S : Fin m → Matrix (Fin n) (Fin m) ℝ,
        ∀ X, Φ X = ∑ j : Fin m, (∑ i : Fin n, X i j) • S j) ∨
      (∃ σ : Equiv.Perm (Fin n), ∃ R S : Matrix (Fin m) (Fin m) ℝ,
        ∀ X, Φ X = σ.permMatrix ℝ * X * R +
          (Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)) * X * S)) :
    Φ.PreservesStrongMajorization := by
  rw [preservesStrongMajorization_def]
  intro A B hAB
  rcases h with ⟨S, hS⟩ | ⟨σ, R, S, hσ⟩
  · have hsum : ∀ j : Fin m, ∑ i : Fin n, A i j = ∑ i : Fin n, B i j :=
      fun j ↦ Matrix.colSum_eq_of_strongMajorizedBy hAB j
    rw [hS A, hS B]
    simp_rw [hsum]
    exact Matrix.StrongMajorizedBy.refl _
  · obtain ⟨D, hD, rfl⟩ := Matrix.strongMajorizedBy_def.mp hAB
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let D' := σ.permMatrix ℝ * D * σ⁻¹.permMatrix ℝ
    have hD' : D' ∈ doublyStochastic ℝ (Fin n) :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ permMatrix_mem_doublyStochastic hD)
        permMatrix_mem_doublyStochastic
    have hJD : J * D = J := by
      ext r c
      simp [J, Matrix.mul_apply, sum_col_of_mem_doublyStochastic hD]
    have hD'J : D' * J = J := by
      ext r c
      simp [J, Matrix.mul_apply, sum_row_of_mem_doublyStochastic hD']
    refine Matrix.strongMajorizedBy_def.mpr ⟨D', hD', ?_⟩
    rw [hσ (D * B), hσ B]
    have hperm_inv : σ⁻¹.permMatrix ℝ * σ.permMatrix ℝ = 1 := by
      ext r c
      simp only [Matrix.mul_apply, PEquiv.toMatrix_toPEquiv_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ⁻¹ r)]
      · simp [Pi.single_apply, eq_comm]
      · intro y _ hy
        have hy' : y ≠ σ.symm r := hy
        simp [Pi.single_apply, hy']
      · intro hr
        exact absurd (Finset.mem_univ (σ⁻¹ r)) hr
    have h1 : D' * (σ.permMatrix ℝ * B * R) = σ.permMatrix ℝ * (D * B) * R := by
      calc D' * (σ.permMatrix ℝ * B * R)
          = σ.permMatrix ℝ * D * (σ⁻¹.permMatrix ℝ * σ.permMatrix ℝ) * (B * R) := by
              simp only [D', Matrix.mul_assoc]
        _ = σ.permMatrix ℝ * (D * B) * R := by
              rw [hperm_inv, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    have h2 : D' * (J * B * S) = J * (D * B) * S := by
      calc D' * (J * B * S)
          = (D' * J) * B * S := by simp only [Matrix.mul_assoc]
        _ = J * B * S := by rw [hD'J]
        _ = (J * D) * B * S := by rw [hJD]
        _ = J * (D * B) * S := by simp only [Matrix.mul_assoc]
    rw [Matrix.mul_add, h1, h2]

private lemma liPoon_necessity {n m : ℕ}
    {Φ : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ}
    (hΦ : Φ.PreservesStrongMajorization) :
    (∃ S : Fin m → Matrix (Fin n) (Fin m) ℝ,
        ∀ X, Φ X = ∑ j : Fin m, (∑ i : Fin n, X i j) • S j) ∨
      (∃ σ : Equiv.Perm (Fin n), ∃ R S : Matrix (Fin m) (Fin m) ℝ,
        ∀ X, Φ X = σ.permMatrix ℝ * X * R +
          (Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)) * X * S) := by
  by_cases hn0 : n = 0
  · subst hn0
    left
    refine ⟨0, fun X ↦ ?_⟩
    ext i j
    exact Fin.elim0 i
  · by_cases hm0 : m = 0
    · subst hm0
      left
      refine ⟨0, fun X ↦ ?_⟩
      ext i j
      exact Fin.elim0 j
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      by_cases hAllType1 : ∀ j i : Fin m, ∃ s : Fin n → ℝ,
          ∀ x, Φ.blockComponent j i x = (∑ r, x r) • s
      · choose s hs using hAllType1
        left
        refine ⟨fun j ↦ Matrix.of fun r i ↦ s j i r, fun X ↦ ?_⟩
        ext r i
        have hcol := congr_fun (eq_sum_blockComponent_col Φ X i) r
        simp only [Matrix.col_apply, Finset.sum_apply, hs, Pi.smul_apply, smul_eq_mul,
          Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply] at hcol ⊢
        exact hcol
      · right
        have hex_not : ∃ j₀ i₀ : Fin m, ¬ ∃ s : Fin n → ℝ,
            ∀ x, Φ.blockComponent j₀ i₀ x = (∑ r, x r) • s := by
          simpa [not_forall] using hAllType1
        obtain ⟨j₀, i₀, hnotType1⟩ := hex_not
        have hcomp₀_ando :=
          (preservesMajorization_iff_ando (Φ.blockComponent j₀ i₀)).mp
            (blockComponent_preservesMajorization hΦ j₀ i₀)
        obtain ⟨α₀, β₀, σ₀, hcomp₀⟩ := hcomp₀_ando.resolve_left hnotType1
        have hα₀ : α₀ ≠ 0 := by
          intro hzero
          apply hnotType1
          refine ⟨fun _ ↦ β₀, fun x ↦ ?_⟩
          ext r
          simp [hcomp₀ x, hzero, mul_comm]
        have hn2 : 2 ≤ n := by
          by_contra hlt2
          have hn1 : n = 1 := by omega
          subst hn1
          apply hnotType1
          refine ⟨fun _ ↦ α₀ + β₀, fun x ↦ ?_⟩
          ext r
          fin_cases r
          have hσ0 : σ₀ 0 = 0 := Subsingleton.elim _ _
          simp [hcomp₀ x, Matrix.permMatrix_mulVec, hσ0]
          ring
        have hblock : ∀ j i : Fin m, ∃ r s : ℝ, ∀ x : Fin n → ℝ,
            Φ.blockComponent j i x =
              r • (σ₀.permMatrix ℝ *ᵥ x) + (s * ∑ t, x t) • (fun _ ↦ 1) := by
          intro j i
          have hando := (preservesMajorization_iff_ando (Φ.blockComponent j i)).mp
            (blockComponent_preservesMajorization hΦ j i)
          rcases hando with ⟨s, hs⟩ | ⟨α, β, σ, hσ⟩
          · have hs_const : ∀ a b : Fin n, s a = s b := by
              intro a b
              by_cases hab : a = b
              · subst hab; rfl
              · let v₁ : Fin n → ℝ := Pi.single (σ₀ a) 1 + Pi.single (σ₀ b) 1
                have hv₁ : (Equiv.swap (σ₀ a) (σ₀ b)).permMatrix ℝ *ᵥ v₁ = v₁ :=
                  swap_permMatrix_mulVec_add σ₀ hab
                obtain ⟨P, hPa, _, hPi⟩ :=
                  perm_col_eq_of_strong hΦ hα₀ hcomp₀ hab j v₁ hv₁
                have hi := hPi i
                have hv₁_sum : ∑ t, v₁ t = 2 := by
                  simp [v₁, Finset.sum_add_distrib]; norm_num
                rw [hs v₁, hv₁_sum] at hi
                have hia := congr_fun hi a
                rw [Matrix.permMatrix_mulVec] at hia
                simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hPa] at hia
                linarith
            let s₀ := s ⟨0, hn_pos⟩
            refine ⟨0, s₀, fun x ↦ ?_⟩
            ext r
            simp [hs x, hs_const r ⟨0, hn_pos⟩, s₀, mul_comm]
          · by_cases hα : α = 0
            · refine ⟨0, β, fun x ↦ ?_⟩
              ext r
              simp [hσ x, hα]
            · rcases Nat.eq_or_lt_of_le hn2 with hn_eq2 | hn3
              · subst hn_eq2
                have hperm2 : σ = σ₀ ∨ σ = Equiv.swap 0 1 * σ₀ := by
                  have h0 : (σ * σ₀⁻¹) 0 = 0 ∨ (σ * σ₀⁻¹) 0 = 1 := by omega
                  have hne01 : ((σ * σ₀⁻¹) 1 : Fin 2) ≠ (σ * σ₀⁻¹) 0 :=
                    (σ * σ₀⁻¹).injective.ne (by decide)
                  rcases h0 with h0 | h0
                  · left
                    have h1 : (σ * σ₀⁻¹) 1 = 1 := by omega
                    have hid : σ * σ₀⁻¹ = 1 := by
                      ext k; fin_cases k <;> simp [h0, h1]
                    exact mul_inv_eq_one.mp hid
                  · right
                    have h1 : (σ * σ₀⁻¹) 1 = 0 := by omega
                    have hsw : σ * σ₀⁻¹ = Equiv.swap 0 1 := by
                      ext k; fin_cases k <;> simp [h0, h1]
                    calc σ = (σ * σ₀⁻¹) * σ₀ := by simp
                      _ = Equiv.swap 0 1 * σ₀ := by rw [hsw]
                rcases hperm2 with rfl | rfl
                · exact ⟨α, β, hσ⟩
                · refine ⟨-α, α + β, fun x ↦ ?_⟩
                  rw [hσ x]
                  ext t
                  rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one,
                    Function.comp_apply, Equiv.Perm.coe_mul]
                  have hpair : x ((Equiv.swap 0 1) (σ₀ t)) + x (σ₀ t) = ∑ k : Fin 2, x k := by
                    generalize σ₀ t = u
                    fin_cases u <;> simp [Fin.sum_univ_two, add_comm]
                  have hmul := congrArg (α * ·) hpair
                  linarith
              · have hσ_eq : σ = σ₀ := by
                  refine Equiv.ext fun c ↦ ?_
                  by_contra hne
                  let a := σ⁻¹ (σ₀ c)
                  have hac : a ≠ c := fun h ↦ hne (by
                    have := congrArg σ h
                    simpa [a] using this.symm)
                  have hex_b : ∃ b : Fin n, b ∉ ({c, a} : Finset (Fin n)) := by
                    have hcard : ({c, a} : Finset (Fin n)).card <
                        (Finset.univ : Finset (Fin n)).card := by
                      simp only [Finset.card_univ, Fintype.card_fin]
                      exact (Finset.card_le_two).trans_lt hn3
                    obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
                    exact ⟨b, hb⟩
                  obtain ⟨b, hb⟩ := hex_b
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
                  obtain ⟨hbc, hba⟩ := hb
                  let v₁ : Fin n → ℝ := Pi.single (σ₀ c) 1
                  have hv₁ : (Equiv.swap (σ₀ a) (σ₀ b)).permMatrix ℝ *ᵥ v₁ = v₁ := by
                    have h1 : σ₀ a ≠ σ₀ c := fun h ↦ hac (σ₀.injective h)
                    have h2 : σ₀ b ≠ σ₀ c := fun h ↦ hbc (σ₀.injective h)
                    ext r
                    rw [Matrix.permMatrix_mulVec]
                    simp only [Function.comp_apply, v₁, Pi.single_apply]
                    by_cases hr : r = σ₀ c
                    · subst hr; simp [Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm]
                    · have hne_swap : Equiv.swap (σ₀ a) (σ₀ b) r ≠ σ₀ c := by
                        intro heq
                        apply hr
                        have hsw := congrArg (Equiv.swap (σ₀ a) (σ₀ b)) heq
                        simpa [Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm] using hsw
                      simp [hr, hne_swap]
                  obtain ⟨P, hPa, _, hPi⟩ :=
                    perm_col_eq_of_strong hΦ hα₀ hcomp₀ (Ne.symm hba) j v₁ hv₁
                  have hi := hPi i
                  have hv₁_sum : ∑ t, v₁ t = 1 := by simp [v₁]
                  have hv₁_perm : σ.permMatrix ℝ *ᵥ v₁ = Pi.single a 1 := by
                    ext r
                    rw [Matrix.permMatrix_mulVec]
                    simp only [Function.comp_apply, v₁, Pi.single_apply]
                    have hiff : σ r = σ₀ c ↔ r = a :=
                      ⟨fun h ↦ by simp [a, ← h], fun h ↦ by simp [a, h]⟩
                    simp [hiff]
                  rw [hσ v₁, hv₁_sum, mul_one, hv₁_perm] at hi
                  have hia := congr_fun hi a
                  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.permMatrix_mulVec,
                    Matrix.permMatrix_mulVec] at hia
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
                    Pi.single_apply, ↓reduceIte, mul_one] at hia
                  have hPa_eq : P a = a := by
                    by_contra hne_Pa
                    have h0 : (if P a = a then (1 : ℝ) else 0) = 0 := by simp [hne_Pa]
                    rw [h0, mul_zero] at hia
                    exact hα (by linarith)
                  exact hba (hPa_eq.symm.trans hPa).symm
                refine ⟨α, β, fun x ↦ ?_⟩
                rw [hσ x, hσ_eq]
        choose r' s' hrs using hblock
        refine ⟨σ₀, Matrix.of r', Matrix.of s', fun X ↦ ?_⟩
        ext t i
        have hcol := congr_fun (eq_sum_blockComponent_col Φ X i) t
        simp only [Matrix.col_apply, Finset.sum_apply, hrs, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, mul_one, Matrix.permMatrix_mulVec, Function.comp_apply,
          Finset.sum_add_distrib] at hcol
        have h1 : (σ₀.permMatrix ℝ * X * Matrix.of r') t i =
            ∑ j : Fin m, r' j i * X (σ₀ t) j := by
          simp only [Matrix.mul_apply, Matrix.of_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hpm : (∑ j_1 : Fin n, σ₀.permMatrix ℝ t j_1 * X j_1 j) = X (σ₀ t) j := by
            change (σ₀.permMatrix ℝ *ᵥ X.col j) t = X (σ₀ t) j
            rw [Matrix.permMatrix_mulVec]
            rfl
          rw [hpm, mul_comm]
        have h2 : ((Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)) * X * Matrix.of s') t i =
            ∑ j : Fin m, s' j i * ∑ k : Fin n, X k j := by
          simp only [Matrix.mul_apply, Matrix.of_apply, one_mul]
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [Matrix.add_apply, h1, h2]
        exact hcol

/-- **Li–Poon's theorem (`Fin n × Fin m`)**: a linear operator
`Φ : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ` preserves strong matrix
majorization iff either `Φ X = ∑ j, (∑ i, X i j) • S j` for some
`S : Fin m → Matrix (Fin n) (Fin m) ℝ`, or `Φ X = σ.permMatrix ℝ * X * R + J * X * S` for some
`σ : Equiv.Perm (Fin n)` and `R, S : Matrix (Fin m) (Fin m) ℝ`, where
`J = Matrix.of (fun _ _ ↦ 1)`. -/
theorem preservesStrongMajorization_iff_liPoon {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ) :
    Φ.PreservesStrongMajorization ↔
      (∃ S : Fin m → Matrix (Fin n) (Fin m) ℝ,
        ∀ X, Φ X = ∑ j : Fin m, (∑ i : Fin n, X i j) • S j) ∨
      (∃ σ : Equiv.Perm (Fin n), ∃ R S : Matrix (Fin m) (Fin m) ℝ,
        ∀ X, Φ X = σ.permMatrix ℝ * X * R +
          (Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)) * X * S) :=
  ⟨liPoon_necessity, liPoon_sufficiency⟩

private lemma reindex_mul' {α β γ α' β' γ' : Type*}
    [Fintype β] [Fintype β'] (e₁ : α ≃ α') (e₂ : β ≃ β') (e₃ : γ ≃ γ')
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    Matrix.reindex e₁ e₃ (A * B) = Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B := by
  ext i k
  simp only [Matrix.reindex_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e₂.symm (fun j ↦ A (e₁.symm i) j * B j (e₃.symm k))).symm

private lemma reindex_inv_cancel' {α β γ δ : Type*} (ea : α ≃ γ) (eb : β ≃ δ)
    (M : Matrix α β ℝ) :
    Matrix.reindex ea.symm eb.symm (Matrix.reindex ea eb M) = M := by
  ext r c; simp [Matrix.reindex_apply]

private lemma reindex_doublyStochastic {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') {D : Matrix ι ι ℝ}
    (hD : D ∈ doublyStochastic ℝ ι) :
    Matrix.reindex e e D ∈ doublyStochastic ℝ ι' := by
  rw [mem_doublyStochastic_iff_sum] at hD ⊢
  refine ⟨fun i j ↦ hD.1 (e.symm i) (e.symm j), fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [Matrix.reindex_apply] using
      (Equiv.sum_comp e.symm (fun k ↦ D (e.symm i) k)).trans (hD.2.1 (e.symm i))
  · simpa [Matrix.reindex_apply] using
      (Equiv.sum_comp e.symm (fun k ↦ D k (e.symm j))).trans (hD.2.2 (e.symm j))

private lemma strongMajorizedBy_reindex_iff {ι ι' m m' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e₁ : ι ≃ ι') (e₂ : m ≃ m') (A B : Matrix ι m ℝ) :
    Matrix.StrongMajorizedBy (Matrix.reindex e₁ e₂ A) (Matrix.reindex e₁ e₂ B) ↔
      Matrix.StrongMajorizedBy A B := by
  constructor
  · intro h
    obtain ⟨D', hD', hEq⟩ := Matrix.strongMajorizedBy_def.mp h
    refine Matrix.strongMajorizedBy_def.mpr ⟨Matrix.reindex e₁.symm e₁.symm D',
      reindex_doublyStochastic e₁.symm hD', ?_⟩
    have hre := congrArg (Matrix.reindex e₁.symm e₂.symm) hEq
    rw [reindex_inv_cancel', reindex_mul' e₁.symm e₁.symm e₂.symm, reindex_inv_cancel'] at hre
    exact hre
  · intro h
    obtain ⟨D, hD, hEq⟩ := Matrix.strongMajorizedBy_def.mp h
    refine Matrix.strongMajorizedBy_def.mpr ⟨Matrix.reindex e₁ e₁ D,
      reindex_doublyStochastic e₁ hD, ?_⟩
    have hre := congrArg (Matrix.reindex e₁ e₂) hEq
    rw [reindex_mul' e₁ e₁ e₂] at hre
    exact hre

/-- **Li–Poon's theorem (`Fintype` transfer)**: a linear operator
`Φ : Matrix ι m ℝ →ₗ[ℝ] Matrix ι m ℝ` on finite index types `ι, m` preserves strong matrix
majorization iff either `Φ X = ∑ j, (∑ i, X i j) • S j` for some `S : m → Matrix ι m ℝ`, or
`Φ X = σ.permMatrix ℝ * X * R + J * X * S` for some `σ : Equiv.Perm ι` and
`R, S : Matrix m m ℝ`, where `J = Matrix.of (fun _ _ ↦ 1)`. -/
theorem preservesStrongMajorization_iff_liPoon_fintype {ι m : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype m]
    (Φ : Matrix ι m ℝ →ₗ[ℝ] Matrix ι m ℝ) :
    Φ.PreservesStrongMajorization ↔
      (∃ S : m → Matrix ι m ℝ,
        ∀ X, Φ X = ∑ j : m, (∑ i : ι, X i j) • S j) ∨
      (∃ σ : Equiv.Perm ι, ∃ R S : Matrix m m ℝ,
        ∀ X, Φ X = σ.permMatrix ℝ * X * R +
          (Matrix.of fun _ _ : ι ↦ (1 : ℝ)) * X * S) := by
  let e₁ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e₂ : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let Ψ : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card m)) ℝ →ₗ[ℝ]
      Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card m)) ℝ :=
    { toFun := fun Y ↦ Matrix.reindex e₁ e₂ (Φ (Matrix.reindex e₁.symm e₂.symm Y))
      map_add' := fun X Y ↦ by
        have hadd : Matrix.reindex e₁.symm e₂.symm (X + Y) =
            Matrix.reindex e₁.symm e₂.symm X + Matrix.reindex e₁.symm e₂.symm Y := rfl
        rw [hadd, map_add]
        rfl
      map_smul' := fun c X ↦ by
        have hsmul : Matrix.reindex e₁.symm e₂.symm (c • X) =
            c • Matrix.reindex e₁.symm e₂.symm X := rfl
        rw [hsmul, map_smul]
        rfl }
  have hpres_iff : Φ.PreservesStrongMajorization ↔ Ψ.PreservesStrongMajorization := by
    simp only [preservesStrongMajorization_def, Ψ, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro h A' B' hAB'
      have hAB : Matrix.StrongMajorizedBy (Matrix.reindex e₁.symm e₂.symm A')
          (Matrix.reindex e₁.symm e₂.symm B') :=
        (strongMajorizedBy_reindex_iff e₁.symm e₂.symm A' B').mpr hAB'
      exact (strongMajorizedBy_reindex_iff e₁ e₂ _ _).mpr (h _ _ hAB)
    · intro h A B hAB
      have hAB' : Matrix.StrongMajorizedBy (Matrix.reindex e₁ e₂ A) (Matrix.reindex e₁ e₂ B) :=
        (strongMajorizedBy_reindex_iff e₁ e₂ A B).mpr hAB
      have hres := h (Matrix.reindex e₁ e₂ A) (Matrix.reindex e₁ e₂ B) hAB'
      have hreA : Matrix.reindex e₁.symm e₂.symm (Matrix.reindex e₁ e₂ A) = A :=
        reindex_inv_cancel' e₁ e₂ A
      have hreB : Matrix.reindex e₁.symm e₂.symm (Matrix.reindex e₁ e₂ B) = B :=
        reindex_inv_cancel' e₁ e₂ B
      rw [hreA, hreB] at hres
      exact (strongMajorizedBy_reindex_iff e₁ e₂ (Φ A) (Φ B)).mp hres
  rw [hpres_iff, preservesStrongMajorization_iff_liPoon Ψ]
  constructor
  · rintro (⟨S', hS'⟩ | ⟨σ', R', S', hσ'⟩)
    · left
      refine ⟨fun j ↦ Matrix.reindex e₁.symm e₂.symm (S' (e₂ j)), fun X ↦ ?_⟩
      have hre := congrArg (Matrix.reindex e₁.symm e₂.symm) (hS' (Matrix.reindex e₁ e₂ X))
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk] at hre
      rw [reindex_inv_cancel', reindex_inv_cancel'] at hre
      rw [hre]
      ext r c
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Equiv.symm_symm]
      refine (Fintype.sum_equiv e₂ _ _ fun j ↦ ?_).symm
      simp only [Equiv.symm_apply_apply]
      congr 2
      exact Fintype.sum_equiv e₁ (fun i ↦ X i j) (fun i' ↦ X (e₁.symm i') j) fun i ↦ by simp
    · right
      let σ : Equiv.Perm ι := e₁.trans (σ'.trans e₁.symm)
      refine ⟨σ, Matrix.reindex e₂.symm e₂.symm R', Matrix.reindex e₂.symm e₂.symm S', fun X ↦ ?_⟩
      have hre := congrArg (Matrix.reindex e₁.symm e₂.symm) (hσ' (Matrix.reindex e₁ e₂ X))
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk] at hre
      rw [reindex_inv_cancel', reindex_inv_cancel'] at hre
      rw [hre]
      have hperm : Matrix.reindex e₁.symm e₁.symm (σ'.permMatrix ℝ) = σ.permMatrix ℝ := by
        ext r c
        simp only [Matrix.reindex_apply, Equiv.symm_symm, PEquiv.toMatrix_toPEquiv_apply,
          σ, Equiv.trans_apply, Pi.single_apply]
        have hiff : σ' (e₁ r) = e₁ c ↔ c = e₁.symm (σ' (e₁ r)) :=
          ⟨fun h ↦ by simp [h], fun h ↦ by rw [h]; simp⟩
        simp [hiff]
      have hJ : Matrix.reindex e₁.symm e₁.symm
          (Matrix.of fun _ _ : Fin (Fintype.card ι) ↦ (1 : ℝ)) =
          Matrix.of fun _ _ : ι ↦ (1 : ℝ) := by
        ext r c; simp
      have hadd : Matrix.reindex e₁.symm e₂.symm
          (σ'.permMatrix ℝ * Matrix.reindex e₁ e₂ X * R' +
            (Matrix.of fun _ _ : Fin (Fintype.card ι) ↦ (1 : ℝ)) *
              Matrix.reindex e₁ e₂ X * S') =
          Matrix.reindex e₁.symm e₂.symm (σ'.permMatrix ℝ * Matrix.reindex e₁ e₂ X * R') +
            Matrix.reindex e₁.symm e₂.symm
              ((Matrix.of fun _ _ : Fin (Fintype.card ι) ↦ (1 : ℝ)) *
                Matrix.reindex e₁ e₂ X * S') := rfl
      rw [hadd, reindex_mul' e₁.symm e₂.symm e₂.symm, reindex_mul' e₁.symm e₁.symm e₂.symm,
        hperm, reindex_mul' e₁.symm e₂.symm e₂.symm, reindex_mul' e₁.symm e₁.symm e₂.symm,
        hJ, reindex_inv_cancel']
  · rintro (⟨S, hS⟩ | ⟨σ, R, S, hσ⟩)
    · left
      refine ⟨fun j' ↦ Matrix.reindex e₁ e₂ (S (e₂.symm j')), fun Y ↦ ?_⟩
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, hS]
      ext r c
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Equiv.symm_symm]
      refine Fintype.sum_equiv e₂ _ _ fun j ↦ ?_
      simp only [Equiv.symm_apply_apply]
      congr 2
      exact Fintype.sum_equiv e₁ _ _ fun i ↦ by simp
    · right
      let σ' : Equiv.Perm (Fin (Fintype.card ι)) := e₁.symm.trans (σ.trans e₁)
      refine ⟨σ', Matrix.reindex e₂ e₂ R, Matrix.reindex e₂ e₂ S, fun Y ↦ ?_⟩
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, hσ]
      have hperm : Matrix.reindex e₁ e₁ (σ.permMatrix ℝ) = σ'.permMatrix ℝ := by
        ext r c
        simp only [Matrix.reindex_apply, PEquiv.toMatrix_toPEquiv_apply, σ', Equiv.trans_apply,
          Pi.single_apply]
        have hiff : σ (e₁.symm r) = e₁.symm c ↔ e₁ (σ (e₁.symm r)) = c :=
          ⟨fun h ↦ by simp [h], fun h ↦ by rw [← h]; simp⟩
        simp [hiff, eq_comm]
      have hJ : Matrix.reindex e₁ e₁ (Matrix.of fun _ _ : ι ↦ (1 : ℝ)) =
          Matrix.of fun _ _ : Fin (Fintype.card ι) ↦ (1 : ℝ) := by
        ext r c; simp
      have hadd' : Matrix.reindex e₁ e₂
          (σ.permMatrix ℝ * Matrix.reindex e₁.symm e₂.symm Y * R +
            (Matrix.of fun _ _ : ι ↦ (1 : ℝ)) * Matrix.reindex e₁.symm e₂.symm Y * S) =
          Matrix.reindex e₁ e₂ (σ.permMatrix ℝ * Matrix.reindex e₁.symm e₂.symm Y * R) +
            Matrix.reindex e₁ e₂
              ((Matrix.of fun _ _ : ι ↦ (1 : ℝ)) * Matrix.reindex e₁.symm e₂.symm Y * S) := rfl
      have hre_y : Matrix.reindex e₁ e₂ (Matrix.reindex e₁.symm e₂.symm Y) = Y := by
        ext r c; simp [Matrix.reindex_apply]
      rw [hadd', reindex_mul' e₁ e₂ e₂, reindex_mul' e₁ e₁ e₂, hperm,
        reindex_mul' e₁ e₂ e₂, reindex_mul' e₁ e₁ e₂, hJ, hre_y]

end LiPoon

/-! ### 3. Matrix preserver witnesses -/

section MatrixWitnesses

/-- Positive Li–Poon witness on `Matrix (Fin 2) (Fin 2) ℝ`: a Type 1 column-sum map preserves
strong matrix majorization without being of Li–Poon Type 2. -/
theorem exists_preservesStrongMajorization_type1_not_type2_fin2 :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
      Φ.PreservesStrongMajorization ∧
      ¬ (∃ σ : Equiv.Perm (Fin 2), ∃ R S : Matrix (Fin 2) (Fin 2) ℝ,
          ∀ X, Φ X = σ.permMatrix ℝ * X * R +
            (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) * X * S) := by
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then (i.val + 1 : ℝ) else 0
  let Φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun X ↦ (X 0 0 + X 1 0) • S₀
      map_add' := fun X Y ↦ by ext i j; simp; ring
      map_smul' := fun c X ↦ by ext i j; simp; ring }
  refine ⟨Φ, ?_, ?_⟩
  · rw [preservesStrongMajorization_iff_liPoon]
    left
    refine ⟨fun j ↦ if j = 0 then S₀ else 0, fun X ↦ ?_⟩
    simp [Φ, Fin.sum_univ_two]
  · rintro ⟨σ, R, S, hσ⟩
    let X₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else -1) else 0
    have hX0 : Φ X₀ = 0 := by
      ext i j; simp [Φ, X₀]
    have hJ0 : (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) * X₀ * S = 0 := by
      ext i j
      simp [Matrix.mul_apply, X₀, Fin.sum_univ_two]
    have hσ0 := hσ X₀
    rw [hX0, hJ0, add_zero] at hσ0
    have hR00 : R 0 0 = 0 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M (σ⁻¹ 0) 0) hσ0
      simpa [Matrix.mul_apply, X₀, Fin.sum_univ_two] using h.symm
    have hR01 : R 0 1 = 0 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M (σ⁻¹ 0) 1) hσ0
      simpa [Matrix.mul_apply, X₀, Fin.sum_univ_two] using h.symm
    let Y₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    have hσY := hσ Y₀
    have hPY : σ.permMatrix ℝ * Y₀ * R = 0 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two, Y₀, Matrix.of_apply,
        PEquiv.toMatrix_toPEquiv_apply]
      by_cases hi : σ i = 0
      · fin_cases j <;> simp [hi, hR00, hR01]
      · simp [hi]
    rw [hPY, zero_add] at hσY
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hσY
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hσY
    have hJeq : ((Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) * Y₀ * S) 0 0 =
        ((Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) * Y₀ * S) 1 0 := by
      simp [Matrix.mul_apply]
    rw [← h0, ← h1] at hJeq
    norm_num [Φ, S₀, Y₀] at hJeq

/-- Positive Li–Poon witness on `Matrix (Fin 2) (Fin 2) ℝ`: the identity map is a Type 2 strong
majorization preserver that is not of Type 1. -/
theorem exists_preservesStrongMajorization_type2_not_type1_fin2 :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
      Φ.PreservesStrongMajorization ∧
      ¬ (∃ S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
          ∀ X, Φ X = ∑ j : Fin 2, (∑ i : Fin 2, X i j) • S j) := by
  refine ⟨LinearMap.id, preservesStrongMajorization_id, ?_⟩
  rintro ⟨S, hS⟩
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 then 1 else -1
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) (hS X₀)
  simp [X₀, Fin.sum_univ_two] at h

/-- Negative witness on `Matrix (Fin 2) (Fin 2) ℝ`: projecting onto the `(0, 0)` entry fails
`LinearMap.PreservesStrongMajorization`. -/
theorem exists_not_preservesStrongMajorization_fin2 :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
      ¬ Φ.PreservesStrongMajorization := by
  let Φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun X ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then X 0 0 else 0
      map_add' := fun X Y ↦ by ext i j; by_cases h : i = 0 ∧ j = 0 <;> simp [h]
      map_smul' := fun c X ↦ by ext i j; by_cases h : i = 0 ∧ j = 0 <;> simp [h] }
  refine ⟨Φ, fun hpres ↦ ?_⟩
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let A : Matrix (Fin 2) (Fin 2) ℝ := (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ * B
  have hAB : Matrix.StrongMajorizedBy A B :=
    Matrix.StrongMajorizedBy.of_eq_permMatrix_mul (Equiv.swap 0 1) rfl
  have hcol := Matrix.colSum_eq_of_strongMajorizedBy (hpres A B hAB) 0
  have hA00 : A 0 0 = 0 := by
    simp [A, B, Matrix.mul_apply]
  simp [Φ, B, hA00] at hcol

/-- Separation witness on `Matrix (Fin 2) (Fin 2) ℝ`: every block component `Φ.blockComponent j i`
preserves vector majorization (`LinearMap.PreservesMajorization`), yet `Φ` fails
`LinearMap.PreservesStrongMajorization`. -/
theorem exists_blockwise_preservesMajorization_not_preservesStrongMajorization_fin2 :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
      (∀ j i : Fin 2, (Φ.blockComponent j i).PreservesMajorization) ∧
      ¬ Φ.PreservesStrongMajorization := by
  let Φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun X ↦ Matrix.of fun i j ↦
        if j = 0 then (i.val + 1 : ℝ) * (X 0 0 + X 1 0) else X i 1
      map_add' := fun X Y ↦ by
        ext i j; by_cases hj : j = 0 <;> simp [hj]; ring
      map_smul' := fun c X ↦ by
        ext i j; by_cases hj : j = 0 <;> simp [hj]; ring }
  refine ⟨Φ, fun j i ↦ ?_, fun hpres ↦ ?_⟩
  · rw [preservesMajorization_iff_ando]
    fin_cases j <;> fin_cases i
    · left
      refine ⟨![1, 2], fun x ↦ ?_⟩
      ext r
      fin_cases r <;>
        simp [Φ, blockComponent_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply]
      ring
    · left
      refine ⟨0, fun x ↦ ?_⟩
      ext r; simp [Φ, blockComponent_apply, Matrix.vecMulVec_apply]
    · left
      refine ⟨0, fun x ↦ ?_⟩
      ext r; simp [Φ, blockComponent_apply, Matrix.vecMulVec_apply]
    · right
      refine ⟨1, 0, 1, fun x ↦ ?_⟩
      ext r; simp [Φ, blockComponent_apply, Matrix.vecMulVec_apply]
  · let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let A : Matrix (Fin 2) (Fin 2) ℝ := (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ * B
    have hAB : Matrix.StrongMajorizedBy A B :=
      Matrix.StrongMajorizedBy.of_eq_permMatrix_mul (Equiv.swap 0 1) rfl
    obtain ⟨D, hD, hEq⟩ := Matrix.strongMajorizedBy_def.mp (hpres A B hAB)
    have hA00 : A 0 0 = 0 := by simp [A, B, Matrix.mul_apply]
    have hA10 : A 1 0 = 1 := by simp [A, B, Matrix.mul_apply]
    have hA01 : A 0 1 = 0 := by simp [A, B, Matrix.mul_apply]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hEq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hEq
    have hrow0 := sum_row_of_mem_doublyStochastic hD 0
    simp only [Fin.sum_univ_two] at hrow0
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, hA00, hA10, hA01, B] at h00 h01
    norm_num at h00 h01
    linarith

end MatrixWitnesses

end LinearMap
