/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Simultaneous `⋆`-Congruence, Generalized Roth's Theorem, and `⋆`-Sylvester Systems

Simultaneous `⋆`-congruence of matrix families over star semirings, the generalized Roth theorem
for arbitrary families of two-sided Sylvester equations over arbitrary fields via Miyata's
representation-homomorphism dimension argument, the De Terán–Dopico and De Terán–Dmytryshyn–Kågström
`⋆`-congruence criterion for arbitrary systems of `⋆`-Sylvester equations `A i * X + Xᴴ * B i = C i`
over fields of characteristic different from `2`, and the resulting simultaneous `⋆`-congruence
characterization of skew-Hermitian solutions to `A * X - X * B = C`.

## Main declarations

* **Simultaneous `⋆`-congruence**: `Matrix.IsStarCongruent`, `Matrix.isStarCongruent_def`,
  `Matrix.isStarCongruent_refl`, `Matrix.IsStarCongruent.symm`, `Matrix.IsStarCongruent.trans`,
  `Matrix.isStarCongruent_equivalence`, `Matrix.isStarCongruent_iff_mul_conjTranspose`,
  `Matrix.IsSimStarCongruent`, `Matrix.isSimStarCongruent_def`, `Matrix.isSimStarCongruent_refl`,
  `Matrix.IsSimStarCongruent.symm`, `Matrix.IsSimStarCongruent.trans`,
  `Matrix.isSimStarCongruent_equivalence`, `Matrix.isSimStarCongruent_iff_mul_conjTranspose`.
* **Generalized Roth theorem**: `Matrix.exists_sim_equiv_of_sylvester_two_var`,
  `Matrix.exists_sylvester_two_var_iff_exists_sim_equiv`,
  `Matrix.exists_sylvester_two_var_single_iff_exists_equiv`.
* **Systems of `⋆`-Sylvester equations and skew-Hermitian Sylvester equations**:
  `Matrix.isSimStarCongruent_fromBlocks_of_starSylvester`,
  `Matrix.exists_starSylvester_iff_isSimStarCongruent`,
  `Matrix.exists_starSylvester_iff_exists_mul_conjTranspose`,
  `Matrix.exists_starSylvester_single_iff_isStarCongruent`,
  `Matrix.exists_starSylvester_single_iff_exists_mul_conjTranspose`,
  `Matrix.exists_skewAdjoint_sylvester_iff_exists_mul_conjTranspose`,
  `Matrix.exists_skewAdjoint_sylvester_iff_exists_conjTranspose_mul`.
* **Nontrivial witnesses**: `Matrix.isStarCongruent_fin_two_witness`,
  `Matrix.isSimStarCongruent_fin_two_witness`, `Matrix.starSylvester_fin_two_witness`,
  `Matrix.skewAdjoint_sylvester_fin_two_witness`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. `⋆`-Congruence and Simultaneous `⋆`-Congruence -/

section StarCongruence

variable {n R ι : Type*} [Fintype n] [DecidableEq n] [Semiring R] [StarRing R]

/-- Two square matrices `M, N : Matrix n n R` are `⋆`-congruent if there exists an invertible
matrix `P : (Matrix n n R)ˣ` with `Pᴴ * M * P = N`. -/
def IsStarCongruent (M N : Matrix n n R) : Prop :=
  ∃ P : (Matrix n n R)ˣ, (P : Matrix n n R)ᴴ * M * (P : Matrix n n R) = N

/-- Definitional equation for `Matrix.IsStarCongruent`. -/
theorem isStarCongruent_def (M N : Matrix n n R) :
    IsStarCongruent M N =
      ∃ P : (Matrix n n R)ˣ, (P : Matrix n n R)ᴴ * M * (P : Matrix n n R) = N :=
  rfl

theorem isStarCongruent_iff (M N : Matrix n n R) :
    IsStarCongruent M N ↔
      ∃ P : (Matrix n n R)ˣ, (P : Matrix n n R)ᴴ * M * (P : Matrix n n R) = N :=
  Iff.rfl

/-- `⋆`-congruence is reflexive. -/
@[refl]
theorem isStarCongruent_refl (M : Matrix n n R) : IsStarCongruent M M :=
  ⟨1, by simp⟩

@[simp]
theorem isStarCongruent_self (M : Matrix n n R) : IsStarCongruent M M :=
  isStarCongruent_refl M

/-- `⋆`-congruence is symmetric. -/
theorem IsStarCongruent.symm {M N : Matrix n n R} (h : IsStarCongruent M N) :
    IsStarCongruent N M := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨P⁻¹, ?_⟩
  have hL : (↑P⁻¹ : Matrix n n R)ᴴ * (P : Matrix n n R)ᴴ = 1 := by
    rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
  calc
    (↑P⁻¹ : Matrix n n R)ᴴ * ((P : Matrix n n R)ᴴ * M * (P : Matrix n n R)) * ↑P⁻¹
        = ((↑P⁻¹ : Matrix n n R)ᴴ * (P : Matrix n n R)ᴴ) * M * ((P : Matrix n n R) * ↑P⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = M := by rw [hL, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

/-- `⋆`-congruence is transitive. -/
theorem IsStarCongruent.trans {M N L : Matrix n n R} (h₁ : IsStarCongruent M N)
    (h₂ : IsStarCongruent N L) : IsStarCongruent M L := by
  obtain ⟨P, rfl⟩ := h₁
  obtain ⟨Q, rfl⟩ := h₂
  refine ⟨P * Q, ?_⟩
  simp only [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc]

/-- `Matrix.IsStarCongruent` is an equivalence relation on `Matrix n n R`. -/
theorem isStarCongruent_equivalence : Equivalence (IsStarCongruent (n := n) (R := R)) :=
  ⟨isStarCongruent_refl, IsStarCongruent.symm, IsStarCongruent.trans⟩

theorem isStarCongruent_comm {M N : Matrix n n R} :
    IsStarCongruent M N ↔ IsStarCongruent N M :=
  ⟨IsStarCongruent.symm, IsStarCongruent.symm⟩

/-- `⋆`-congruence `Pᴴ * M * P = N` is equivalent to `P * M * Pᴴ = N` (replacing `P` by `Pᴴ`). -/
theorem isStarCongruent_iff_mul_conjTranspose (M N : Matrix n n R) :
    IsStarCongruent M N ↔
      ∃ P : (Matrix n n R)ˣ, (P : Matrix n n R) * M * (P : Matrix n n R)ᴴ = N := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨star P, ?_⟩
    simpa only [Units.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] using hP
  · rintro ⟨P, hP⟩
    refine ⟨star P, ?_⟩
    simpa only [Units.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] using hP

/-- Taking conjugate transposes preserves `⋆`-congruence. -/
theorem IsStarCongruent.conjTranspose {M N : Matrix n n R} (h : IsStarCongruent M N) :
    IsStarCongruent Mᴴ Nᴴ := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨P, ?_⟩
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

@[simp, grind =]
theorem isStarCongruent_conjTranspose_iff (M N : Matrix n n R) :
    IsStarCongruent Mᴴ Nᴴ ↔ IsStarCongruent M N :=
  ⟨fun h ↦ by simpa only [conjTranspose_conjTranspose] using h.conjTranspose,
    IsStarCongruent.conjTranspose⟩

@[simp, grind =]
theorem isStarCongruent_zero_iff (M : Matrix n n R) : IsStarCongruent M 0 ↔ M = 0 := by
  constructor
  · rintro ⟨P, hP⟩
    have hL : (↑P⁻¹ : Matrix n n R)ᴴ * (P : Matrix n n R)ᴴ = 1 := by
      rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
    calc
      M = ((↑P⁻¹ : Matrix n n R)ᴴ * (P : Matrix n n R)ᴴ) * M * ((P : Matrix n n R) * ↑P⁻¹) := by
          rw [hL, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
      _ = (↑P⁻¹ : Matrix n n R)ᴴ * ((P : Matrix n n R)ᴴ * M * (P : Matrix n n R)) * ↑P⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hP, Matrix.mul_zero, Matrix.zero_mul]
  · rintro rfl
    exact isStarCongruent_refl 0

@[simp, grind =]
theorem zero_isStarCongruent_iff (M : Matrix n n R) : IsStarCongruent 0 M ↔ M = 0 := by
  rw [isStarCongruent_comm, isStarCongruent_zero_iff]

/-- Two indexed families `M, N : ι → Matrix n n R` of square matrices are simultaneously
`⋆`-congruent if there exists a single invertible matrix `P : (Matrix n n R)ˣ` with
`Pᴴ * M i * P = N i` for every `i : ι`. -/
def IsSimStarCongruent (M N : ι → Matrix n n R) : Prop :=
  ∃ P : (Matrix n n R)ˣ, ∀ i : ι, (P : Matrix n n R)ᴴ * M i * (P : Matrix n n R) = N i

/-- Definitional equation for `Matrix.IsSimStarCongruent`. -/
theorem isSimStarCongruent_def (M N : ι → Matrix n n R) :
    IsSimStarCongruent M N =
      ∃ P : (Matrix n n R)ˣ, ∀ i : ι, (P : Matrix n n R)ᴴ * M i * (P : Matrix n n R) = N i :=
  rfl

theorem isSimStarCongruent_iff (M N : ι → Matrix n n R) :
    IsSimStarCongruent M N ↔
      ∃ P : (Matrix n n R)ˣ, ∀ i : ι, (P : Matrix n n R)ᴴ * M i * (P : Matrix n n R) = N i :=
  Iff.rfl

/-- Simultaneous `⋆`-congruence is reflexive. -/
@[refl]
theorem isSimStarCongruent_refl (M : ι → Matrix n n R) : IsSimStarCongruent M M :=
  ⟨1, fun _ ↦ by simp⟩

@[simp]
theorem isSimStarCongruent_self (M : ι → Matrix n n R) : IsSimStarCongruent M M :=
  isSimStarCongruent_refl M

/-- Simultaneous `⋆`-congruence is symmetric. -/
theorem IsSimStarCongruent.symm {M N : ι → Matrix n n R} (h : IsSimStarCongruent M N) :
    IsSimStarCongruent N M := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P⁻¹, fun i ↦ ?_⟩
  have hL : (↑P⁻¹ : Matrix n n R)ᴴ * (P : Matrix n n R)ᴴ = 1 := by
    rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
  calc
    (↑P⁻¹ : Matrix n n R)ᴴ * N i * ↑P⁻¹
        = (↑P⁻¹ : Matrix n n R)ᴴ * ((P : Matrix n n R)ᴴ * M i * (P : Matrix n n R)) * ↑P⁻¹ := by
          rw [hP i]
    _ = ((↑P⁻¹ : Matrix n n R)ᴴ * (P : Matrix n n R)ᴴ) * M i * ((P : Matrix n n R) * ↑P⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = M i := by rw [hL, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

/-- Simultaneous `⋆`-congruence is transitive. -/
theorem IsSimStarCongruent.trans {M N L : ι → Matrix n n R} (h₁ : IsSimStarCongruent M N)
    (h₂ : IsSimStarCongruent N L) : IsSimStarCongruent M L := by
  obtain ⟨P, hP⟩ := h₁
  obtain ⟨Q, hQ⟩ := h₂
  refine ⟨P * Q, fun i ↦ ?_⟩
  calc
    ((P * Q : (Matrix n n R)ˣ) : Matrix n n R)ᴴ * M i * ((P * Q : (Matrix n n R)ˣ) : Matrix n n R)
        = (Q : Matrix n n R)ᴴ * ((P : Matrix n n R)ᴴ * M i * (P : Matrix n n R)) *
            (Q : Matrix n n R) := by
          simp only [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc]
    _ = L i := by rw [hP i, hQ i]

/-- `Matrix.IsSimStarCongruent` is an equivalence relation on `ι → Matrix n n R`. -/
theorem isSimStarCongruent_equivalence :
    Equivalence (IsSimStarCongruent (ι := ι) (n := n) (R := R)) :=
  ⟨isSimStarCongruent_refl, IsSimStarCongruent.symm, IsSimStarCongruent.trans⟩

theorem isSimStarCongruent_comm {M N : ι → Matrix n n R} :
    IsSimStarCongruent M N ↔ IsSimStarCongruent N M :=
  ⟨IsSimStarCongruent.symm, IsSimStarCongruent.symm⟩

/-- Simultaneous `⋆`-congruence `Pᴴ * M i * P = N i` is equivalent to `P * M i * Pᴴ = N i`. -/
theorem isSimStarCongruent_iff_mul_conjTranspose (M N : ι → Matrix n n R) :
    IsSimStarCongruent M N ↔
      ∃ P : (Matrix n n R)ˣ, ∀ i : ι, (P : Matrix n n R) * M i * (P : Matrix n n R)ᴴ = N i := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨star P, fun i ↦ ?_⟩
    simpa only [Units.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] using hP i
  · rintro ⟨P, hP⟩
    refine ⟨star P, fun i ↦ ?_⟩
    simpa only [Units.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] using hP i

/-- Simultaneous `⋆`-congruence implies pointwise `⋆`-congruence at each index `i`. -/
theorem IsSimStarCongruent.apply {M N : ι → Matrix n n R} (h : IsSimStarCongruent M N) (i : ι) :
    IsStarCongruent (M i) (N i) := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P, hP i⟩

/-- Taking entrywise conjugate transposes preserves simultaneous `⋆`-congruence. -/
theorem IsSimStarCongruent.conjTranspose {M N : ι → Matrix n n R} (h : IsSimStarCongruent M N) :
    IsSimStarCongruent (fun i ↦ (M i)ᴴ) (fun i ↦ (N i)ᴴ) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P, fun i ↦ ?_⟩
  have hi := congrArg Matrix.conjTranspose (hP i)
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using hi

@[simp, grind =]
theorem isSimStarCongruent_unique_iff [Unique ι] (M N : ι → Matrix n n R) :
    IsSimStarCongruent M N ↔ IsStarCongruent (M default) (N default) := by
  constructor
  · exact fun h ↦ h.apply default
  · rintro ⟨P, hP⟩
    exact ⟨P, fun i ↦ by rwa [Unique.eq_default i]⟩

/-- Simultaneous `⋆`-congruence of a pair indexed by `Bool`. -/
theorem isSimStarCongruent_pair_iff (M₁ M₂ N₁ N₂ : Matrix n n R) :
    IsSimStarCongruent (fun b : Bool ↦ cond b M₁ M₂) (fun b : Bool ↦ cond b N₁ N₂) ↔
      ∃ P : (Matrix n n R)ˣ,
        (P : Matrix n n R)ᴴ * M₁ * (P : Matrix n n R) = N₁ ∧
        (P : Matrix n n R)ᴴ * M₂ * (P : Matrix n n R) = N₂ := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P, hP true, hP false⟩
  · rintro ⟨P, h₁, h₂⟩
    exact ⟨P, fun b ↦ by cases b <;> assumption⟩

end StarCongruence

/-! ### 2. Generalized Roth's Theorem for Arbitrary Families of Two-Sided Sylvester Equations -/

section BlockUnits

variable {R m n : Type*} [Ring R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private def lowerBlockUnit (X : Matrix n m R) : (Matrix (m ⊕ n) (m ⊕ n) R)ˣ where
  val := fromBlocks 1 0 X 1
  inv := fromBlocks 1 0 (-X) 1
  val_inv := by
    simp [fromBlocks_multiply, fromBlocks_one]
  inv_val := by
    simp [fromBlocks_multiply, fromBlocks_one]

private def upperBlockUnit (Y : Matrix m n R) : (Matrix (m ⊕ n) (m ⊕ n) R)ˣ where
  val := fromBlocks 1 Y 0 1
  inv := fromBlocks 1 (-Y) 0 1
  val_inv := by
    simp [fromBlocks_multiply, fromBlocks_one]
  inv_val := by
    simp [fromBlocks_multiply, fromBlocks_one]

/-- Forward direction of the generalized Roth theorem over an arbitrary ring `R`: any common
solution `(X, Y)` to `U i * X + Y * V i = W i` yields a simultaneous block equivalence between
`fromBlocks (W i) (U i) (V i) 0` and `fromBlocks 0 (U i) (V i) 0`. -/
theorem exists_sim_equiv_of_sylvester_two_var {ι : Type*}
    {U : ι → Matrix m n R} {V : ι → Matrix n m R} {W : ι → Matrix m m R}
    (h : ∃ (X : Matrix n m R) (Y : Matrix m n R), ∀ i : ι, U i * X + Y * V i = W i) :
    ∃ (Q P : (Matrix (m ⊕ n) (m ⊕ n) R)ˣ),
      ∀ i : ι, (Q : Matrix _ _ R) * fromBlocks (W i) (U i) (V i) 0 * (P : Matrix _ _ R) =
        fromBlocks 0 (U i) (V i) 0 := by
  obtain ⟨X, Y, hXY⟩ := h
  refine ⟨upperBlockUnit (-Y), lowerBlockUnit (-X), fun i ↦ ?_⟩
  change fromBlocks 1 (-Y) 0 1 * fromBlocks (W i) (U i) (V i) 0 * fromBlocks 1 0 (-X) 1 =
    fromBlocks 0 (U i) (V i) 0
  have hsub : W i + -(Y * V i) + -(U i * X) = 0 := by
    rw [← hXY i]
    abel
  simp [fromBlocks_multiply, hsub]

end BlockUnits

section QuiverHomHelpers

variable {K ι m n : Type*} [Field K] [Fintype m] [Fintype n]

/-- The `K`-vector space of morphisms between two representations `(E₁, F₁, R₁)` and
`(E₂, F₂, R₂)` of the `ι`-Kronecker quiver. -/
private def repHom {E₁ F₁ E₂ F₂ : Type*}
    [AddCommGroup E₁] [Module K E₁] [AddCommGroup F₁] [Module K F₁]
    [AddCommGroup E₂] [Module K E₂] [AddCommGroup F₂] [Module K F₂]
    (R₁ : ι → E₁ →ₗ[K] F₁) (R₂ : ι → E₂ →ₗ[K] F₂) :
    Submodule K ((E₁ →ₗ[K] E₂) × (F₁ →ₗ[K] F₂)) where
  carrier := {f | ∀ i : ι, f.2.comp (R₁ i) = (R₂ i).comp f.1}
  zero_mem' := fun _ ↦ by simp
  add_mem' := fun {f g} hf hg i ↦ by
    simp only [Prod.snd_add, Prod.fst_add, LinearMap.add_comp, LinearMap.comp_add, hf i, hg i]
  smul_mem' := fun c {f} hf i ↦ by
    simp only [Prod.smul_snd, Prod.smul_fst, LinearMap.smul_comp, LinearMap.comp_smul, hf i]

private def sumInlProj : ((m ⊕ n) → K) →ₗ[K] (m → K) where
  toFun v := v ∘ Sum.inl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def sumInrProj : ((m ⊕ n) → K) →ₗ[K] (n → K) where
  toFun v := v ∘ Sum.inr
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def sumInlEmb : (m → K) →ₗ[K] ((m ⊕ n) → K) where
  toFun v := Sum.elim v 0
  map_add' v w := by ext x; cases x <;> simp
  map_smul' c v := by ext x; cases x <;> simp

private def sumInrEmb : (n → K) →ₗ[K] ((m ⊕ n) → K) where
  toFun v := Sum.elim 0 v
  map_add' v w := by ext x; cases x <;> simp
  map_smul' c v := by ext x; cases x <;> simp

private lemma fromBlocks_mulVec_inl (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (v : (m ⊕ n) → K) :
    (fromBlocks A B C D).mulVec v ∘ Sum.inl =
      A.mulVec (v ∘ Sum.inl) + B.mulVec (v ∘ Sum.inr) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma fromBlocks_mulVec_inr (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (v : (m ⊕ n) → K) :
    (fromBlocks A B C D).mulVec v ∘ Sum.inr =
      C.mulVec (v ∘ Sum.inl) + D.mulVec (v ∘ Sum.inr) := by
  ext j
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private def repHomSplitZero
    (U : ι → Matrix m n K) (V : ι → Matrix n m K) :
    repHom (fun i ↦ (V i).mulVecLin) (fun i ↦ (fromBlocks 0 (U i) (V i) 0).mulVecLin) ≃ₗ[K]
      repHom (fun i ↦ (V i).mulVecLin) (fun i ↦ (U i).mulVecLin) ×
      repHom (fun i ↦ (V i).mulVecLin) (fun i ↦ (V i).mulVecLin) where
  toFun f :=
    (⟨((sumInrProj (K := K) (m := m) (n := n)).comp f.1.1,
        (sumInlProj (K := K) (m := m) (n := n)).comp f.1.2), fun i ↦ by
        apply LinearMap.ext; intro x; ext k
        have h := congrFun (congrArg (fun g ↦ g x) (f.2 i)) (Sum.inl k)
        have hmul := congrFun (fromBlocks_mulVec_inl 0 (U i) (V i) 0 (f.1.1 x)) k
        simpa [sumInlProj, sumInrProj] using h.trans hmul⟩,
     ⟨((sumInlProj (K := K) (m := m) (n := n)).comp f.1.1,
        (sumInrProj (K := K) (m := m) (n := n)).comp f.1.2), fun i ↦ by
        apply LinearMap.ext; intro x; ext k
        have h := congrFun (congrArg (fun g ↦ g x) (f.2 i)) (Sum.inr k)
        have hmul := congrFun (fromBlocks_mulVec_inr 0 (U i) (V i) 0 (f.1.1 x)) k
        simpa [sumInlProj, sumInrProj] using h.trans hmul⟩)
  invFun p :=
    ⟨((sumInlEmb (K := K) (m := m) (n := n)).comp p.2.1.1 +
        (sumInrEmb (K := K) (m := m) (n := n)).comp p.1.1.1,
      (sumInlEmb (K := K) (m := m) (n := n)).comp p.1.1.2 +
        (sumInrEmb (K := K) (m := m) (n := n)).comp p.2.1.2), fun i ↦ by
      apply LinearMap.ext; intro x; ext k
      cases k with
      | inl j =>
        have h1 := congrFun (congrArg (fun g ↦ g x) (p.1.2 i)) j
        have hmul := congrFun (fromBlocks_mulVec_inl 0 (U i) (V i) 0
          ((sumInlEmb (K := K) (m := m) (n := n)) (p.2.1.1 x) +
            (sumInrEmb (K := K) (m := m) (n := n)) (p.1.1.1 x))) j
        have hcomp : ((sumInlEmb (K := K) (m := m) (n := n)) (p.2.1.1 x) +
            (sumInrEmb (K := K) (m := m) (n := n)) (p.1.1.1 x)) ∘ Sum.inr =
            p.1.1.1 x := by ext r; simp [sumInlEmb, sumInrEmb]
        rw [hcomp, Matrix.zero_mulVec, zero_add] at hmul
        simpa [sumInlEmb, sumInrEmb] using h1.trans hmul.symm
      | inr j =>
        have h2 := congrFun (congrArg (fun g ↦ g x) (p.2.2 i)) j
        have hmul := congrFun (fromBlocks_mulVec_inr 0 (U i) (V i) 0
          ((sumInlEmb (K := K) (m := m) (n := n)) (p.2.1.1 x) +
            (sumInrEmb (K := K) (m := m) (n := n)) (p.1.1.1 x))) j
        have hcomp : ((sumInlEmb (K := K) (m := m) (n := n)) (p.2.1.1 x) +
            (sumInrEmb (K := K) (m := m) (n := n)) (p.1.1.1 x)) ∘ Sum.inl =
            p.2.1.1 x := by ext r; simp [sumInlEmb, sumInrEmb]
        rw [hcomp, Matrix.zero_mulVec, add_zero] at hmul
        simpa [sumInlEmb, sumInrEmb] using h2.trans hmul.symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext <| Prod.ext
    (by apply LinearMap.ext; intro x; ext k
        cases k <;> simp [sumInlEmb, sumInrEmb, sumInlProj, sumInrProj])
    (by apply LinearMap.ext; intro x; ext k
        cases k <;> simp [sumInlEmb, sumInrEmb, sumInlProj, sumInrProj])
  right_inv p := Prod.ext
    (Subtype.ext <| Prod.ext
      (by apply LinearMap.ext; intro x; ext k; simp [sumInlEmb, sumInrEmb, sumInrProj])
      (by apply LinearMap.ext; intro x; ext k; simp [sumInlEmb, sumInrEmb, sumInlProj]))
    (Subtype.ext <| Prod.ext
      (by apply LinearMap.ext; intro x; ext k; simp [sumInlEmb, sumInrEmb, sumInlProj])
      (by apply LinearMap.ext; intro x; ext k; simp [sumInlEmb, sumInrEmb, sumInrProj]))

private def repHomIncl
    (U : ι → Matrix m n K) (V : ι → Matrix n m K) (W : ι → Matrix m m K) :
    repHom (fun i ↦ (V i).mulVecLin) (fun i ↦ (U i).mulVecLin) →ₗ[K]
      repHom (fun i ↦ (V i).mulVecLin) (fun i ↦ (fromBlocks (W i) (U i) (V i) 0).mulVecLin) where
  toFun f :=
    ⟨((sumInrEmb (K := K) (m := m) (n := n)).comp f.1.1,
      (sumInlEmb (K := K) (m := m) (n := n)).comp f.1.2), fun i ↦ by
      apply LinearMap.ext; intro x; ext k
      cases k with
      | inl j =>
        have h1 := congrFun (congrArg (fun g ↦ g x) (f.2 i)) j
        have hmul := congrFun (fromBlocks_mulVec_inl (W i) (U i) (V i) 0
          ((sumInrEmb (K := K) (m := m) (n := n)) (f.1.1 x))) j
        have h0 : ((sumInrEmb (K := K) (m := m) (n := n)) (f.1.1 x)) ∘ Sum.inl = 0 := rfl
        have h2 : ((sumInrEmb (K := K) (m := m) (n := n)) (f.1.1 x)) ∘ Sum.inr = f.1.1 x := rfl
        rw [h0, h2, Matrix.mulVec_zero, zero_add] at hmul
        simpa [sumInlEmb] using h1.trans hmul.symm
      | inr j =>
        have hmul := congrFun (fromBlocks_mulVec_inr (W i) (U i) (V i) 0
          ((sumInrEmb (K := K) (m := m) (n := n)) (f.1.1 x))) j
        have h0 : ((sumInrEmb (K := K) (m := m) (n := n)) (f.1.1 x)) ∘ Sum.inl = 0 := rfl
        rw [h0, Matrix.mulVec_zero, Matrix.zero_mulVec, add_zero] at hmul
        simpa [sumInlEmb] using hmul.symm⟩
  map_add' _ _ := Subtype.ext <| Prod.ext (LinearMap.comp_add _ _ _) (LinearMap.comp_add _ _ _)
  map_smul' _ _ := Subtype.ext <| Prod.ext (LinearMap.comp_smul _ _ _) (LinearMap.comp_smul _ _ _)

private def repHomProj
    (U : ι → Matrix m n K) (V : ι → Matrix n m K) (W : ι → Matrix m m K) :
    repHom (fun i ↦ (V i).mulVecLin) (fun i ↦ (fromBlocks (W i) (U i) (V i) 0).mulVecLin) →ₗ[K]
      repHom (fun i ↦ (V i).mulVecLin) (fun i ↦ (V i).mulVecLin) where
  toFun f :=
    ⟨((sumInlProj (K := K) (m := m) (n := n)).comp f.1.1,
      (sumInrProj (K := K) (m := m) (n := n)).comp f.1.2), fun i ↦ by
      apply LinearMap.ext; intro x; ext k
      have h := congrFun (congrArg (fun g ↦ g x) (f.2 i)) (Sum.inr k)
      have hmul := congrFun (fromBlocks_mulVec_inr (W i) (U i) (V i) 0 (f.1.1 x)) k
      simpa [sumInlProj, sumInrProj] using h.trans hmul⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma repHomIncl_injective
    (U : ι → Matrix m n K) (V : ι → Matrix n m K) (W : ι → Matrix m m K) :
    Function.Injective (repHomIncl U V W) := by
  intro f g hfg
  apply Subtype.ext
  apply Prod.ext
  · apply LinearMap.ext; intro x; ext k
    have h := congrFun (congrArg (fun p ↦ p.1.1 x) hfg) (Sum.inr k)
    simpa [repHomIncl, sumInrEmb] using h
  · apply LinearMap.ext; intro x; ext k
    have h := congrFun (congrArg (fun p ↦ p.1.2 x) hfg) (Sum.inl k)
    simpa [repHomIncl, sumInlEmb] using h

private lemma range_repHomIncl_eq_ker_repHomProj
    (U : ι → Matrix m n K) (V : ι → Matrix n m K) (W : ι → Matrix m m K) :
    LinearMap.range (repHomIncl U V W) = LinearMap.ker (repHomProj U V W) := by
  ext f
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨g, rfl⟩
    apply Subtype.ext
    apply Prod.ext
    · apply LinearMap.ext; intro x; ext k; simp [repHomProj, repHomIncl, sumInlProj, sumInrEmb]
    · apply LinearMap.ext; intro x; ext k; simp [repHomProj, repHomIncl, sumInrProj, sumInlEmb]
  · intro hf
    have hf1 : ∀ x k, f.1.1 x (Sum.inl k) = 0 := fun x k ↦
      congrFun (congrArg (fun p ↦ p.1.1 x) hf) k
    have hf2 : ∀ x k, f.1.2 x (Sum.inr k) = 0 := fun x k ↦
      congrFun (congrArg (fun p ↦ p.1.2 x) hf) k
    refine ⟨⟨((sumInrProj (K := K) (m := m) (n := n)).comp f.1.1,
      (sumInlProj (K := K) (m := m) (n := n)).comp f.1.2), fun i ↦ ?_⟩, ?_⟩
    · apply LinearMap.ext; intro x; ext k
      have h := congrFun (congrArg (fun g ↦ g x) (f.2 i)) (Sum.inl k)
      have hmul := congrFun (fromBlocks_mulVec_inl (W i) (U i) (V i) 0 (f.1.1 x)) k
      have h0 : f.1.1 x ∘ Sum.inl = 0 := funext (hf1 x)
      rw [h0, Matrix.mulVec_zero, zero_add] at hmul
      simpa [sumInlProj, sumInrProj] using h.trans hmul
    · apply Subtype.ext
      apply Prod.ext
      · apply LinearMap.ext; intro x; ext k
        cases k with
        | inl j => simp [repHomIncl, sumInrEmb, hf1 x j]
        | inr j => simp [repHomIncl, sumInrEmb, sumInrProj]
      · apply LinearMap.ext; intro x; ext k
        cases k with
        | inl j => simp [repHomIncl, sumInlEmb, sumInlProj]
        | inr j => simp [repHomIncl, sumInlEmb, hf2 x j]

end QuiverHomHelpers

section GeneralizedRoth

variable {K ι m n : Type*} [Field K] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private def repHomEquivOfSimEquiv
    (R₁ : ι → (m → K) →ₗ[K] (n → K))
    (M N : ι → Matrix (m ⊕ n) (m ⊕ n) K)
    (Q P : (Matrix (m ⊕ n) (m ⊕ n) K)ˣ)
    (hQP : ∀ i : ι, (Q : Matrix _ _ K) * M i * (P : Matrix _ _ K) = N i) :
    repHom R₁ (fun i ↦ (M i).mulVecLin) ≃ₗ[K] repHom R₁ (fun i ↦ (N i).mulVecLin) := by
  have hQMP : ∀ i : ι, Q.val * M i = N i * (P⁻¹).val := fun i ↦ by
    rw [← hQP i, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hQinvN : ∀ i : ι, (Q⁻¹).val * N i = M i * P.val := fun i ↦ by
    rw [← hQP i, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  refine
    { toFun := fun f ↦
        ⟨((P⁻¹).val.mulVecLin.comp f.1.1, Q.val.mulVecLin.comp f.1.2),
          fun i ↦ by
            apply LinearMap.ext; intro x
            have hi : f.1.2 ((R₁ i) x) = (M i).mulVec (f.1.1 x) :=
              congrArg (fun g ↦ g x) (f.2 i)
            change Q.val.mulVec (f.1.2 ((R₁ i) x)) =
              (N i).mulVec ((P⁻¹).val.mulVec (f.1.1 x))
            rw [hi, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQMP i]⟩
      invFun := fun g ↦
        ⟨(P.val.mulVecLin.comp g.1.1, (Q⁻¹).val.mulVecLin.comp g.1.2),
          fun i ↦ by
            apply LinearMap.ext; intro x
            have hi : g.1.2 ((R₁ i) x) = (N i).mulVec (g.1.1 x) :=
              congrArg (fun h ↦ h x) (g.2 i)
            change (Q⁻¹).val.mulVec (g.1.2 ((R₁ i) x)) =
              (M i).mulVec (P.val.mulVec (g.1.1 x))
            rw [hi, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQinvN i]⟩
      map_add' := fun f g ↦ by
        apply Subtype.ext; apply Prod.ext
        · apply LinearMap.ext; intro x
          exact map_add (P⁻¹).val.mulVecLin (f.1.1 x) (g.1.1 x)
        · apply LinearMap.ext; intro x
          exact map_add Q.val.mulVecLin (f.1.2 x) (g.1.2 x)
      map_smul' := fun c f ↦ by
        apply Subtype.ext; apply Prod.ext
        · apply LinearMap.ext; intro x
          exact map_smul (P⁻¹).val.mulVecLin c (f.1.1 x)
        · apply LinearMap.ext; intro x
          exact map_smul Q.val.mulVecLin c (f.1.2 x)
      left_inv := fun f ↦ by
        apply Subtype.ext; apply Prod.ext
        · apply LinearMap.ext; intro x
          change P.val.mulVec ((P⁻¹).val.mulVec (f.1.1 x)) = f.1.1 x
          rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
        · apply LinearMap.ext; intro x
          change (Q⁻¹).val.mulVec (Q.val.mulVec (f.1.2 x)) = f.1.2 x
          rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      right_inv := fun g ↦ by
        apply Subtype.ext; apply Prod.ext
        · apply LinearMap.ext; intro x
          change (P⁻¹).val.mulVec (P.val.mulVec (g.1.1 x)) = g.1.1 x
          rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
        · apply LinearMap.ext; intro x
          change Q.val.mulVec ((Q⁻¹).val.mulVec (g.1.2 x)) = g.1.2 x
          rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] }

/-- **Generalized Roth theorem for arbitrary families of two-sided Sylvester equations.**
Over any field `K` and any index type `ι`, the family of matrix equations
`U i * X + Y * V i = W i` has a common solution `(X, Y)` if and only if the block matrices
`fromBlocks (W i) (U i) (V i) 0` and `fromBlocks 0 (U i) (V i) 0` are simultaneously equivalent. -/
theorem exists_sylvester_two_var_iff_exists_sim_equiv
    (U : ι → Matrix m n K) (V : ι → Matrix n m K) (W : ι → Matrix m m K) :
    (∃ (X : Matrix n m K) (Y : Matrix m n K), ∀ i : ι, U i * X + Y * V i = W i) ↔
      ∃ (Q P : (Matrix (m ⊕ n) (m ⊕ n) K)ˣ),
        ∀ i : ι, (Q : Matrix _ _ K) * fromBlocks (W i) (U i) (V i) 0 * (P : Matrix _ _ K) =
          fromBlocks 0 (U i) (V i) 0 := by
  refine ⟨exists_sim_equiv_of_sylvester_two_var, ?_⟩
  rintro ⟨Q, P, hQP⟩
  let eEquiv := repHomEquivOfSimEquiv (fun i ↦ (V i).mulVecLin)
    (fun i ↦ fromBlocks (W i) (U i) (V i) 0) (fun i ↦ fromBlocks 0 (U i) (V i) 0) Q P hQP
  let eSplit := repHomSplitZero U V
  have hfinB :
      Module.finrank K
          (repHom (fun i ↦ (V i).mulVecLin) (fun i ↦ (fromBlocks (W i) (U i) (V i) 0).mulVecLin)) =
        Module.finrank K (repHom (fun i ↦ (V i).mulVecLin) (fun i ↦ (U i).mulVecLin)) +
        Module.finrank K (repHom (fun i ↦ (V i).mulVecLin) (fun i ↦ (V i).mulVecLin)) := by
    rw [(eEquiv.trans eSplit).finrank_eq, Module.finrank_prod]
  have hker :
      Module.finrank K (LinearMap.ker (repHomProj U V W)) =
        Module.finrank K (repHom (fun i ↦ (V i).mulVecLin) (fun i ↦ (U i).mulVecLin)) := by
    rw [← range_repHomIncl_eq_ker_repHomProj U V W,
      LinearMap.finrank_range_of_inj (repHomIncl_injective U V W)]
  have hrn := LinearMap.finrank_range_add_finrank_ker (repHomProj U V W)
  have hrange_fin :
      Module.finrank K (LinearMap.range (repHomProj U V W)) =
        Module.finrank K (repHom (fun i ↦ (V i).mulVecLin) (fun i ↦ (V i).mulVecLin)) := by
    omega
  have hrange_top : LinearMap.range (repHomProj U V W) = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrange_fin
  let idHom : repHom (fun i ↦ (V i).mulVecLin) (fun i ↦ (V i).mulVecLin) :=
    ⟨(LinearMap.id, LinearMap.id), fun _ ↦ rfl⟩
  have hid_mem : idHom ∈ LinearMap.range (repHomProj U V W) := by
    rw [hrange_top]
    trivial
  obtain ⟨s, hs⟩ := hid_mem
  have hs1 : ∀ x k, s.1.1 x (Sum.inl k) = x k := fun x k ↦
    congrFun (congrArg (fun p ↦ p.1.1 x) hs) k
  let X₀ : Matrix n m K :=
    LinearMap.toMatrix' ((sumInrProj (K := K) (m := m) (n := n)).comp s.1.1)
  let Y₀ : Matrix m n K :=
    LinearMap.toMatrix' ((sumInlProj (K := K) (m := m) (n := n)).comp s.1.2)
  refine ⟨-X₀, Y₀, fun i ↦ ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext; intro x; ext j
  have hcomm := congrFun (congrArg (fun g ↦ g x) (s.2 i)) (Sum.inl j)
  have hmul := congrFun (fromBlocks_mulVec_inl (W i) (U i) (V i) 0 (s.1.1 x)) j
  have hinl : s.1.1 x ∘ Sum.inl = x := funext (hs1 x)
  have hinr : s.1.1 x ∘ Sum.inr = X₀.mulVec x := by
    have := Matrix.toLin'_toMatrix' ((sumInrProj (K := K) (m := m) (n := n)).comp s.1.1)
    exact (congrArg (fun f ↦ f x) this).symm
  have hY : s.1.2 ((V i).mulVec x) (Sum.inl j) = (Y₀ * V i).mulVec x j := by
    have hmat := Matrix.toLin'_toMatrix' ((sumInlProj (K := K) (m := m) (n := n)).comp s.1.2)
    have h1 : Y₀.mulVec ((V i).mulVec x) j = s.1.2 ((V i).mulVec x) (Sum.inl j) :=
      congrFun (congrArg (fun f ↦ f ((V i).mulVec x)) hmat) j
    rw [← h1, Matrix.mulVec_mulVec]
  rw [hinl, hinr] at hmul
  have hmain : (Y₀ * V i).mulVec x j = (W i).mulVec x j + (U i * X₀).mulVec x j := by
    have := hcomm.trans hmul
    simpa [hY, Matrix.mulVec_mulVec] using this
  change (U i * (-X₀) + Y₀ * V i).mulVec x j = (W i).mulVec x j
  simp only [Matrix.add_mulVec, Pi.add_apply, Matrix.mul_neg, Matrix.neg_mulVec, Pi.neg_apply,
    hmain]
  ring

/-- Single-equation specialization of the generalized Roth theorem over any field `K`:
`U * X + Y * V = W` has a solution `(X, Y)` if and only if `fromBlocks W U V 0` and
`fromBlocks 0 U V 0` are equivalent. -/
theorem exists_sylvester_two_var_single_iff_exists_equiv
    (U : Matrix m n K) (V : Matrix n m K) (W : Matrix m m K) :
    (∃ (X : Matrix n m K) (Y : Matrix m n K), U * X + Y * V = W) ↔
      ∃ (Q P : (Matrix (m ⊕ n) (m ⊕ n) K)ˣ),
        (Q : Matrix _ _ K) * fromBlocks W U V 0 * (P : Matrix _ _ K) = fromBlocks 0 U V 0 := by
  simpa using exists_sylvester_two_var_iff_exists_sim_equiv (ι := Unit)
    (fun _ ↦ U) (fun _ ↦ V) (fun _ ↦ W)

end GeneralizedRoth

/-! ### 3. Systems of `⋆`-Sylvester Equations and Skew-Hermitian Sylvester Equations -/

section StarSylvesterRing

variable {R ι m n : Type*} [Ring R] [StarRing R]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Forward direction of the `⋆`-Sylvester theorem over any star ring `R`: any common solution `X`
to `A i * X + Xᴴ * B i = C i` gives a simultaneous `⋆`-congruence between
`fromBlocks (C i) (A i) (B i) 0` and `fromBlocks 0 (A i) (B i) 0`. -/
theorem isSimStarCongruent_fromBlocks_of_starSylvester
    {A : ι → Matrix m n R} {B : ι → Matrix n m R} {C : ι → Matrix m m R}
    (h : ∃ X : Matrix n m R, ∀ i : ι, A i * X + Xᴴ * B i = C i) :
    IsSimStarCongruent (fun i ↦ fromBlocks (C i) (A i) (B i) 0)
      (fun i ↦ fromBlocks 0 (A i) (B i) 0) := by
  obtain ⟨X, hX⟩ := h
  refine ⟨lowerBlockUnit (-X), fun i ↦ ?_⟩
  change (fromBlocks 1 0 (-X) 1)ᴴ * fromBlocks (C i) (A i) (B i) 0 * fromBlocks 1 0 (-X) 1 =
    fromBlocks 0 (A i) (B i) 0
  have hsub : C i + -(Xᴴ * B i) + -(A i * X) = 0 := by
    rw [← hX i]
    abel
  simp [fromBlocks_conjTranspose, fromBlocks_multiply, hsub]

end StarSylvesterRing

section StarSylvesterField

variable {K ι m n : Type*} [Field K] [StarRing K]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma star_inv_two_eq (h2 : (2 : K) ≠ 0) : star ((2 : K)⁻¹) = (2 : K)⁻¹ := by
  have hstar2 : star (2 : K) = (2 : K) := by
    rw [show (2 : K) = 1 + 1 by norm_num, star_add, star_one]
  have hmul : star ((2 : K)⁻¹) * star (2 : K) = 1 := by
    rw [← star_mul, mul_inv_cancel₀ h2, star_one]
  rw [hstar2] at hmul
  exact mul_right_cancel₀ h2 (hmul.trans (inv_mul_cancel₀ h2).symm)

/-- **De Terán–Dopico / De Terán–Dmytryshyn–Kågström theorem for systems of `⋆`-Sylvester
equations.** Over any field `K` with a star-ring involution and `(2 : K) ≠ 0`, an arbitrary family
of `⋆`-Sylvester equations `A i * X + Xᴴ * B i = C i` has a common solution `X` if and only if
the block matrices `fromBlocks (C i) (A i) (B i) 0` and `fromBlocks 0 (A i) (B i) 0` are
simultaneously `⋆`-congruent. -/
theorem exists_starSylvester_iff_isSimStarCongruent
    (h2 : (2 : K) ≠ 0)
    (A : ι → Matrix m n K) (B : ι → Matrix n m K) (C : ι → Matrix m m K) :
    (∃ X : Matrix n m K, ∀ i : ι, A i * X + Xᴴ * B i = C i) ↔
      IsSimStarCongruent (fun i ↦ fromBlocks (C i) (A i) (B i) 0)
        (fun i ↦ fromBlocks 0 (A i) (B i) 0) := by
  refine ⟨isSimStarCongruent_fromBlocks_of_starSylvester, ?_⟩
  rintro ⟨P, hP⟩
  have hPconj : ∀ i : ι,
      (P : Matrix _ _ K)ᴴ * fromBlocks (C i)ᴴ (B i)ᴴ (A i)ᴴ 0 * (P : Matrix _ _ K) =
        fromBlocks 0 (B i)ᴴ (A i)ᴴ 0 := fun i ↦ by
    have hi := congrArg Matrix.conjTranspose (hP i)
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, fromBlocks_conjTranspose,
      conjTranspose_zero, Matrix.mul_assoc] using hi
  let U : ι ⊕ ι → Matrix m n K := Sum.elim A (fun i ↦ (B i)ᴴ)
  let V : ι ⊕ ι → Matrix n m K := Sum.elim B (fun i ↦ (A i)ᴴ)
  let W : ι ⊕ ι → Matrix m m K := Sum.elim C (fun i ↦ (C i)ᴴ)
  have hsim : ∃ (Q R : (Matrix (m ⊕ n) (m ⊕ n) K)ˣ),
      ∀ j : ι ⊕ ι, (Q : Matrix _ _ K) * fromBlocks (W j) (U j) (V j) 0 * (R : Matrix _ _ K) =
        fromBlocks 0 (U j) (V j) 0 := by
    refine ⟨star P, P, fun j ↦ ?_⟩
    cases j with
    | inl i => simpa [U, V, W, Units.coe_star, star_eq_conjTranspose] using hP i
    | inr i => simpa [U, V, W, Units.coe_star, star_eq_conjTranspose] using hPconj i
  obtain ⟨X, Y, hXY⟩ := (exists_sylvester_two_var_iff_exists_sim_equiv U V W).mpr hsim
  refine ⟨(2 : K)⁻¹ • (X + Yᴴ), fun i ↦ ?_⟩
  have h1 : A i * X + Y * B i = C i := hXY (Sum.inl i)
  have h2eq : (B i)ᴴ * X + Y * (A i)ᴴ = (C i)ᴴ := hXY (Sum.inr i)
  have h2conj : Xᴴ * B i + A i * Yᴴ = C i := by
    have hc := congrArg Matrix.conjTranspose h2eq
    simpa only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose] using hc
  have hZ : ((2 : K)⁻¹ • (X + Yᴴ))ᴴ = (2 : K)⁻¹ • (Xᴴ + Y) := by
    rw [conjTranspose_smul, star_inv_two_eq h2, conjTranspose_add, conjTranspose_conjTranspose]
  rw [hZ, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_add, Matrix.add_mul]
  have hsum : A i * X + A i * Yᴴ + (Xᴴ * B i + Y * B i) = (2 : K) • C i := by
    calc
      A i * X + A i * Yᴴ + (Xᴴ * B i + Y * B i)
          = (A i * X + Y * B i) + (Xᴴ * B i + A i * Yᴴ) := by abel
      _ = C i + C i := by rw [h1, h2conj]
      _ = (2 : K) • C i := by rw [two_smul]
  rw [hsum, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Right-adjoint form of `Matrix.exists_starSylvester_iff_isSimStarCongruent`, using
`P * M i * Pᴴ = N i`. -/
theorem exists_starSylvester_iff_exists_mul_conjTranspose
    (h2 : (2 : K) ≠ 0)
    (A : ι → Matrix m n K) (B : ι → Matrix n m K) (C : ι → Matrix m m K) :
    (∃ X : Matrix n m K, ∀ i : ι, A i * X + Xᴴ * B i = C i) ↔
      ∃ P : (Matrix (m ⊕ n) (m ⊕ n) K)ˣ,
        ∀ i : ι, (P : Matrix _ _ K) * fromBlocks (C i) (A i) (B i) 0 * (P : Matrix _ _ K)ᴴ =
          fromBlocks 0 (A i) (B i) 0 := by
  rw [exists_starSylvester_iff_isSimStarCongruent h2, isSimStarCongruent_iff_mul_conjTranspose]

/-- **De Terán–Dopico theorem for a single `⋆`-Sylvester equation.** Over any field `K` with a
star-ring involution and `(2 : K) ≠ 0`, `A * X + Xᴴ * B = C` has a solution `X` if and only if
`fromBlocks C A B 0` and `fromBlocks 0 A B 0` are `⋆`-congruent. -/
theorem exists_starSylvester_single_iff_isStarCongruent
    (h2 : (2 : K) ≠ 0)
    (A : Matrix m n K) (B : Matrix n m K) (C : Matrix m m K) :
    (∃ X : Matrix n m K, A * X + Xᴴ * B = C) ↔
      IsStarCongruent (fromBlocks C A B 0) (fromBlocks 0 A B 0) := by
  simpa using exists_starSylvester_iff_isSimStarCongruent (ι := Unit) h2
    (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ C)

/-- Right-adjoint form of `Matrix.exists_starSylvester_single_iff_isStarCongruent`. -/
theorem exists_starSylvester_single_iff_exists_mul_conjTranspose
    (h2 : (2 : K) ≠ 0)
    (A : Matrix m n K) (B : Matrix n m K) (C : Matrix m m K) :
    (∃ X : Matrix n m K, A * X + Xᴴ * B = C) ↔
      ∃ P : (Matrix (m ⊕ n) (m ⊕ n) K)ˣ,
        (P : Matrix _ _ K) * fromBlocks C A B 0 * (P : Matrix _ _ K)ᴴ = fromBlocks 0 A B 0 := by
  rw [exists_starSylvester_single_iff_isStarCongruent h2, isStarCongruent_iff_mul_conjTranspose]

/-- **Simultaneous `⋆`-congruence characterization of skew-Hermitian Sylvester solutions**
(`Pᴴ * M * P` form). Over any star field `K` with `(2 : K) ≠ 0`, `A * X - X * B = C` has a
skew-Hermitian solution `X ∈ skewAdjoint (Matrix n n K)` if and only if there exists an invertible
matrix `P` simultaneously transforming `fromBlocks C A B 0 ↦ fromBlocks 0 A B 0` and preserving
`fromBlocks 0 1 1 0` under `Pᴴ * _ * P`. -/
theorem exists_skewAdjoint_sylvester_iff_exists_conjTranspose_mul
    (h2 : (2 : K) ≠ 0)
    (A B C : Matrix n n K) :
    (∃ X ∈ skewAdjoint (Matrix n n K), A * X - X * B = C) ↔
      ∃ P : (Matrix (n ⊕ n) (n ⊕ n) K)ˣ,
        (P : Matrix (n ⊕ n) (n ⊕ n) K)ᴴ * fromBlocks C A B 0 *
            (P : Matrix (n ⊕ n) (n ⊕ n) K) = fromBlocks 0 A B 0 ∧
        (P : Matrix (n ⊕ n) (n ⊕ n) K)ᴴ *
            fromBlocks (0 : Matrix n n K) 1 1 (0 : Matrix n n K) *
            (P : Matrix (n ⊕ n) (n ⊕ n) K) =
          fromBlocks (0 : Matrix n n K) 1 1 (0 : Matrix n n K) := by
  have hsys :
      (∃ X ∈ skewAdjoint (Matrix n n K), A * X - X * B = C) ↔
        ∃ X : Matrix n n K,
          ∀ b : Bool, cond b A 1 * X + Xᴴ * cond b B 1 = cond b C 0 := by
    constructor
    · rintro ⟨X, hXskew, hXsylv⟩
      have hXstar : Xᴴ = -X := by
        simpa [skewAdjoint.mem_iff, star_eq_conjTranspose] using hXskew
      refine ⟨X, fun b ↦ ?_⟩
      cases b with
      | true =>
        simpa [hXstar, sub_eq_add_neg, Matrix.neg_mul] using hXsylv
      | false =>
        simp [hXstar]
    · rintro ⟨X, hX⟩
      have h1 : A * X + Xᴴ * B = C := hX true
      have h0 : (1 : Matrix n n K) * X + Xᴴ * 1 = 0 := hX false
      have hXstar : Xᴴ = -X := by
        rw [Matrix.one_mul, Matrix.mul_one] at h0
        exact eq_neg_of_add_eq_zero_right h0
      refine ⟨X, ?_, ?_⟩
      · simpa [skewAdjoint.mem_iff, star_eq_conjTranspose] using hXstar
      · simpa [hXstar, sub_eq_add_neg, Matrix.neg_mul] using h1
  rw [hsys, exists_starSylvester_iff_isSimStarCongruent h2]
  let J₀ : Matrix (n ⊕ n) (n ⊕ n) K :=
    fromBlocks (0 : Matrix n n K) 1 1 (0 : Matrix n n K)
  have hcong :
      IsSimStarCongruent
          (fun b : Bool ↦ fromBlocks (cond b C 0) (cond b A 1) (cond b B 1) 0)
          (fun b : Bool ↦ fromBlocks 0 (cond b A 1) (cond b B 1) 0) ↔
        IsSimStarCongruent
          (fun b : Bool ↦ cond b (fromBlocks C A B 0) J₀)
          (fun b : Bool ↦ cond b (fromBlocks 0 A B 0) J₀) := by
    have hL : (fun b : Bool ↦ fromBlocks (cond b C 0) (cond b A 1) (cond b B 1) 0) =
        (fun b : Bool ↦ cond b (fromBlocks C A B 0) J₀) := by
      funext b; cases b <;> rfl
    have hR : (fun b : Bool ↦ fromBlocks 0 (cond b A 1) (cond b B 1) 0) =
        (fun b : Bool ↦ cond b (fromBlocks 0 A B 0) J₀) := by
      funext b; cases b <;> rfl
    rw [hL, hR]
  rw [hcong, isSimStarCongruent_pair_iff]

/-- **Simultaneous `⋆`-congruence characterization of skew-Hermitian Sylvester solutions**
(`P * M * Pᴴ` form). Over any star field `K` with `(2 : K) ≠ 0`, `A * X - X * B = C` has a
skew-Hermitian solution `X ∈ skewAdjoint (Matrix n n K)` if and only if there exists an invertible
matrix `P` satisfying `P * fromBlocks C A B 0 * Pᴴ = fromBlocks 0 A B 0` and
`P * fromBlocks 0 1 1 0 * Pᴴ = fromBlocks 0 1 1 0`. -/
theorem exists_skewAdjoint_sylvester_iff_exists_mul_conjTranspose
    (h2 : (2 : K) ≠ 0)
    (A B C : Matrix n n K) :
    (∃ X ∈ skewAdjoint (Matrix n n K), A * X - X * B = C) ↔
      ∃ P : (Matrix (n ⊕ n) (n ⊕ n) K)ˣ,
        (P : Matrix (n ⊕ n) (n ⊕ n) K) * fromBlocks C A B 0 *
            (P : Matrix (n ⊕ n) (n ⊕ n) K)ᴴ = fromBlocks 0 A B 0 ∧
        (P : Matrix (n ⊕ n) (n ⊕ n) K) *
            fromBlocks (0 : Matrix n n K) 1 1 (0 : Matrix n n K) *
            (P : Matrix (n ⊕ n) (n ⊕ n) K)ᴴ =
          fromBlocks (0 : Matrix n n K) 1 1 (0 : Matrix n n K) := by
  rw [exists_skewAdjoint_sylvester_iff_exists_conjTranspose_mul h2]
  exact ⟨fun ⟨P, h1, h2⟩ ↦
    ⟨star P,
      by simpa only [Units.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] using h1,
      by simpa only [Units.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] using h2⟩,
   fun ⟨P, h1, h2⟩ ↦
    ⟨star P,
      by simpa only [Units.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] using h1,
      by simpa only [Units.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] using h2⟩⟩

end StarSylvesterField

/-! ### 4. Nontrivial Witnesses -/

section Witnesses

private noncomputable def twoComplexUnit : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  inv := (2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  val_inv := by simp [smul_smul]
  inv_val := by simp [smul_smul]

/-- Positive and negative `2 × 2` complex witnesses for `Matrix.IsStarCongruent`:
`1` is `⋆`-congruent to `4 • 1` (via `P = 2 • 1`), whereas `1` is not `⋆`-congruent to the
rank-one idempotent `diag(1, 0)`. -/
theorem isStarCongruent_fin_two_witness :
    IsStarCongruent (1 : Matrix (Fin 2) (Fin 2) ℂ) ((4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ¬ IsStarCongruent (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0) := by
  constructor
  · refine ⟨twoComplexUnit, ?_⟩
    change ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * 1 * ((2 : ℂ) • 1) = (4 : ℂ) • 1
    simp [conjTranspose_smul, smul_smul]; norm_num
  · rintro ⟨P, hP⟩
    let E₁₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0
    let E₂₂ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (1 : ℂ) else 0
    have hmul0 : E₁₁ * E₂₂ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₁, E₂₂, Matrix.mul_apply]
    have hEq : ((star P * P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) = E₁₁ := by
      simpa [Units.val_mul, Units.coe_star, star_eq_conjTranspose, Matrix.mul_one] using hP
    obtain ⟨U, hU⟩ : IsUnit E₁₁ := hEq ▸ Units.isUnit _
    have hE₂₂ : E₂₂ = 0 := by
      have := congrArg (fun M ↦ (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * M) hmul0
      rwa [← hU, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_zero] at this
    have h11 := congrFun (congrFun hE₂₂ 1) 1
    simp [E₂₂] at h11

/-- Positive and negative `2 × 2` complex witnesses for `Matrix.IsSimStarCongruent`. -/
theorem isSimStarCongruent_fin_two_witness :
    IsSimStarCongruent
        (fun b : Bool ↦ cond b (1 : Matrix (Fin 2) (Fin 2) ℂ) ((2 : ℂ) • 1))
        (fun b : Bool ↦ cond b ((4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ((8 : ℂ) • 1)) ∧
      ¬ IsSimStarCongruent
        (fun b : Bool ↦ cond b (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (fun b : Bool ↦ cond b (1 : Matrix (Fin 2) (Fin 2) ℂ) ((2 : ℂ) • 1)) := by
  constructor
  · refine ⟨twoComplexUnit, fun b ↦ ?_⟩
    cases b with
    | true =>
      change ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * 1 * ((2 : ℂ) • 1) = (4 : ℂ) • 1
      simp [conjTranspose_smul, smul_smul]; norm_num
    | false =>
      change ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * ((2 : ℂ) • 1) * ((2 : ℂ) • 1) =
        (8 : ℂ) • 1
      simp [conjTranspose_smul, smul_smul]; norm_num
  · rintro ⟨P, hP⟩
    have h12 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = (2 : ℂ) • 1 := (hP true).symm.trans (hP false)
    have h00 := congrFun (congrFun h12 0) 0
    simp at h00

/-- Positive and negative `2 × 2` complex witnesses for `⋆`-Sylvester solvability:
`1 * X + Xᴴ * 1 = 2 • 1` is solvable (by `X = 1`), whereas `1 * X + Xᴴ * 1 = I • 1` has no
solution and hence `fromBlocks (I • 1) 1 1 0` is not `⋆`-congruent to `fromBlocks 0 1 1 0`. -/
theorem starSylvester_fin_two_witness :
    (∃ X : Matrix (Fin 2) (Fin 2) ℂ, 1 * X + Xᴴ * 1 = (2 : ℂ) • 1) ∧
      ¬ (∃ X : Matrix (Fin 2) (Fin 2) ℂ, 1 * X + Xᴴ * 1 = Complex.I • 1) ∧
      ¬ IsStarCongruent
          (fromBlocks (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 0)
          (fromBlocks 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  have hpos : ∃ X : Matrix (Fin 2) (Fin 2) ℂ, 1 * X + Xᴴ * 1 = (2 : ℂ) • 1 :=
    ⟨1, by rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one, two_smul]⟩
  have hneg : ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℂ, 1 * X + Xᴴ * 1 = Complex.I • 1 := by
    rintro ⟨X, hX⟩
    have hsym : (1 * X + Xᴴ * 1)ᴴ = 1 * X + Xᴴ * 1 := by simp [add_comm]
    rw [hX] at hsym
    have h00 := congrFun (congrFun hsym 0) 0
    simp only [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_I] at h00
    have him := congrArg Complex.im h00
    norm_num at him
  refine ⟨hpos, hneg, ?_⟩
  rwa [← exists_starSylvester_single_iff_isStarCongruent (by norm_num : (2 : ℂ) ≠ 0)]

/-- Positive and negative `2 × 2` complex witnesses for skew-Hermitian Sylvester solvability:
`1 * X - X * 1 = 0` has the nonzero skew-Hermitian solution `I • 1`, whereas `1 * X - X * 1 = 1`
has no skew-Hermitian solution. -/
theorem skewAdjoint_sylvester_fin_two_witness :
    (∃ X ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ), 1 * X - X * 1 = 0) ∧
      ¬ (∃ X ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ), 1 * X - X * 1 = 1) := by
  constructor
  · exact ⟨Complex.I • 1, by simp [skewAdjoint.mem_iff, Complex.conj_I], by simp⟩
  · rintro ⟨X, _, hX⟩
    simp only [Matrix.one_mul, Matrix.mul_one, sub_self] at hX
    have h00 := congrFun (congrFun hX 0) 0
    simp at h00

end Witnesses

end Matrix
