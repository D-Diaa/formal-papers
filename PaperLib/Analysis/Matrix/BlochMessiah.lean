/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SymplecticEigenvalues

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Bloch--Messiah Decomposition and Canonical Squeezing Spectrum

For `2n × 2n` real symplectic and positive definite matrices indexed by `Fin n ⊕ Fin n`, this
module develops the Bloch--Messiah (Euler) singular-value decomposition, canonical squeezing
spectrum, and Williamson congruence stabilizer:

1. **Squeezing diagonal matrices**: `Matrix.squeezingDiag`
   ($S(r) = \begin{bmatrix} \mathrm{diag}(e^r) & 0 \\ 0 & \mathrm{diag}(e^{-r}) \end{bmatrix}$),
   entrywise and diagonal characterizations, group-homomorphism laws
   `squeezingDiag (r₁ + r₂) = squeezingDiag r₁ * squeezingDiag r₂` and
   `(squeezingDiag r)⁻¹ = squeezingDiag (-r)`, positive definiteness, symplectic group membership,
   and commutativity with `Matrix.williamsonDiag`.
2. **Bloch--Messiah (Euler) decomposition and canonical squeezing spectrum**: every real symplectic
   matrix `A ∈ Matrix.symplecticGroup (Fin n) ℝ` factors as `A = K * squeezingDiag r * L` with
   orthosymplectic `K, L ∈ Matrix.symplecticGroup (Fin n) ℝ ∩ Matrix.orthogonalGroup _ ℝ` and
   nonnegative antitone squeezing parameters `r : Fin n → ℝ` (Arvind, Dutta, Mukunda & Simon 1995;
   Serafini 2017); uniqueness of `r` under orthogonal equivalence; the canonical extractor
   `Matrix.symplecticSqueezing` and its invariance under orthosymplectic multiplication, transpose,
   and inversion.
3. **Williamson congruence stabilizer and positive-definite squeezing parameters**: if two
   symplectic matrices generate the same positive definite matrix via Williamson congruences
   `A₁ * williamsonDiag d₁ * A₁ᵀ = A₂ * williamsonDiag d₂ * A₂ᵀ` (`d₁, d₂ > 0`), then
   `A₁ * A₁ᵀ = A₂ * A₂ᵀ`; consequently `Matrix.PosDef.squeezingParams` depends canonically on a
   positive definite matrix `Γ`, yields a joint Williamson--Bloch--Messiah decomposition, and is
   invariant under orthosymplectic congruence.
4. **Non-vacuity and sharpness witnesses**: concrete `4 × 4` (`n = 2`) witnesses exhibiting a
   non-diagonal, non-orthogonal symplectic matrix with distinct positive squeezing parameters and
   an orthogonal non-symplectic congruence strictly altering both `symplecticEigenvalues` and
   `squeezingParams`.

## Main declarations

- `Matrix.squeezingDiag`, `Matrix.squeezingDiag_def`,
  `Matrix.squeezingDiag_eq_diagonal_sumElim`, `Matrix.squeezingDiag_apply_inl_inl`,
  `Matrix.squeezingDiag_apply_inr_inr`, `Matrix.squeezingDiag_apply_inl_inr`,
  `Matrix.squeezingDiag_apply_inr_inl`, `Matrix.squeezingDiag_zero`,
  `Matrix.squeezingDiag_transpose`, `Matrix.squeezingDiag_add`, `Matrix.squeezingDiag_neg_inv`,
  `Matrix.squeezingDiag_posDef`, `Matrix.squeezingDiag_mem_symplecticGroup`,
  `Matrix.commute_squeezingDiag_williamsonDiag`.
- `Matrix.exists_blochMessiah`, `Matrix.blochMessiah_squeezing_unique`,
  `Matrix.symplecticSqueezing`, `Matrix.symplecticSqueezing_nonneg`,
  `Matrix.symplecticSqueezing_antitone`, `Matrix.exists_blochMessiah_symplecticSqueezing`,
  `Matrix.symplecticSqueezing_eq_of_blochMessiah`, `Matrix.symplecticSqueezing_congr`,
  `Matrix.symplecticSqueezing_one`, `Matrix.symplecticSqueezing_squeezingDiag`,
  `Matrix.symplecticSqueezing_mul_left`, `Matrix.symplecticSqueezing_mul_right`,
  `Matrix.symplecticSqueezing_transpose`, `Matrix.symplecticSqueezing_inv`.
- `Matrix.williamson_mul_transpose_eq_of_eq`, `Matrix.PosDef.squeezingParams`,
  `Matrix.PosDef.squeezingParams_def`, `Matrix.PosDef.squeezingParams_nonneg`,
  `Matrix.PosDef.squeezingParams_antitone`, `Matrix.PosDef.squeezingParams_congr`,
  `Matrix.PosDef.exists_williamson_blochMessiah`, `Matrix.PosDef.squeezingParams_eq_of_williamson`,
  `Matrix.PosDef.squeezingParams_mul_mul_transpose_of_orthosymplectic`,
  `Matrix.PosDef.squeezingParams_transpose_mul_mul_of_orthosymplectic`,
  `Matrix.PosDef.squeezingParams_williamsonDiag`,
  `Matrix.PosDef.squeezingParams_squeezingDiag_two_smul_mul_williamsonDiag`.
- `Matrix.exists_nonorthogonal_symplectic_squeezing_fin_two`,
  `Matrix.exists_orthogonal_not_symplectic_ne_squeezingParams_fin_two`.
-/

public section

noncomputable section

open Finset Module Polynomial
open scoped BigOperators InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Squeezing Diagonal Matrices -/

section SqueezingDiag

variable {n : ℕ}

/-- The `2n × 2n` real block squeezing diagonal matrix
$\begin{bmatrix} \mathrm{diag}(e^r) & 0 \\ 0 & \mathrm{diag}(e^{-r}) \end{bmatrix}$ indexed by
`Fin n ⊕ Fin n`. -/
def squeezingDiag (r : Fin n → ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun i ↦ Real.exp (r i)) 0 0
    (Matrix.diagonal fun i ↦ Real.exp (-r i))

/-- Definitional block representation of `Matrix.squeezingDiag`. -/
theorem squeezingDiag_def (r : Fin n → ℝ) :
    squeezingDiag r = Matrix.fromBlocks (Matrix.diagonal fun i ↦ Real.exp (r i)) 0 0
      (Matrix.diagonal fun i ↦ Real.exp (-r i)) := by
  rw [squeezingDiag]

/-- `Matrix.squeezingDiag r` equals `Matrix.diagonal` on `Sum.elim (e^r) (e^{-r})`. -/
theorem squeezingDiag_eq_diagonal_sumElim (r : Fin n → ℝ) :
    squeezingDiag r =
      Matrix.diagonal (Sum.elim (fun i ↦ Real.exp (r i)) (fun i ↦ Real.exp (-r i))) := by
  ext (i | i) (j | j) <;> simp [squeezingDiag_def, diagonal_apply]

@[simp, grind =]
theorem squeezingDiag_apply_inl_inl (r : Fin n → ℝ) (i j : Fin n) :
    squeezingDiag r (Sum.inl i) (Sum.inl j) = if i = j then Real.exp (r i) else 0 := by
  simp [squeezingDiag_def, diagonal_apply]

@[simp, grind =]
theorem squeezingDiag_apply_inr_inr (r : Fin n → ℝ) (i j : Fin n) :
    squeezingDiag r (Sum.inr i) (Sum.inr j) = if i = j then Real.exp (-r i) else 0 := by
  simp [squeezingDiag_def, diagonal_apply]

@[simp, grind =]
theorem squeezingDiag_apply_inl_inr (r : Fin n → ℝ) (i j : Fin n) :
    squeezingDiag r (Sum.inl i) (Sum.inr j) = 0 := by
  simp [squeezingDiag_def]

@[simp, grind =]
theorem squeezingDiag_apply_inr_inl (r : Fin n → ℝ) (i j : Fin n) :
    squeezingDiag r (Sum.inr i) (Sum.inl j) = 0 := by
  simp [squeezingDiag_def]

@[simp, grind =]
theorem squeezingDiag_zero : squeezingDiag (0 : Fin n → ℝ) = 1 := by
  rw [squeezingDiag_def]
  simp [diagonal_one, fromBlocks_one]

@[simp, grind =]
theorem squeezingDiag_transpose (r : Fin n → ℝ) :
    (squeezingDiag r)ᵀ = squeezingDiag r := by
  rw [squeezingDiag_eq_diagonal_sumElim, diagonal_transpose]

/-- Exponential homomorphism law for squeezing diagonal matrices:
`squeezingDiag (r₁ + r₂) = squeezingDiag r₁ * squeezingDiag r₂`. -/
theorem squeezingDiag_add (r₁ r₂ : Fin n → ℝ) :
    squeezingDiag (r₁ + r₂) = squeezingDiag r₁ * squeezingDiag r₂ := by
  rw [squeezingDiag_def, squeezingDiag_def, squeezingDiag_def, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, diagonal_mul_diagonal,
    Pi.add_apply, neg_add, Real.exp_add]

/-- Matrix inverse of `Matrix.squeezingDiag r`: `(squeezingDiag r)⁻¹ = squeezingDiag (-r)`. -/
@[simp, grind =]
theorem squeezingDiag_neg_inv (r : Fin n → ℝ) :
    (squeezingDiag r)⁻¹ = squeezingDiag (-r) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← squeezingDiag_add, add_neg_cancel, squeezingDiag_zero]

/-- Every squeezing diagonal matrix is symmetric positive definite. -/
theorem squeezingDiag_posDef (r : Fin n → ℝ) : (squeezingDiag r).PosDef := by
  rw [squeezingDiag_def]
  exact (posDef_diagonal_iff.mpr fun i ↦ Real.exp_pos (r i)).fromBlocks_zero
    (posDef_diagonal_iff.mpr fun i ↦ Real.exp_pos (-r i))

/-- Every squeezing diagonal matrix belongs to `Matrix.symplecticGroup (Fin n) ℝ`. -/
theorem squeezingDiag_mem_symplecticGroup (r : Fin n → ℝ) :
    squeezingDiag r ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [squeezingDiag_def]
  refine SymplecticGroup.fromBlocks_diagonal_mem ?_
  rw [diagonal_transpose, diagonal_mul_diagonal]
  have h : (fun i : Fin n ↦ Real.exp (r i) * Real.exp (-r i)) = fun _ ↦ 1 :=
    funext fun i ↦ by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h, diagonal_one]

/-- Every squeezing diagonal matrix commutes with every Williamson diagonal matrix. -/
theorem commute_squeezingDiag_williamsonDiag (r d : Fin n → ℝ) :
    Commute (squeezingDiag r) (williamsonDiag d) := by
  rw [Commute, SemiconjBy, squeezingDiag_eq_diagonal_sumElim, williamsonDiag_eq_diagonal_sumElim,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun x ↦ mul_comm _ _)

end SqueezingDiag

/-! ### 2. Bloch--Messiah Decomposition and Canonical Squeezing Spectrum -/

section BlochMessiah

variable {n : ℕ}

private lemma inv_mem_symplecticGroup' {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    M⁻¹ ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [← SymplecticGroup.coe_inv' ⟨M, hM⟩]
  exact (⟨M, hM⟩⁻¹ : Matrix.symplecticGroup (Fin n) ℝ).2

private lemma isUnit_det_of_mem_symplecticGroup' {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℝ) : IsUnit M.det :=
  SymplecticGroup.symplectic_det hM

private lemma transpose_mem_orthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K ∈ Matrix.orthogonalGroup ι ℝ) :
    Kᵀ ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_transpose]
  exact (mem_orthogonalGroup_iff' (A := K)).mp hK

private lemma eq_of_antitone_of_multiset_map_eq {m : ℕ} {f₁ f₂ : Fin m → ℝ}
    (hf₁ : Antitone f₁) (hf₂ : Antitone f₂)
    (hm : Multiset.map f₁ Finset.univ.val = Multiset.map f₂ Finset.univ.val) :
    f₁ = f₂ := by
  have hle : ∀ {g₁ g₂ : Fin m → ℝ}, Antitone g₁ → Antitone g₂ →
      Multiset.map g₁ Finset.univ.val = Multiset.map g₂ Finset.univ.val → g₁ ≤ g₂ := by
    intro g₁ g₂ hg₁ hg₂ hmap k
    by_contra! hlt
    have hcp := congrArg (Multiset.countP (g₁ k ≤ ·)) hmap
    have hcard_eq : ∀ g : Fin m → ℝ,
        Multiset.countP (g₁ k ≤ ·) (Multiset.map g Finset.univ.val) =
          #{i : Fin m | g₁ k ≤ g i} := fun g ↦ by
      rw [Multiset.countP_map]; rfl
    rw [hcard_eq, hcard_eq] at hcp
    have hlow : k.val + 1 ≤ #{i : Fin m | g₁ k ≤ g₁ i} := by
      calc k.val + 1 = #(Finset.Iic k) := by simp
        _ ≤ #{i : Fin m | g₁ k ≤ g₁ i} := Finset.card_le_card fun i hi ↦ by
            simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hg₁ hi
    have hhigh : #{i : Fin m | g₁ k ≤ g₂ i} ≤ k.val := by
      calc #{i : Fin m | g₁ k ≤ g₂ i} ≤ #(Finset.Iio k) := Finset.card_le_card fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hi ⊢
            by_contra! hki
            exact not_lt_of_ge (hi.trans (hg₂ hki)) hlt
        _ = k.val := by simp
    omega
  exact le_antisymm (hle hf₁ hf₂ hm) (hle hf₂ hf₁ hm.symm)

private lemma inner_symplecticJ_self (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪x, (symplecticJ n).toEuclideanLin x⟫_ℝ = 0 := by
  have h : ⟪x, (symplecticJ n).toEuclideanLin x⟫_ℝ =
      -⟪x, (symplecticJ n).toEuclideanLin x⟫_ℝ := by
    calc ⟪x, (symplecticJ n).toEuclideanLin x⟫_ℝ
        = ⟪(symplecticJ n)ᴴ.toEuclideanLin x, x⟫_ℝ := by
            rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      _ = -⟪(symplecticJ n).toEuclideanLin x, x⟫_ℝ := by
            rw [symplecticJ_conjTranspose, map_neg, LinearMap.neg_apply, inner_neg_left]
      _ = -⟪x, (symplecticJ n).toEuclideanLin x⟫_ℝ := by rw [real_inner_comm]
  linarith

private lemma inner_symplecticJ_right (x y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪x, (symplecticJ n).toEuclideanLin y⟫_ℝ = -⟪(symplecticJ n).toEuclideanLin x, y⟫_ℝ := by
  calc ⟪x, (symplecticJ n).toEuclideanLin y⟫_ℝ
      = ⟪(symplecticJ n)ᴴ.toEuclideanLin x, y⟫_ℝ := by
          rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    _ = -⟪(symplecticJ n).toEuclideanLin x, y⟫_ℝ := by
          rw [symplecticJ_conjTranspose, map_neg, LinearMap.neg_apply, inner_neg_left]

private lemma norm_symplecticJ_apply (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖(symplecticJ n).toEuclideanLin x‖ = ‖x‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_symplecticJ_right,
    ← LinearMap.comp_apply, ← toLpLin_mul_same, symplecticJ_mul_symplecticJ, map_neg,
    toLpLin_one, LinearMap.neg_apply, LinearMap.id_apply, inner_neg_left, neg_neg]

private lemma symplecticJ_apply_symplecticJ (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (symplecticJ n).toEuclideanLin ((symplecticJ n).toEuclideanLin x) = -x := by
  rw [← LinearMap.comp_apply, ← toLpLin_mul_same, symplecticJ_mul_symplecticJ, map_neg,
    toLpLin_one, LinearMap.neg_apply, LinearMap.id_apply]

/-- Inductive construction of a symplectic-orthonormal eigenframe inside any `(P, J)`-invariant
subspace `W` of even dimension `2 * k`. -/
private lemma exists_darboux_eigenframe_on_subspace
    {P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hP : P.PosDef)
    (hPJ : P * symplecticJ n * P = symplecticJ n) :
    ∀ (k : ℕ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n))),
      Module.finrank ℝ W = 2 * k →
      (∀ w ∈ W, P.toEuclideanLin w ∈ W) →
      (∀ w ∈ W, (symplecticJ n).toEuclideanLin w ∈ W) →
      ∃ (u v : Fin k → EuclideanSpace ℝ (Fin n ⊕ Fin n)) (r : Fin k → ℝ),
        (∀ i, u i ∈ W ∧ v i ∈ W) ∧
        (∀ i, (symplecticJ n).toEuclideanLin (u i) = -v i) ∧
        Orthonormal ℝ (Sum.elim u v) ∧
        (∀ i, 0 ≤ r i) ∧
        (∀ i, P.toEuclideanLin (u i) = Real.exp (2 * r i) • u i ∧
          P.toEuclideanLin (v i) = Real.exp (-2 * r i) • v i) := by
  let E := EuclideanSpace ℝ (Fin n ⊕ Fin n)
  let T : E →ₗ[ℝ] E := P.toEuclideanLin
  let J : E →ₗ[ℝ] E := (symplecticJ n).toEuclideanLin
  have hTsym : T.IsSymmetric := (isSymmetric_toEuclideanLin_iff (𝕜 := ℝ)).mpr hP.isHermitian
  have hTJT : ∀ x : E, T (J (T x)) = J x := fun x ↦ by
    change P.toEuclideanLin ((symplecticJ n).toEuclideanLin (P.toEuclideanLin x)) =
      (symplecticJ n).toEuclideanLin x
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      hPJ]
  intro k
  induction k with
  | zero =>
      intro W _ _ _
      refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_,
        fun i ↦ i.elim0, fun i ↦ i.elim0⟩
      rw [orthonormal_iff_ite]; rintro (i | i) <;> exact i.elim0
  | succ k ih =>
      intro W hdim hTW hJW
      let TW : W →ₗ[ℝ] W :=
        { toFun := fun w ↦ ⟨T w.1, hTW w.1 w.2⟩
          map_add' := fun x y ↦ Subtype.ext (map_add T x.1 y.1)
          map_smul' := fun c x ↦ Subtype.ext (map_smul T c x.1) }
      have hTW_sym : TW.IsSymmetric := fun x y ↦ hTsym x.1 y.1
      let b := hTW_sym.eigenvectorBasis hdim
      let idx0 : Fin (2 * (k + 1)) := ⟨0, by omega⟩
      let u0 : E := (b idx0).1
      let μ : ℝ := hTW_sym.eigenvalues hdim idx0
      have hu0_mem : u0 ∈ W := (b idx0).2
      have hu0_norm : ‖u0‖ = 1 := b.orthonormal.1 idx0
      have hu0_ne : u0 ≠ 0 := by intro h0; simp [h0] at hu0_norm
      have hTu0 : T u0 = μ • u0 :=
        congrArg Subtype.val (hTW_sym.apply_eigenvectorBasis hdim idx0)
      have hμ_pos : 0 < μ := by
        have hpos : 0 < ⟪u0, T u0⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
          have hd := hP.dotProduct_mulVec_pos (by
            intro h0; apply hu0_ne; ext x; exact congrFun h0 x)
          rw [star_trivial] at hd
          exact hd
        rw [hTu0, real_inner_smul_right, real_inner_self_eq_norm_sq, hu0_norm, one_pow,
          mul_one] at hpos
        exact hpos
      let v0 : E := -J u0
      have hv0_mem : v0 ∈ W := Submodule.neg_mem W (hJW u0 hu0_mem)
      have hv0_norm : ‖v0‖ = 1 := by
        change ‖-(symplecticJ n).toEuclideanLin u0‖ = 1
        rw [norm_neg, norm_symplecticJ_apply, hu0_norm]
      have huv0_orth : ⟪u0, v0⟫_ℝ = 0 := by
        change ⟪u0, -(symplecticJ n).toEuclideanLin u0⟫_ℝ = 0
        rw [inner_neg_right, inner_symplecticJ_self, neg_zero]
      have hJu0 : J u0 = -v0 := (neg_neg (J u0)).symm
      have hJv0 : J v0 = u0 := by
        change (symplecticJ n).toEuclideanLin (-(symplecticJ n).toEuclideanLin u0) = u0
        rw [map_neg, symplecticJ_apply_symplecticJ, neg_neg]
      have hTv0 : T v0 = μ⁻¹ • v0 := by
        have h1 : μ • T (J u0) = J u0 := by
          calc μ • T (J u0) = T (J (μ • u0)) := by rw [map_smul, map_smul]
            _ = T (J (T u0)) := by rw [hTu0]
            _ = J u0 := hTJT u0
        have h2 : T (J u0) = μ⁻¹ • J u0 := by
          calc T (J u0) = μ⁻¹ • (μ • T (J u0)) := by
                rw [smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul]
            _ = μ⁻¹ • J u0 := by rw [h1]
        simp [v0, map_neg, h2]
      have hpair : ∃ (u1 v1 : E) (r0 : ℝ),
          u1 ∈ W ∧ v1 ∈ W ∧ J u1 = -v1 ∧ ‖u1‖ = 1 ∧ ‖v1‖ = 1 ∧ ⟪u1, v1⟫_ℝ = 0 ∧
          0 ≤ r0 ∧ T u1 = Real.exp (2 * r0) • u1 ∧ T v1 = Real.exp (-2 * r0) • v1 := by
        by_cases hμ1 : 1 ≤ μ
        · refine ⟨u0, v0, Real.log μ / 2, hu0_mem, hv0_mem, hJu0, hu0_norm, hv0_norm,
            huv0_orth, div_nonneg (Real.log_nonneg hμ1) zero_le_two, ?_, ?_⟩
          · rw [show 2 * (Real.log μ / 2) = Real.log μ by ring, Real.exp_log hμ_pos, hTu0]
          · rw [show -2 * (Real.log μ / 2) = -Real.log μ by ring, Real.exp_neg,
              Real.exp_log hμ_pos, hTv0]
        · push Not at hμ1
          have hμinv1 : 1 ≤ μ⁻¹ := one_le_inv₀ hμ_pos |>.mpr hμ1.le
          refine ⟨v0, -u0, Real.log μ⁻¹ / 2, hv0_mem, Submodule.neg_mem W hu0_mem,
            by simp [hJv0], hv0_norm, by simp [hu0_norm],
            by rw [inner_neg_right, real_inner_comm, huv0_orth, neg_zero],
            div_nonneg (Real.log_nonneg hμinv1) zero_le_two, ?_, ?_⟩
          · rw [show 2 * (Real.log μ⁻¹ / 2) = Real.log μ⁻¹ by ring,
              Real.exp_log (inv_pos.mpr hμ_pos), hTv0]
          · rw [show -2 * (Real.log μ⁻¹ / 2) = -Real.log μ⁻¹ by ring, Real.exp_neg,
              Real.exp_log (inv_pos.mpr hμ_pos), inv_inv, map_neg, hTu0, smul_neg]
      obtain ⟨u1, v1, r0, hu1W, hv1W, hJu1, hu1_norm, hv1_norm, huv1_orth, hr0_nonneg,
        hTu1, hTv1⟩ := hpair
      have hJv1 : J v1 = u1 := by
        rw [show v1 = -J u1 by rw [hJu1, neg_neg], map_neg]
        exact (congrArg Neg.neg (symplecticJ_apply_symplecticJ u1)).trans (neg_neg u1)
      set S : Submodule ℝ E := Submodule.span ℝ ({u1, v1} : Set E)
      have hSW : S ≤ W := Submodule.span_le.mpr (by
        intro x hx; rcases hx with rfl | rfl <;> assumption)
      set W' : Submodule ℝ E := W ⊓ Sᗮ
      have hmem_S_orth : ∀ w : E, w ∈ Sᗮ ↔ ⟪u1, w⟫_ℝ = 0 ∧ ⟪v1, w⟫_ℝ = 0 := fun w ↦ by
        rw [Submodule.mem_orthogonal]
        refine ⟨fun h ↦ ⟨h u1 (Submodule.subset_span (by simp)),
          h v1 (Submodule.subset_span (by simp))⟩, fun ⟨hu, hv⟩ s hs ↦ ?_⟩
        refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
          (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
          (fun c x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hs
        rcases hx with rfl | rfl <;> assumption
      have hTW' : ∀ w ∈ W', T w ∈ W' := fun w ⟨hwW, hwS⟩ ↦ by
        obtain ⟨huw, hvw⟩ := (hmem_S_orth w).mp hwS
        refine ⟨hTW w hwW, (hmem_S_orth (T w)).mpr ⟨?_, ?_⟩⟩
        · rw [← hTsym u1 w, hTu1, real_inner_smul_left, huw, mul_zero]
        · rw [← hTsym v1 w, hTv1, real_inner_smul_left, hvw, mul_zero]
      have hJW' : ∀ w ∈ W', J w ∈ W' := fun w ⟨hwW, hwS⟩ ↦ by
        obtain ⟨huw, hvw⟩ := (hmem_S_orth w).mp hwS
        refine ⟨hJW w hwW, (hmem_S_orth (J w)).mpr ⟨?_, ?_⟩⟩
        · change ⟪u1, (symplecticJ n).toEuclideanLin w⟫_ℝ = 0
          rw [inner_symplecticJ_right, show (symplecticJ n).toEuclideanLin u1 = -v1 from hJu1,
            inner_neg_left, neg_neg, hvw]
        · change ⟪v1, (symplecticJ n).toEuclideanLin w⟫_ℝ = 0
          rw [inner_symplecticJ_right, show (symplecticJ n).toEuclideanLin v1 = u1 from hJv1,
            huw, neg_zero]
      have hdimW' : Module.finrank ℝ W' = 2 * k := by
        let pairVec : Fin 2 → E := ![u1, v1]
        have horth_pair : Orthonormal ℝ pairVec := by
          rw [orthonormal_iff_ite]; intro i j
          fin_cases i <;> fin_cases j <;> simp [pairVec, hu1_norm, hv1_norm, huv1_orth,
            real_inner_comm]
        have hrange_pair : Set.range pairVec = ({u1, v1} : Set E) := by
          ext x
          simp only [Set.mem_range, Fin.exists_fin_two, pairVec, Matrix.cons_val_zero,
            Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
        have hdimS : Module.finrank ℝ S = 2 := by
          rw [show S = Submodule.span ℝ (Set.range pairVec) by rw [hrange_pair]]
          simpa using finrank_span_eq_card horth_pair.linearIndependent
        have hinf : S ⊓ W' = ⊥ :=
          eq_bot_iff.mpr fun x ⟨hxS, _, hxO⟩ ↦ inner_self_eq_zero.mp (hxO x hxS)
        have hsup : S ⊔ W' = W := by
          refine le_antisymm (sup_le hSW inf_le_left) fun w hw ↦ ?_
          let p : E := ⟪u1, w⟫_ℝ • u1 + ⟪v1, w⟫_ℝ • v1
          have hpS : p ∈ S := Submodule.add_mem S
            (Submodule.smul_mem S _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem S _ (Submodule.subset_span (by simp)))
          have hwpW' : w - p ∈ W' := by
            refine ⟨Submodule.sub_mem W hw (hSW hpS), (hmem_S_orth (w - p)).mpr ⟨?_, ?_⟩⟩
            · simp [p, inner_sub_right, inner_add_right, real_inner_smul_right, hu1_norm, huv1_orth]
            · simp [p, inner_sub_right, inner_add_right, real_inner_smul_right, hv1_norm, huv1_orth,
                real_inner_comm]
          rw [show w = p + (w - p) by abel]
          exact Submodule.add_mem_sup hpS hwpW'
        have hfr := Submodule.finrank_sup_add_finrank_inf_eq S W'
        rw [hsup, hinf, finrank_bot, hdim, hdimS] at hfr
        omega
      obtain ⟨u', v', r', huv'W', hJu', horth', hr'_nonneg, hTuv'⟩ := ih W' hdimW' hTW' hJW'
      refine ⟨Fin.cons u1 u', Fin.cons v1 v', Fin.cons r0 r',
        fun i ↦ Fin.cases ⟨hu1W, hv1W⟩ (fun j ↦ ⟨(huv'W' j).1.1, (huv'W' j).2.1⟩) i,
        fun i ↦ Fin.cases hJu1 hJu' i, ?_, fun i ↦ Fin.cases hr0_nonneg hr'_nonneg i,
        fun i ↦ Fin.cases ⟨hTu1, hTv1⟩ hTuv' i⟩
      rw [orthonormal_iff_ite] at horth' ⊢
      have hu'_orth : ∀ j, ⟪u1, u' j⟫_ℝ = 0 ∧ ⟪v1, u' j⟫_ℝ = 0 :=
        fun j ↦ (hmem_S_orth (u' j)).mp (huv'W' j).1.2
      have hv'_orth : ∀ j, ⟪u1, v' j⟫_ℝ = 0 ∧ ⟪v1, v' j⟫_ℝ = 0 :=
        fun j ↦ (hmem_S_orth (v' j)).mp (huv'W' j).2.2
      rintro (i | i) (j | j) <;>
        refine Fin.cases (Fin.cases ?_ (fun j' ↦ ?_) j) (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
      · simp [hu1_norm]
      · simp [(hu'_orth j').1, (Fin.succ_ne_zero j').symm]
      · simp [real_inner_comm, (hu'_orth i').1]
      · simpa [Fin.cons_succ] using horth' (Sum.inl i') (Sum.inl j')
      · simp [huv1_orth]
      · simp [(hv'_orth j').1]
      · simp [real_inner_comm, (hu'_orth i').2]
      · simpa [Fin.cons_succ] using horth' (Sum.inl i') (Sum.inr j')
      · simp [real_inner_comm, huv1_orth]
      · simp [(hu'_orth j').2]
      · simp [real_inner_comm, (hv'_orth i').1]
      · simpa [Fin.cons_succ] using horth' (Sum.inr i') (Sum.inl j')
      · simp [hv1_norm]
      · simp [(hv'_orth j').2, (Fin.succ_ne_zero j').symm]
      · simp [real_inner_comm, (hv'_orth i').2]
      · simpa [Fin.cons_succ] using horth' (Sum.inr i') (Sum.inr j')

/-- **Bloch--Messiah (Euler) Decomposition**: every `2n × 2n` real symplectic matrix
`A ∈ Matrix.symplecticGroup (Fin n) ℝ` factors as `A = K * squeezingDiag r * L` where `K` and `L`
are orthogonal symplectic matrices (`Sp(2n, ℝ) ∩ O(2n)`) and `r : Fin n → ℝ` is nonnegative and
antitone (`r 0 ≥ … ≥ r (n - 1) ≥ 0`). -/
theorem exists_blochMessiah {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    ∃ K L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, ∃ r : Fin n → ℝ,
      K ∈ Matrix.symplecticGroup (Fin n) ℝ ∧
      K ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ ∧
      L ∈ Matrix.symplecticGroup (Fin n) ℝ ∧
      L ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ ∧
      (∀ i, 0 ≤ r i) ∧ Antitone r ∧ A = K * squeezingDiag r * L := by
  set P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := A * Aᵀ
  have hP_pos : P.PosDef := by
    simpa only [P, Matrix.mul_one] using
      (PosDef.one : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).PosDef)
        |>.mul_mul_transpose_of_mem_symplecticGroup hA
  have hPJ : P * symplecticJ n * P = symplecticJ n := by
    have h1 := mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul.mp hA
    have h2 := mem_symplecticGroup_iff_mul_symplecticJ_mul_transpose.mp hA
    calc A * Aᵀ * symplecticJ n * (A * Aᵀ)
        = A * (Aᵀ * symplecticJ n * A) * Aᵀ := by simp only [Matrix.mul_assoc]
      _ = A * symplecticJ n * Aᵀ := by rw [h1]
      _ = symplecticJ n := h2
  have hdim_top : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin n))) =
      2 * n := by
    rw [finrank_top, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, two_mul]
  obtain ⟨u₀, v₀, r₀, -, hJu₀, horth₀, hr₀_nonneg, hTu₀⟩ :=
    exists_darboux_eigenframe_on_subspace hP_pos hPJ n ⊤ hdim_top
      (fun _ _ ↦ Submodule.mem_top) (fun _ _ ↦ Submodule.mem_top)
  set σ : Equiv.Perm (Fin n) := Tuple.sort (fun i ↦ -r₀ i)
  set u : Fin n → EuclideanSpace ℝ (Fin n ⊕ Fin n) := u₀ ∘ σ
  set v : Fin n → EuclideanSpace ℝ (Fin n ⊕ Fin n) := v₀ ∘ σ
  set r : Fin n → ℝ := r₀ ∘ σ
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i ↦ hr₀_nonneg (σ i)
  have hr_anti : Antitone r := fun i j hij ↦
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun l ↦ -r₀ l) hij)
  have hJu : ∀ i, (symplecticJ n).toEuclideanLin (u i) = -v i := fun i ↦ hJu₀ (σ i)
  have hJv : ∀ i, (symplecticJ n).toEuclideanLin (v i) = u i := fun i ↦ by
    calc (symplecticJ n).toEuclideanLin (v i)
        = -(symplecticJ n).toEuclideanLin ((symplecticJ n).toEuclideanLin (u i)) := by
            rw [hJu i, map_neg, neg_neg]
      _ = u i := by rw [symplecticJ_apply_symplecticJ, neg_neg]
  have horth : Orthonormal ℝ (Sum.elim u v) := by
    have hcomp : Sum.elim u v = Sum.elim u₀ v₀ ∘ Equiv.sumCongr σ σ := by ext (i | i) <;> rfl
    rw [hcomp]
    exact horth₀.comp _ (Equiv.sumCongr σ σ).injective
  have huu : ∀ i j, ⟪u i, u j⟫_ℝ = if i = j then 1 else 0 := fun i j ↦ by
    simpa using orthonormal_iff_ite.mp horth (Sum.inl i) (Sum.inl j)
  have hvv : ∀ i j, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0 := fun i j ↦ by
    simpa using orthonormal_iff_ite.mp horth (Sum.inr i) (Sum.inr j)
  have huv : ∀ i j, ⟪u i, v j⟫_ℝ = 0 := fun i j ↦ by
    simpa using orthonormal_iff_ite.mp horth (Sum.inl i) (Sum.inr j)
  have hvu : ∀ i j, ⟪v i, u j⟫_ℝ = 0 := fun i j ↦ by
    simpa using orthonormal_iff_ite.mp horth (Sum.inr i) (Sum.inl j)
  have hTu : ∀ i, P.toEuclideanLin (u i) = Real.exp (2 * r i) • u i ∧
      P.toEuclideanLin (v i) = Real.exp (-2 * r i) • v i := fun i ↦ hTu₀ (σ i)
  let c : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin n ⊕ Fin n) := Sum.elim u v
  let K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.of fun x y ↦ (c y).ofLp x
  have hinner_col : ∀ (y : Fin n ⊕ Fin n) (w : EuclideanSpace ℝ (Fin n ⊕ Fin n)),
      (∑ x : Fin n ⊕ Fin n, K x y * w.ofLp x) = ⟪c y, w⟫_ℝ := fun y w ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have hmulVec_col : ∀ (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (y : Fin n ⊕ Fin n)
      (x : Fin n ⊕ Fin n), (M * K) x y = (M.toEuclideanLin (c y)).ofLp x := fun M y x ↦ by
    rw [Matrix.mul_apply]; rfl
  have hK_orth : K ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext y₁ y₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [transpose_apply]
    change (∑ j, K j y₁ * (c y₂).ofLp j) = if y₁ = y₂ then 1 else 0
    rw [hinner_col y₁ (c y₂), orthonormal_iff_ite.mp horth y₁ y₂]
  have hK_symp : K ∈ Matrix.symplecticGroup (Fin n) ℝ := by
    rw [mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul]
    ext y₁ y₂
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [transpose_apply, hmulVec_col (symplecticJ n) y₂]
    rw [hinner_col y₁ ((symplecticJ n).toEuclideanLin (c y₂))]
    rcases y₁ with i | i <;> rcases y₂ with j | j
    · dsimp [c]; rw [hJu j, inner_neg_right, huv i j, neg_zero]; simp [symplecticJ_def]
    · dsimp [c]; rw [hJv j, huu i j]; simp [symplecticJ_def, Matrix.one_apply]
    · dsimp [c]; rw [hJu j, inner_neg_right, hvv i j]
      by_cases hij : i = j <;> simp [hij, symplecticJ_def]
    · dsimp [c]; rw [hJv j, hvu i j]; simp [symplecticJ_def]
  have hKPK : Kᵀ * P * K = squeezingDiag (r + r) := by
    ext y₁ y₂
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [transpose_apply, hmulVec_col P y₂]
    rw [hinner_col y₁ (P.toEuclideanLin (c y₂))]
    rcases y₁ with i | i <;> rcases y₂ with j | j
    · dsimp [c]; rw [(hTu j).1, real_inner_smul_right, huu i j]
      by_cases hij : i = j <;> simp [hij, two_mul]
    · dsimp [c]
      rw [(hTu j).2, real_inner_smul_right, huv i j, mul_zero, squeezingDiag_apply_inl_inr]
    · dsimp [c]
      rw [(hTu j).1, real_inner_smul_right, hvu i j, mul_zero, squeezingDiag_apply_inr_inl]
    · dsimp [c]; rw [(hTu j).2, real_inner_smul_right, hvv i j]
      by_cases hij : i = j <;> simp [hij, neg_mul, two_mul]
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := squeezingDiag (-r) * Kᵀ * A
  have hL_symp : L ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    (Matrix.symplecticGroup (Fin n) ℝ).mul_mem
      ((Matrix.symplecticGroup (Fin n) ℝ).mul_mem (squeezingDiag_mem_symplecticGroup (-r))
        (SymplecticGroup.transpose_mem hK_symp)) hA
  have hL_orth : L ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
    rw [mem_orthogonalGroup_iff]
    calc (squeezingDiag (-r) * Kᵀ * A) * (squeezingDiag (-r) * Kᵀ * A)ᵀ
        = squeezingDiag (-r) * (Kᵀ * (A * Aᵀ) * K) * squeezingDiag (-r) := by
            simp only [transpose_mul, transpose_transpose, squeezingDiag_transpose,
              Matrix.mul_assoc]
      _ = squeezingDiag (-r) * squeezingDiag (r + r) * squeezingDiag (-r) := by rw [hKPK]
      _ = squeezingDiag ((-r) + (r + r) + (-r)) := by rw [← squeezingDiag_add, ← squeezingDiag_add]
      _ = 1 := by
            have h0 : (-r) + (r + r) + (-r) = 0 := by ext i; simp
            rw [h0, squeezingDiag_zero]
  have hA_eq : A = K * squeezingDiag r * L := by
    have hKKt : K * Kᵀ = 1 := (mem_orthogonalGroup_iff (A := K)).mp hK_orth
    calc A = (K * Kᵀ) * A := by rw [hKKt, Matrix.one_mul]
      _ = K * (squeezingDiag r * squeezingDiag (-r)) * Kᵀ * A := by
            rw [← squeezingDiag_add, add_neg_cancel, squeezingDiag_zero, Matrix.mul_one]
      _ = K * squeezingDiag r * L := by simp only [L, Matrix.mul_assoc]
  exact ⟨K, L, r, hK_symp, hK_orth, hL_symp, hL_orth, hr_nonneg, hr_anti, hA_eq⟩

/-- **Uniqueness of Bloch--Messiah Squeezing Parameters**: if `K₁, L₁, K₂, L₂` are orthogonal
matrices and `r₁, r₂ : Fin n → ℝ` are nonnegative antitone tuples with
`K₁ * squeezingDiag r₁ * L₁ = K₂ * squeezingDiag r₂ * L₂`, then `r₁ = r₂`. -/
theorem blochMessiah_squeezing_unique
    {K₁ L₁ K₂ L₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {r₁ r₂ : Fin n → ℝ}
    (hK₁ : K₁ ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ)
    (hL₁ : L₁ ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ)
    (hK₂ : K₂ ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ)
    (hL₂ : L₂ ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ)
    (hr₁ : ∀ i, 0 ≤ r₁ i) (hr₂ : ∀ i, 0 ≤ r₂ i)
    (hanti₁ : Antitone r₁) (hanti₂ : Antitone r₂)
    (heq : K₁ * squeezingDiag r₁ * L₁ = K₂ * squeezingDiag r₂ * L₂) :
    r₁ = r₂ := by
  have hgram : ∀ {K L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (r : Fin n → ℝ),
      K ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ →
      L ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ →
      ((K * squeezingDiag r * L) * (K * squeezingDiag r * L)ᵀ).charpoly =
        (squeezingDiag (r + r)).charpoly := by
    intro K L r hK hL
    have hLL : L * Lᵀ = 1 := (mem_orthogonalGroup_iff (A := L)).mp hL
    have hKtK : Kᵀ * K = 1 := (mem_orthogonalGroup_iff' (A := K)).mp hK
    have hprod : (K * squeezingDiag r * L) * (K * squeezingDiag r * L)ᵀ =
        K * squeezingDiag (r + r) * Kᵀ := by
      calc (K * squeezingDiag r * L) * (K * squeezingDiag r * L)ᵀ
          = K * squeezingDiag r * (L * Lᵀ) * squeezingDiag r * Kᵀ := by
              simp only [transpose_mul, squeezingDiag_transpose, Matrix.mul_assoc]
        _ = K * squeezingDiag (r + r) * Kᵀ := by
              simp only [hLL, Matrix.mul_one, squeezingDiag_add, Matrix.mul_assoc]
    rw [hprod, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hKtK, Matrix.one_mul]
  have hchar : (squeezingDiag (r₁ + r₁)).charpoly = (squeezingDiag (r₂ + r₂)).charpoly := by
    rw [← hgram r₁ hK₁ hL₁, ← hgram r₂ hK₂ hL₂, heq]
  let idxEquiv : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
    { toFun := fun k ↦ if hk : k.val < n then Sum.inl ⟨k.val, hk⟩
        else Sum.inr ⟨2 * n - 1 - k.val, by omega⟩
      invFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun i ↦ ⟨2 * n - 1 - i.val, by omega⟩)
      left_inv := fun k ↦ by
        by_cases hk : k.val < n
        · simp [hk]
        · simp only [hk, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega
      right_inv := by
        rintro (i | i)
        · simp [i.isLt]
        · have hnot : ¬ (2 * n - 1 - i.val < n) := by omega
          simp only [Sum.elim_inr, hnot, ↓reduceDIte, Sum.inr.injEq]; ext; dsimp; omega }
  let g (r : Fin n → ℝ) : Fin (2 * n) → ℝ :=
    Sum.elim (fun i ↦ Real.exp (2 * r i)) (fun i ↦ Real.exp (-2 * r i)) ∘ idxEquiv
  have hroots : ∀ r : Fin n → ℝ,
      (squeezingDiag (r + r)).charpoly.roots = Multiset.map (g r) Finset.univ.val := fun r ↦ by
    rw [squeezingDiag_eq_diagonal_sumElim, Matrix.charpoly_diagonal]
    have hsum : Sum.elim (fun i ↦ Real.exp ((r + r) i)) (fun i ↦ Real.exp (-(r + r) i)) =
        Sum.elim (fun i ↦ Real.exp (2 * r i)) (fun i ↦ Real.exp (-2 * r i)) := by
      ext (i | i) <;> simp [two_mul, neg_mul]
    rw [hsum]
    set f := Sum.elim (fun i ↦ Real.exp (2 * r i)) (fun i ↦ Real.exp (-2 * r i))
    have hne : (∏ x : Fin n ⊕ Fin n, (X - C (f x))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x _ ↦ Polynomial.X_sub_C_ne_zero (f x)
    rw [Polynomial.roots_prod (fun x : Fin n ⊕ Fin n ↦ X - C (f x)) Finset.univ hne]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have huniv : Finset.univ.val.map idxEquiv = (Finset.univ : Finset (Fin n ⊕ Fin n)).val := by
      simpa only [Finset.map_val, Equiv.coe_toEmbedding] using
        congrArg Finset.val (Finset.map_univ_equiv idxEquiv)
    rw [← huniv, Multiset.map_map]
  have hg_anti : ∀ {r : Fin n → ℝ}, (∀ i, 0 ≤ r i) → Antitone r → Antitone (g r) := by
    intro r hr hanti k₁ k₂ hk
    by_cases hk₁ : k₁.val < n <;> by_cases hk₂ : k₂.val < n
    · simp only [g, Function.comp_apply, idxEquiv, Equiv.coe_fn_mk, hk₁, hk₂, ↓reduceDIte,
        Sum.elim_inl, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (hanti (Fin.mk_le_mk.mpr hk)) zero_le_two
    · simp only [g, Function.comp_apply, idxEquiv, Equiv.coe_fn_mk, hk₁, hk₂, ↓reduceDIte,
        Sum.elim_inl, Sum.elim_inr, Real.exp_le_exp]
      linarith [hr ⟨2 * n - 1 - k₂.val, by omega⟩, hr ⟨k₁.val, hk₁⟩]
    · omega
    · simp only [g, Function.comp_apply, idxEquiv, Equiv.coe_fn_mk, hk₁, hk₂, ↓reduceDIte,
        Sum.elim_inr, Real.exp_le_exp]
      have hle : (⟨2 * n - 1 - k₂.val, by omega⟩ : Fin n) ≤ ⟨2 * n - 1 - k₁.val, by omega⟩ :=
        Fin.mk_le_mk.mpr (by omega)
      linarith [hanti hle]
  have hg_eq : g r₁ = g r₂ :=
    eq_of_antitone_of_multiset_map_eq (hg_anti hr₁ hanti₁) (hg_anti hr₂ hanti₂)
      (by rw [← hroots r₁, ← hroots r₂, hchar])
  ext i
  have hi := congrFun hg_eq ⟨i.val, by omega⟩
  simp only [g, Function.comp_apply, idxEquiv, Equiv.coe_fn_mk, i.isLt, ↓reduceDIte,
    Sum.elim_inl, Fin.eta] at hi
  linarith [Real.exp_injective hi]

/-- The canonical nonnegative antitone squeezing parameters `r : Fin n → ℝ` of a real symplectic
matrix `A ∈ Matrix.symplecticGroup (Fin n) ℝ` in its Bloch--Messiah decomposition. -/
def symplecticSqueezing {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A ∈ Matrix.symplecticGroup (Fin n) ℝ) : Fin n → ℝ :=
  (exists_blochMessiah hA).choose_spec.choose_spec.choose

/-- Every Bloch--Messiah squeezing parameter is nonnegative. -/
theorem symplecticSqueezing_nonneg {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A ∈ Matrix.symplecticGroup (Fin n) ℝ) (i : Fin n) :
    0 ≤ symplecticSqueezing hA i :=
  (exists_blochMessiah hA).choose_spec.choose_spec.choose_spec.2.2.2.2.1 i

/-- The Bloch--Messiah squeezing parameters are sorted in antitone (nonincreasing) order. -/
theorem symplecticSqueezing_antitone {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    Antitone (symplecticSqueezing hA) :=
  (exists_blochMessiah hA).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1

/-- Canonical Bloch--Messiah factorization `A = K * squeezingDiag (symplecticSqueezing hA) * L`
with orthogonal symplectic factors `K` and `L`. -/
theorem exists_blochMessiah_symplecticSqueezing {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    ∃ K L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      K ∈ Matrix.symplecticGroup (Fin n) ℝ ∧
      K ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ ∧
      L ∈ Matrix.symplecticGroup (Fin n) ℝ ∧
      L ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ ∧
      A = K * squeezingDiag (symplecticSqueezing hA) * L := by
  let h := (exists_blochMessiah hA).choose_spec.choose_spec.choose_spec
  exact ⟨_, _, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Uniqueness characterization of `Matrix.symplecticSqueezing`: if `A = K * squeezingDiag r * L`
with `K, L` orthogonal and `r` nonnegative antitone, then `symplecticSqueezing hA = r`. -/
theorem symplecticSqueezing_eq_of_blochMessiah
    {A K L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {r : Fin n → ℝ}
    (hA : A ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hK : K ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ)
    (hL : L ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ)
    (hr : ∀ i, 0 ≤ r i) (hanti : Antitone r)
    (heq : A = K * squeezingDiag r * L) :
    symplecticSqueezing hA = r := by
  obtain ⟨K₀, L₀, _, hK₀, _, hL₀, hA₀⟩ := exists_blochMessiah_symplecticSqueezing hA
  exact blochMessiah_squeezing_unique hK₀ hL₀ hK hL
    (symplecticSqueezing_nonneg hA) hr (symplecticSqueezing_antitone hA) hanti
    (hA₀.symm.trans heq)

/-- Proof irrelevance / congruence for `Matrix.symplecticSqueezing`. -/
theorem symplecticSqueezing_congr {A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (h : A = B) (hA : A ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hB : B ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    symplecticSqueezing hA = symplecticSqueezing hB := by
  subst h; rfl

/-- The identity symplectic matrix has zero squeezing parameters. -/
@[simp]
theorem symplecticSqueezing_one
    (h1 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    symplecticSqueezing h1 = 0 :=
  symplecticSqueezing_eq_of_blochMessiah h1 (Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ).one_mem
    (Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ).one_mem (fun _ ↦ le_rfl) antitone_const
    (by simp)

/-- On `squeezingDiag r` with nonnegative antitone `r`, `symplecticSqueezing` recovers `r`. -/
@[simp]
theorem symplecticSqueezing_squeezingDiag {r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hanti : Antitone r) :
    symplecticSqueezing (squeezingDiag_mem_symplecticGroup r) = r :=
  symplecticSqueezing_eq_of_blochMessiah (squeezingDiag_mem_symplecticGroup r)
    (Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ).one_mem
    (Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ).one_mem hr hanti (by simp)

/-- Left multiplication by an orthogonal symplectic matrix preserves `symplecticSqueezing`. -/
@[simp]
theorem symplecticSqueezing_mul_left
    {U A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hUO : U ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ)
    (hA : A ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hUA : U * A ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    symplecticSqueezing hUA = symplecticSqueezing hA := by
  obtain ⟨K, L, _, hKO, _, hLO, hA_eq⟩ := exists_blochMessiah_symplecticSqueezing hA
  refine symplecticSqueezing_eq_of_blochMessiah hUA
    ((Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ).mul_mem hUO hKO) hLO
    (symplecticSqueezing_nonneg hA) (symplecticSqueezing_antitone hA) ?_
  conv_lhs => rw [hA_eq]
  simp only [Matrix.mul_assoc]

/-- Right multiplication by an orthogonal symplectic matrix preserves `symplecticSqueezing`. -/
@[simp]
theorem symplecticSqueezing_mul_right
    {A U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hUO : U ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ)
    (hAU : A * U ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    symplecticSqueezing hAU = symplecticSqueezing hA := by
  obtain ⟨K, L, _, hKO, _, hLO, hA_eq⟩ := exists_blochMessiah_symplecticSqueezing hA
  refine symplecticSqueezing_eq_of_blochMessiah hAU hKO
    ((Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ).mul_mem hLO hUO)
    (symplecticSqueezing_nonneg hA) (symplecticSqueezing_antitone hA) ?_
  conv_lhs => rw [hA_eq]
  simp only [Matrix.mul_assoc]

/-- Matrix transposition preserves `symplecticSqueezing`. -/
@[simp]
theorem symplecticSqueezing_transpose {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hAT : Aᵀ ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    symplecticSqueezing hAT = symplecticSqueezing hA := by
  obtain ⟨K, L, _, hKO, _, hLO, hA_eq⟩ := exists_blochMessiah_symplecticSqueezing hA
  refine symplecticSqueezing_eq_of_blochMessiah hAT
    (transpose_mem_orthogonalGroup hLO) (transpose_mem_orthogonalGroup hKO)
    (symplecticSqueezing_nonneg hA) (symplecticSqueezing_antitone hA) ?_
  calc Aᵀ = (K * squeezingDiag (symplecticSqueezing hA) * L)ᵀ := by conv_lhs => rw [hA_eq]
    _ = Lᵀ * squeezingDiag (symplecticSqueezing hA) * Kᵀ := by
          simp only [transpose_mul, squeezingDiag_transpose, Matrix.mul_assoc]

/-- Matrix inversion preserves `symplecticSqueezing`. -/
@[simp]
theorem symplecticSqueezing_inv {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hAinv : A⁻¹ ∈ Matrix.symplecticGroup (Fin n) ℝ) :
    symplecticSqueezing hAinv = symplecticSqueezing hA := by
  obtain ⟨K, L, _, hKO, _, hLO, hA_eq⟩ := exists_blochMessiah_symplecticSqueezing hA
  set r := symplecticSqueezing hA
  have hJ_conj : (symplecticJ n)ᵀ * squeezingDiag r * symplecticJ n = squeezingDiag (-r) := by
    rw [symplecticJ_def, squeezingDiag_def, squeezingDiag_def, fromBlocks_transpose,
      fromBlocks_multiply, fromBlocks_multiply]
    simp
  have hinv_eq : A⁻¹ = (Lᵀ * (symplecticJ n)ᵀ) * squeezingDiag r * (symplecticJ n * Kᵀ) := by
    refine Matrix.inv_eq_right_inv ?_
    have hLL : L * Lᵀ = 1 := (mem_orthogonalGroup_iff (A := L)).mp hLO
    have hKK : K * Kᵀ = 1 := (mem_orthogonalGroup_iff (A := K)).mp hKO
    calc A * ((Lᵀ * (symplecticJ n)ᵀ) * squeezingDiag r * (symplecticJ n * Kᵀ))
        = K * squeezingDiag r * (L * Lᵀ) * ((symplecticJ n)ᵀ * squeezingDiag r * symplecticJ n) *
            Kᵀ := by
              rw [hA_eq]; simp only [Matrix.mul_assoc]
      _ = K * (squeezingDiag r * squeezingDiag (-r)) * Kᵀ := by
            rw [hLL, Matrix.mul_one, hJ_conj]; simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [← squeezingDiag_add, add_neg_cancel, squeezingDiag_zero, Matrix.mul_one, hKK]
  have hJO : symplecticJ n ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ :=
    symplecticJ_mem_orthogonalGroup n
  exact symplecticSqueezing_eq_of_blochMessiah hAinv
    ((Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ).mul_mem (transpose_mem_orthogonalGroup hLO)
      (transpose_mem_orthogonalGroup hJO))
    ((Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ).mul_mem hJO (transpose_mem_orthogonalGroup hKO))
    (symplecticSqueezing_nonneg hA) (symplecticSqueezing_antitone hA) hinv_eq

private lemma symplecticSqueezing_eq_of_mul_transpose_eq
    {A₁ A₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA₁ : A₁ ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hA₂ : A₂ ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (heq : A₁ * A₁ᵀ = A₂ * A₂ᵀ) :
    symplecticSqueezing hA₁ = symplecticSqueezing hA₂ := by
  obtain ⟨K₁, L₁, _, hK₁, _, hL₁, h₁⟩ := exists_blochMessiah_symplecticSqueezing hA₁
  obtain ⟨K₂, L₂, _, hK₂, _, hL₂, h₂⟩ := exists_blochMessiah_symplecticSqueezing hA₂
  set r₁ := symplecticSqueezing hA₁
  set r₂ := symplecticSqueezing hA₂
  have hLL₁ : L₁ * L₁ᵀ = 1 := (mem_orthogonalGroup_iff (A := L₁)).mp hL₁
  have hLL₂ : L₂ * L₂ᵀ = 1 := (mem_orthogonalGroup_iff (A := L₂)).mp hL₂
  have hsq : K₁ * squeezingDiag (r₁ + r₁) * K₁ᵀ = K₂ * squeezingDiag (r₂ + r₂) * K₂ᵀ := by
    calc K₁ * squeezingDiag (r₁ + r₁) * K₁ᵀ
        = (K₁ * squeezingDiag r₁ * L₁) * (K₁ * squeezingDiag r₁ * L₁)ᵀ := by
            simp only [transpose_mul, squeezingDiag_transpose, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc L₁ L₁ᵀ, hLL₁, Matrix.one_mul,
              ← Matrix.mul_assoc _ (squeezingDiag r₁) K₁ᵀ, ← squeezingDiag_add]
      _ = (K₂ * squeezingDiag r₂ * L₂) * (K₂ * squeezingDiag r₂ * L₂)ᵀ := by rw [← h₁, ← h₂, heq]
      _ = K₂ * squeezingDiag (r₂ + r₂) * K₂ᵀ := by
            simp only [transpose_mul, squeezingDiag_transpose, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc L₂ L₂ᵀ, hLL₂, Matrix.one_mul,
              ← Matrix.mul_assoc _ (squeezingDiag r₂) K₂ᵀ, ← squeezingDiag_add]
  have hrr := blochMessiah_squeezing_unique hK₁ (transpose_mem_orthogonalGroup hK₁)
    hK₂ (transpose_mem_orthogonalGroup hK₂)
    (fun i ↦ add_nonneg (symplecticSqueezing_nonneg hA₁ i) (symplecticSqueezing_nonneg hA₁ i))
    (fun i ↦ add_nonneg (symplecticSqueezing_nonneg hA₂ i) (symplecticSqueezing_nonneg hA₂ i))
    (fun _ _ hij ↦ add_le_add (symplecticSqueezing_antitone hA₁ hij)
      (symplecticSqueezing_antitone hA₁ hij))
    (fun _ _ hij ↦ add_le_add (symplecticSqueezing_antitone hA₂ hij)
      (symplecticSqueezing_antitone hA₂ hij)) hsq
  ext i
  have hi : r₁ i + r₁ i = r₂ i + r₂ i := congrFun hrr i
  linarith

end BlochMessiah

/-! ### 3. Williamson Congruence Stabilizer and Positive-Definite Squeezing Parameters -/

section WilliamsonStabilizer

variable {n : ℕ}

private def permBlock (σ : Equiv.Perm (Fin n)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm id) 0 0
    ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm id)

private lemma permBlock_orth_submatrix (σ : Equiv.Perm (Fin n)) :
    ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm id)ᵀ *
      ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm id) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j <;> simp [hij]
  · intro k _ hk
    have hne : σ.symm k ≠ i := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
    simp [hne]
  · simp

private lemma permBlock_mul_transpose_submatrix (σ : Equiv.Perm (Fin n)) :
    ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm id) *
      ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm id)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hij.symm, σ.symm.injective.eq_iff]
  · intro k _ hk; simp [show σ.symm i ≠ k from fun h ↦ hk h.symm]
  · simp

private lemma permBlock_mem_symplecticGroup' (σ : Equiv.Perm (Fin n)) :
    permBlock σ ∈ Matrix.symplecticGroup (Fin n) ℝ :=
  SymplecticGroup.fromBlocks_diagonal_mem (permBlock_orth_submatrix σ)

private lemma permBlock_mul_transpose (σ : Equiv.Perm (Fin n)) :
    permBlock σ * (permBlock σ)ᵀ = 1 := by
  rw [permBlock, fromBlocks_transpose, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, transpose_zero,
    permBlock_mul_transpose_submatrix, fromBlocks_one]

private lemma permBlock_mul_williamsonDiag_mul_transpose (σ : Equiv.Perm (Fin n))
    (d : Fin n → ℝ) :
    permBlock σ * williamsonDiag (d ∘ σ) * (permBlock σ)ᵀ = williamsonDiag d := by
  have hdiag : ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm id) * diagonal (d ∘ σ) *
      ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ.symm id)ᵀ = diagonal d := by
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
      diagonal_apply, Function.comp_apply]
    rw [Finset.sum_eq_single (σ.symm j)]
    · rw [Finset.sum_eq_single (σ.symm i)]
      · rcases eq_or_ne i j with rfl | hij
        · simp
        · simp [hij, σ.symm.injective.eq_iff]
      · intro k _ hk; simp [show σ.symm i ≠ k from fun h ↦ hk h.symm]
      · simp
    · intro l _ hl; simp [show σ.symm j ≠ l from fun h ↦ hl h.symm]
    · simp
  rw [permBlock, williamsonDiag_def, williamsonDiag_def, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, transpose_zero, hdiag]

/-- **Williamson Congruence Stabilizer**: if `A₁, A₂ ∈ Matrix.symplecticGroup (Fin n) ℝ` and
strictly positive tuples `d₁, d₂ : Fin n → ℝ` satisfy
`A₁ * williamsonDiag d₁ * A₁ᵀ = A₂ * williamsonDiag d₂ * A₂ᵀ`, then `A₁ * A₁ᵀ = A₂ * A₂ᵀ`
(equivalently, `A₁⁻¹ * A₂` is orthogonal as well as symplectic). -/
theorem williamson_mul_transpose_eq_of_eq
    {A₁ A₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {d₁ d₂ : Fin n → ℝ}
    (hA₁ : A₁ ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hA₂ : A₂ ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ i, 0 < d₂ i)
    (heq : A₁ * williamsonDiag d₁ * A₁ᵀ = A₂ * williamsonDiag d₂ * A₂ᵀ) :
    A₁ * A₁ᵀ = A₂ * A₂ᵀ := by
  set σ₁ := Tuple.sort d₁
  set σ₂ := Tuple.sort d₂
  set B₁ := A₁ * permBlock σ₁
  set B₂ := A₂ * permBlock σ₂
  set e₁ : Fin n → ℝ := d₁ ∘ σ₁
  set e₂ : Fin n → ℝ := d₂ ∘ σ₂
  have hB₁ : B₁ ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    (Matrix.symplecticGroup (Fin n) ℝ).mul_mem hA₁ (permBlock_mem_symplecticGroup' σ₁)
  have hB₂ : B₂ ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    (Matrix.symplecticGroup (Fin n) ℝ).mul_mem hA₂ (permBlock_mem_symplecticGroup' σ₂)
  have hB₁_gram : B₁ * B₁ᵀ = A₁ * A₁ᵀ := by
    calc (A₁ * permBlock σ₁) * (A₁ * permBlock σ₁)ᵀ
        = A₁ * (permBlock σ₁ * (permBlock σ₁)ᵀ) * A₁ᵀ := by
            simp only [transpose_mul, Matrix.mul_assoc]
      _ = A₁ * A₁ᵀ := by rw [permBlock_mul_transpose, Matrix.mul_one]
  have hB₂_gram : B₂ * B₂ᵀ = A₂ * A₂ᵀ := by
    calc (A₂ * permBlock σ₂) * (A₂ * permBlock σ₂)ᵀ
        = A₂ * (permBlock σ₂ * (permBlock σ₂)ᵀ) * A₂ᵀ := by
            simp only [transpose_mul, Matrix.mul_assoc]
      _ = A₂ * A₂ᵀ := by rw [permBlock_mul_transpose, Matrix.mul_one]
  have hBeq : B₁ * williamsonDiag e₁ * B₁ᵀ = B₂ * williamsonDiag e₂ * B₂ᵀ := by
    have h₁ : B₁ * williamsonDiag e₁ * B₁ᵀ = A₁ * williamsonDiag d₁ * A₁ᵀ := by
      calc (A₁ * permBlock σ₁) * williamsonDiag e₁ * (A₁ * permBlock σ₁)ᵀ
          = A₁ * (permBlock σ₁ * williamsonDiag (d₁ ∘ σ₁) * (permBlock σ₁)ᵀ) * A₁ᵀ := by
              simp only [e₁, transpose_mul, Matrix.mul_assoc]
        _ = A₁ * williamsonDiag d₁ * A₁ᵀ := by rw [permBlock_mul_williamsonDiag_mul_transpose]
    have h₂ : B₂ * williamsonDiag e₂ * B₂ᵀ = A₂ * williamsonDiag d₂ * A₂ᵀ := by
      calc (A₂ * permBlock σ₂) * williamsonDiag e₂ * (A₂ * permBlock σ₂)ᵀ
          = A₂ * (permBlock σ₂ * williamsonDiag (d₂ ∘ σ₂) * (permBlock σ₂)ᵀ) * A₂ᵀ := by
              simp only [e₂, transpose_mul, Matrix.mul_assoc]
        _ = A₂ * williamsonDiag d₂ * A₂ᵀ := by rw [permBlock_mul_williamsonDiag_mul_transpose]
    rw [h₁, h₂, heq]
  have huB₁ : IsUnit B₁.det := isUnit_det_of_mem_symplecticGroup' hB₁
  have huB₂ : IsUnit B₂.det := isUnit_det_of_mem_symplecticGroup' hB₂
  have he_eq : e₁ = e₂ := by
    set Γ := B₁ * williamsonDiag e₁ * B₁ᵀ
    have hN₁ : (B₁⁻¹)ᵀ ∈ Matrix.symplecticGroup (Fin n) ℝ :=
      SymplecticGroup.transpose_mem (inv_mem_symplecticGroup' hB₁)
    have hN₂ : (B₂⁻¹)ᵀ ∈ Matrix.symplecticGroup (Fin n) ℝ :=
      SymplecticGroup.transpose_mem (inv_mem_symplecticGroup' hB₂)
    have hΓ₁ : ((B₁⁻¹)ᵀ)ᵀ * Γ * (B₁⁻¹)ᵀ = williamsonDiag e₁ := by
      rw [transpose_transpose]
      calc B₁⁻¹ * (B₁ * williamsonDiag e₁ * B₁ᵀ) * (B₁⁻¹)ᵀ
          = (B₁⁻¹ * B₁) * williamsonDiag e₁ * (B₁⁻¹ * B₁)ᵀ := by
              simp only [transpose_mul, Matrix.mul_assoc]
        _ = williamsonDiag e₁ := by
              rw [Matrix.nonsing_inv_mul B₁ huB₁, transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hΓ₂ : ((B₂⁻¹)ᵀ)ᵀ * Γ * (B₂⁻¹)ᵀ = williamsonDiag e₂ := by
      rw [transpose_transpose, show Γ = B₂ * williamsonDiag e₂ * B₂ᵀ from hBeq]
      calc B₂⁻¹ * (B₂ * williamsonDiag e₂ * B₂ᵀ) * (B₂⁻¹)ᵀ
          = (B₂⁻¹ * B₂) * williamsonDiag e₂ * (B₂⁻¹ * B₂)ᵀ := by
              simp only [transpose_mul, Matrix.mul_assoc]
        _ = williamsonDiag e₂ := by
              rw [Matrix.nonsing_inv_mul B₂ huB₂, transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact williamsonDiag_unique hN₁ hN₂ (fun i ↦ hd₁ (σ₁ i)) (fun i ↦ hd₂ (σ₂ i))
      (Tuple.monotone_sort d₁) (Tuple.monotone_sort d₂) hΓ₁ hΓ₂
  set e := e₁
  have he_pos : ∀ i, 0 < e i := fun i ↦ hd₁ (σ₁ i)
  set M := B₁⁻¹ * B₂
  have hM_symp : M ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    (Matrix.symplecticGroup (Fin n) ℝ).mul_mem (inv_mem_symplecticGroup' hB₁) hB₂
  have hB₂_eq : B₂ = B₁ * M := by
    simp only [M, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B₁ huB₁, Matrix.one_mul]
  have hMeM : M * williamsonDiag e * Mᵀ = williamsonDiag e := by
    calc M * williamsonDiag e * Mᵀ
        = B₁⁻¹ * (B₂ * williamsonDiag e₂ * B₂ᵀ) * (B₁⁻¹)ᵀ := by
            simp only [M, e, he_eq, transpose_mul, Matrix.mul_assoc]
      _ = B₁⁻¹ * (B₁ * williamsonDiag e * B₁ᵀ) * (B₁⁻¹)ᵀ := by rw [← hBeq]
      _ = (B₁⁻¹ * B₁) * williamsonDiag e * (B₁⁻¹ * B₁)ᵀ := by
            simp only [transpose_mul, Matrix.mul_assoc]
      _ = williamsonDiag e := by
            rw [Matrix.nonsing_inv_mul B₁ huB₁, transpose_one, Matrix.one_mul, Matrix.mul_one]
  set s : Fin n → ℝ := fun i ↦ Real.sqrt (e i)
  set sinv : Fin n → ℝ := fun i ↦ (Real.sqrt (e i))⁻¹
  have hs_ne : ∀ i, s i ≠ 0 := fun i ↦ (Real.sqrt_pos.mpr (he_pos i)).ne'
  have hs_sq : williamsonDiag s * williamsonDiag s = williamsonDiag e := by
    rw [williamsonDiag_mul]
    exact congrArg williamsonDiag (funext fun i ↦ Real.mul_self_sqrt (he_pos i).le)
  have hssinv : williamsonDiag s * williamsonDiag sinv = 1 := by
    rw [williamsonDiag_mul]
    have h1 : (fun i ↦ s i * sinv i) = fun _ ↦ 1 := funext fun i ↦ mul_inv_cancel₀ (hs_ne i)
    rw [h1, williamsonDiag_one]
  have hsinvs : williamsonDiag sinv * williamsonDiag s = 1 := by
    rw [williamsonDiag_mul]
    have h1 : (fun i ↦ sinv i * s i) = fun _ ↦ 1 := funext fun i ↦ inv_mul_cancel₀ (hs_ne i)
    rw [h1, williamsonDiag_one]
  have hsinv_sq : williamsonDiag sinv * williamsonDiag sinv =
      williamsonDiag (fun i ↦ (e i)⁻¹) := by
    rw [williamsonDiag_mul]
    refine congrArg williamsonDiag (funext fun i ↦ ?_)
    rw [← mul_inv, Real.mul_self_sqrt (he_pos i).le]
  set U := williamsonDiag sinv * M * williamsonDiag s
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
    rw [mem_orthogonalGroup_iff]
    calc (williamsonDiag sinv * M * williamsonDiag s) *
          (williamsonDiag sinv * M * williamsonDiag s)ᵀ
        = williamsonDiag sinv * (M * (williamsonDiag s * williamsonDiag s) * Mᵀ) *
            williamsonDiag sinv := by
              simp only [transpose_mul, williamsonDiag_transpose, Matrix.mul_assoc]
      _ = williamsonDiag sinv * williamsonDiag e * williamsonDiag sinv := by rw [hs_sq, hMeM]
      _ = williamsonDiag sinv * williamsonDiag s *
            (williamsonDiag s * williamsonDiag sinv) := by
              rw [← hs_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hsinvs, hssinv, Matrix.mul_one]
  have hM_eq_U : M = williamsonDiag s * U * williamsonDiag sinv := by
    simp only [U, ← Matrix.mul_assoc, hssinv, Matrix.one_mul]
    rw [Matrix.mul_assoc, hssinv, Matrix.mul_one]
  set X := williamsonDiag (fun i ↦ (e i)⁻¹) * symplecticJ n
  have hUX : U * X = X * U := by
    have hMJ : M * symplecticJ n * Mᵀ = symplecticJ n :=
      mem_symplecticGroup_iff_mul_symplecticJ_mul_transpose.mp hM_symp
    rw [hM_eq_U] at hMJ
    have hinner : williamsonDiag sinv * symplecticJ n * williamsonDiag sinv = X := by
      rw [Matrix.mul_assoc (williamsonDiag sinv),
        ← (commute_williamsonDiag_symplecticJ sinv).eq, ← Matrix.mul_assoc, hsinv_sq]
    have hMJ' : williamsonDiag s * U * X * Uᵀ * williamsonDiag s = symplecticJ n := by
      calc williamsonDiag s * U * X * Uᵀ * williamsonDiag s
          = (williamsonDiag s * U * williamsonDiag sinv) * symplecticJ n *
              (williamsonDiag s * U * williamsonDiag sinv)ᵀ := by
                rw [← hinner]
                simp only [transpose_mul, williamsonDiag_transpose, Matrix.mul_assoc]
        _ = symplecticJ n := hMJ
    have hUtU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' (A := U)).mp hU_orth
    calc U * X
        = (williamsonDiag sinv * williamsonDiag s) * U * X * (Uᵀ * U) := by
            rw [hsinvs, hUtU, Matrix.one_mul, Matrix.mul_one]
      _ = (williamsonDiag sinv * williamsonDiag s) * U * X *
            (Uᵀ * (williamsonDiag s * williamsonDiag sinv) * U) := by
            rw [hssinv, Matrix.mul_one]
      _ = williamsonDiag sinv * (williamsonDiag s * U * X * Uᵀ * williamsonDiag s) *
            williamsonDiag sinv * U := by
            simp only [Matrix.mul_assoc]
      _ = williamsonDiag sinv * symplecticJ n * williamsonDiag sinv * U := by rw [hMJ']
      _ = X * U := by rw [hinner]
  have hUX_sq : U * williamsonDiag (fun i ↦ (e i)⁻¹ ^ 2) =
      williamsonDiag (fun i ↦ (e i)⁻¹ ^ 2) * U := by
    have hUX2 : U * (X * X) = (X * X) * U := (show Commute U X from hUX).mul_right hUX
    have hX2 : X * X = -williamsonDiag (fun i ↦ (e i)⁻¹ ^ 2) := by
      have hc := (commute_williamsonDiag_symplecticJ (fun i ↦ (e i)⁻¹)).eq
      calc williamsonDiag (fun i ↦ (e i)⁻¹) * symplecticJ n *
            (williamsonDiag (fun i ↦ (e i)⁻¹) * symplecticJ n)
          = williamsonDiag (fun i ↦ (e i)⁻¹) *
              (symplecticJ n * williamsonDiag (fun i ↦ (e i)⁻¹)) * symplecticJ n := by
                simp only [Matrix.mul_assoc]
        _ = (williamsonDiag (fun i ↦ (e i)⁻¹) * williamsonDiag (fun i ↦ (e i)⁻¹)) *
              (symplecticJ n * symplecticJ n) := by
                rw [← hc]; simp only [Matrix.mul_assoc]
        _ = -williamsonDiag (fun i ↦ (e i)⁻¹ ^ 2) := by
              rw [williamsonDiag_mul, symplecticJ_mul_symplecticJ, Matrix.mul_neg, Matrix.mul_one]
              simp [sq]
    rw [hX2, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at hUX2
    exact hUX2
  have hUs : U * williamsonDiag s = williamsonDiag s * U := by
    rw [williamsonDiag_eq_diagonal_sumElim] at hUX_sq ⊢
    ext x y
    have hxy := congrFun (congrFun hUX_sq x) y
    simp only [mul_diagonal, diagonal_mul] at hxy ⊢
    by_cases hU0 : U x y = 0
    · simp [hU0]
    · have hex : ∀ z : Fin n ⊕ Fin n, 0 < Sum.elim e e z := fun z ↦ Sum.casesOn z he_pos he_pos
      have hg_sum : ∀ z : Fin n ⊕ Fin n,
          Sum.elim (fun i ↦ (e i)⁻¹ ^ 2) (fun i ↦ (e i)⁻¹ ^ 2) z = (Sum.elim e e z)⁻¹ ^ 2 :=
        fun z ↦ by cases z <;> rfl
      have hs_sum : ∀ z : Fin n ⊕ Fin n, Sum.elim s s z = Real.sqrt (Sum.elim e e z) :=
        fun z ↦ by cases z <;> rfl
      rw [mul_comm (Sum.elim _ _ x) (U x y)] at hxy
      have hgez := mul_left_cancel₀ hU0 hxy
      rw [hg_sum, hg_sum] at hgez
      have hinv_eq : (Sum.elim e e y)⁻¹ = (Sum.elim e e x)⁻¹ :=
        (sq_eq_sq₀ (inv_nonneg.mpr (hex y).le) (inv_nonneg.mpr (hex x).le)).mp hgez
      rw [hs_sum, hs_sum, _root_.inv_inj.mp hinv_eq, mul_comm]
  have hMU : M = U := by rw [hM_eq_U, ← hUs, Matrix.mul_assoc, hssinv, Matrix.mul_one]
  have hMMt : M * Mᵀ = 1 := by rw [hMU]; exact (mem_orthogonalGroup_iff (A := U)).mp hU_orth
  rw [← hB₁_gram, ← hB₂_gram, hB₂_eq]
  symm
  calc (B₁ * M) * (B₁ * M)ᵀ = B₁ * (M * Mᵀ) * B₁ᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = B₁ * B₁ᵀ := by rw [hMMt, Matrix.mul_one]

/-- The canonical nonnegative antitone squeezing parameters `r : Fin n → ℝ` of a `2n × 2n` real
positive definite matrix `Γ`, defined as the Bloch--Messiah squeezing spectrum of its Williamson
congruence matrix `hΓ.williamsonMatrix`. -/
def PosDef.squeezingParams {Γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hΓ : Γ.PosDef) : Fin n → ℝ :=
  symplecticSqueezing hΓ.williamsonMatrix_mem_symplecticGroup

/-- Definitional unfolding of `Matrix.PosDef.squeezingParams`. -/
theorem PosDef.squeezingParams_def {Γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hΓ : Γ.PosDef) :
    hΓ.squeezingParams = symplecticSqueezing hΓ.williamsonMatrix_mem_symplecticGroup := by
  rw [PosDef.squeezingParams]

/-- Every squeezing parameter of a positive definite matrix is nonnegative. -/
theorem PosDef.squeezingParams_nonneg {Γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hΓ : Γ.PosDef) (i : Fin n) :
    0 ≤ hΓ.squeezingParams i :=
  symplecticSqueezing_nonneg hΓ.williamsonMatrix_mem_symplecticGroup i

/-- The squeezing parameters of a positive definite matrix are antitone (nonincreasing). -/
theorem PosDef.squeezingParams_antitone {Γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hΓ : Γ.PosDef) :
    Antitone hΓ.squeezingParams :=
  symplecticSqueezing_antitone hΓ.williamsonMatrix_mem_symplecticGroup

/-- Proof irrelevance / congruence for `Matrix.PosDef.squeezingParams`. -/
theorem PosDef.squeezingParams_congr
    {Γ₁ Γ₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : Γ₁ = Γ₂)
    (h₁ : Γ₁.PosDef) (h₂ : Γ₂.PosDef) :
    h₁.squeezingParams = h₂.squeezingParams := by
  subst h; rfl

private lemma posDef_eq_inv_transpose_williamsonMatrix
    {Γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hΓ : Γ.PosDef) :
    Γ = (hΓ.williamsonMatrix⁻¹)ᵀ * williamsonDiag hΓ.symplecticEigenvalues *
      hΓ.williamsonMatrix⁻¹ := by
  set W := hΓ.williamsonMatrix
  have hWW : W * W⁻¹ = 1 :=
    Matrix.mul_nonsing_inv W
      (isUnit_det_of_mem_symplecticGroup' hΓ.williamsonMatrix_mem_symplecticGroup)
  calc Γ = (W * W⁻¹)ᵀ * Γ * (W * W⁻¹) := by
        rw [hWW, transpose_one, Matrix.one_mul, Matrix.mul_one]
    _ = (W⁻¹)ᵀ * (Wᵀ * Γ * W) * W⁻¹ := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = (W⁻¹)ᵀ * williamsonDiag hΓ.symplecticEigenvalues * W⁻¹ := by
        rw [hΓ.transpose_williamsonMatrix_mul_mul]

private lemma squeezingParams_eq_symplecticSqueezing_inv_transpose
    {Γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hΓ : Γ.PosDef) :
    hΓ.squeezingParams =
      symplecticSqueezing
        (SymplecticGroup.transpose_mem
          (inv_mem_symplecticGroup' hΓ.williamsonMatrix_mem_symplecticGroup)) := by
  have hWinv := inv_mem_symplecticGroup' hΓ.williamsonMatrix_mem_symplecticGroup
  have hWT := SymplecticGroup.transpose_mem hWinv
  rw [PosDef.squeezingParams_def, ← symplecticSqueezing_inv
    hΓ.williamsonMatrix_mem_symplecticGroup hWinv,
    ← symplecticSqueezing_transpose hWinv hWT]

/-- **Joint Williamson--Bloch--Messiah Decomposition**: every `2n × 2n` real positive definite
matrix `Γ` factors as
`Γ = K * squeezingDiag r * L * williamsonDiag d * Lᵀ * squeezingDiag r * Kᵀ`
with orthogonal symplectic `K, L`, `r = hΓ.squeezingParams`, and `d = hΓ.symplecticEigenvalues`. -/
theorem PosDef.exists_williamson_blochMessiah
    {Γ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hΓ : Γ.PosDef) :
    ∃ K L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      K ∈ Matrix.symplecticGroup (Fin n) ℝ ∧
      K ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ ∧
      L ∈ Matrix.symplecticGroup (Fin n) ℝ ∧
      L ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ ∧
      Γ = K * squeezingDiag hΓ.squeezingParams * L * williamsonDiag hΓ.symplecticEigenvalues *
        Lᵀ * squeezingDiag hΓ.squeezingParams * Kᵀ := by
  have hS : (hΓ.williamsonMatrix⁻¹)ᵀ ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    SymplecticGroup.transpose_mem
      (inv_mem_symplecticGroup' hΓ.williamsonMatrix_mem_symplecticGroup)
  obtain ⟨K, L, hKS, hKO, hLS, hLO, hS_eq⟩ := exists_blochMessiah_symplecticSqueezing hS
  rw [← squeezingParams_eq_symplecticSqueezing_inv_transpose hΓ] at hS_eq
  refine ⟨K, L, hKS, hKO, hLS, hLO, ?_⟩
  have hΓ_eq := posDef_eq_inv_transpose_williamsonMatrix hΓ
  have hST : hΓ.williamsonMatrix⁻¹ = Lᵀ * squeezingDiag hΓ.squeezingParams * Kᵀ := by
    calc hΓ.williamsonMatrix⁻¹ = ((hΓ.williamsonMatrix⁻¹)ᵀ)ᵀ := (transpose_transpose _).symm
      _ = (K * squeezingDiag hΓ.squeezingParams * L)ᵀ := by rw [hS_eq]
      _ = Lᵀ * squeezingDiag hΓ.squeezingParams * Kᵀ := by
            simp only [transpose_mul, squeezingDiag_transpose, Matrix.mul_assoc]
  conv_lhs => rw [hΓ_eq]
  rw [hS_eq, hST]
  simp only [Matrix.mul_assoc]

/-- **Uniqueness of Positive-Definite Squeezing Parameters**: for ANY symplectic matrix `A` and
strictly positive tuple `d : Fin n → ℝ` satisfying `Γ = A * williamsonDiag d * Aᵀ`, the canonical
squeezing parameters of `Γ` equal `symplecticSqueezing hA`. -/
theorem PosDef.squeezingParams_eq_of_williamson
    {Γ A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {d : Fin n → ℝ}
    (hΓ : Γ.PosDef) (hA : A ∈ Matrix.symplecticGroup (Fin n) ℝ) (hd : ∀ i, 0 < d i)
    (heq : Γ = A * williamsonDiag d * Aᵀ) :
    hΓ.squeezingParams = symplecticSqueezing hA := by
  set S := (hΓ.williamsonMatrix⁻¹)ᵀ
  have hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    SymplecticGroup.transpose_mem
      (inv_mem_symplecticGroup' hΓ.williamsonMatrix_mem_symplecticGroup)
  have hS_eq : S * williamsonDiag hΓ.symplecticEigenvalues * Sᵀ = A * williamsonDiag d * Aᵀ := by
    simpa only [S, transpose_transpose, ← posDef_eq_inv_transpose_williamsonMatrix hΓ] using heq
  have hgram := williamson_mul_transpose_eq_of_eq hS hA hΓ.symplecticEigenvalues_pos hd hS_eq
  rw [squeezingParams_eq_symplecticSqueezing_inv_transpose hΓ]
  exact symplecticSqueezing_eq_of_mul_transpose_eq hS hA hgram

/-- Outer orthosymplectic congruence `U * Γ * Uᵀ` preserves `PosDef.squeezingParams`. -/
@[simp]
theorem PosDef.squeezingParams_mul_mul_transpose_of_orthosymplectic
    {Γ U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hΓ : Γ.PosDef)
    (hUS : U ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hUO : U ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ)
    (hUΓ : (U * Γ * Uᵀ).PosDef) :
    hUΓ.squeezingParams = hΓ.squeezingParams := by
  set S := (hΓ.williamsonMatrix⁻¹)ᵀ
  have hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    SymplecticGroup.transpose_mem
      (inv_mem_symplecticGroup' hΓ.williamsonMatrix_mem_symplecticGroup)
  have hUS_mem : U * S ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    (Matrix.symplecticGroup (Fin n) ℝ).mul_mem hUS hS
  have hUΓ_eq : U * Γ * Uᵀ = (U * S) * williamsonDiag hΓ.symplecticEigenvalues * (U * S)ᵀ := by
    have h1 := posDef_eq_inv_transpose_williamsonMatrix hΓ
    calc U * Γ * Uᵀ
        = U * (S * williamsonDiag hΓ.symplecticEigenvalues * Sᵀ) * Uᵀ := by
            conv_lhs => rw [h1]
            simp only [S, transpose_transpose]
      _ = (U * S) * williamsonDiag hΓ.symplecticEigenvalues * (U * S)ᵀ := by
            simp only [transpose_mul, Matrix.mul_assoc]
  rw [hUΓ.squeezingParams_eq_of_williamson hUS_mem hΓ.symplecticEigenvalues_pos hUΓ_eq,
    symplecticSqueezing_mul_left hUO hS hUS_mem,
    ← squeezingParams_eq_symplecticSqueezing_inv_transpose hΓ]

/-- Inner orthosymplectic congruence `Uᵀ * Γ * U` preserves `PosDef.squeezingParams`. -/
@[simp]
theorem PosDef.squeezingParams_transpose_mul_mul_of_orthosymplectic
    {Γ U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hΓ : Γ.PosDef)
    (hUS : U ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (hUO : U ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ)
    (hUΓ : (Uᵀ * Γ * U).PosDef) :
    hUΓ.squeezingParams = hΓ.squeezingParams := by
  have hUTS : Uᵀ ∈ Matrix.symplecticGroup (Fin n) ℝ := SymplecticGroup.transpose_mem hUS
  have hUTO : Uᵀ ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := transpose_mem_orthogonalGroup hUO
  have hUΓ' : (Uᵀ * Γ * (Uᵀ)ᵀ).PosDef := by simpa only [transpose_transpose] using hUΓ
  exact (PosDef.squeezingParams_congr (by simp) hUΓ hUΓ').trans
    (hΓ.squeezingParams_mul_mul_transpose_of_orthosymplectic hUTS hUTO hUΓ')

/-- Every positive definite Williamson diagonal matrix has zero squeezing parameters. -/
@[simp]
theorem PosDef.squeezingParams_williamsonDiag {d : Fin n → ℝ}
    (hW : (williamsonDiag d).PosDef) :
    hW.squeezingParams = 0 := by
  have hd : ∀ i, 0 < d i := posDef_williamsonDiag_iff.mp hW
  have h1 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    (Matrix.symplecticGroup (Fin n) ℝ).one_mem
  rw [hW.squeezingParams_eq_of_williamson h1 hd (by simp), symplecticSqueezing_one]

/-- On `squeezingDiag (2 • r) * williamsonDiag d` with nonnegative antitone `r` and positive `d`,
`PosDef.squeezingParams` recovers `r`. -/
@[simp]
theorem PosDef.squeezingParams_squeezingDiag_two_smul_mul_williamsonDiag
    {r d : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (hanti : Antitone r) (hd : ∀ i, 0 < d i)
    (hΓ : (squeezingDiag ((2 : ℕ) • r) * williamsonDiag d).PosDef) :
    hΓ.squeezingParams = r := by
  have hfac : squeezingDiag ((2 : ℕ) • r) * williamsonDiag d =
      squeezingDiag r * williamsonDiag d * (squeezingDiag r)ᵀ := by
    rw [two_nsmul, squeezingDiag_add, squeezingDiag_transpose, Matrix.mul_assoc]
    exact (congrArg (squeezingDiag r * ·) (commute_squeezingDiag_williamsonDiag r d).eq).trans
      (Matrix.mul_assoc _ _ _).symm
  rw [hΓ.squeezingParams_eq_of_williamson (squeezingDiag_mem_symplecticGroup r) hd hfac,
    symplecticSqueezing_squeezingDiag hr hanti]

end WilliamsonStabilizer

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Explicit `4 × 4` (`Fin 2 ⊕ Fin 2`) non-diagonal, non-orthogonal real symplectic matrix `A`
whose canonical Bloch--Messiah squeezing parameters are strictly positive and distinct
(`symplecticSqueezing hA 0 = 2 > 1 = symplecticSqueezing hA 1 > 0`). -/
theorem exists_nonorthogonal_symplectic_squeezing_fin_two :
    ∃ (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
      (hA : A ∈ Matrix.symplecticGroup (Fin 2) ℝ),
      ¬ A.IsDiag ∧ A ∉ Matrix.orthogonalGroup (Fin 2 ⊕ Fin 2) ℝ ∧
        symplecticSqueezing hA 0 = 2 ∧ symplecticSqueezing hA 1 = 1 := by
  let r₀ : Fin 2 → ℝ := ![2, 1]
  let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := symplecticJ 2 * squeezingDiag r₀
  have hA : A ∈ Matrix.symplecticGroup (Fin 2) ℝ :=
    (Matrix.symplecticGroup (Fin 2) ℝ).mul_mem (symplecticJ_mem_symplecticGroup 2)
      (squeezingDiag_mem_symplecticGroup r₀)
  have hr₀_nonneg : ∀ i : Fin 2, 0 ≤ r₀ i := by intro i; fin_cases i <;> simp [r₀]
  have hr₀_anti : Antitone r₀ := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [r₀]
  have hsq : symplecticSqueezing hA = r₀ := by
    rw [symplecticSqueezing_mul_left (symplecticJ_mem_orthogonalGroup 2)
      (squeezingDiag_mem_symplecticGroup r₀) hA,
      symplecticSqueezing_squeezingDiag hr₀_nonneg hr₀_anti]
  refine ⟨A, hA, ?_, ?_, by rw [hsq]; rfl, by rw [hsq]; rfl⟩
  · intro hdiag
    have h0 := hdiag (show (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≠ Sum.inr 0 by simp)
    have hentry : A (Sum.inl 0) (Sum.inr 0) = Real.exp (-2) := by
      simp [A, symplecticJ_def, squeezingDiag_def, r₀]
    dsimp at h0; rw [hentry] at h0; exact (Real.exp_pos (-2)).ne' h0
  · intro horth
    have h1 := congrFun (congrFun ((mem_orthogonalGroup_iff' (A := A)).mp horth)
      (Sum.inl 0)) (Sum.inl 0)
    have hAtA : Aᵀ * A = squeezingDiag (r₀ + r₀) := by
      calc (symplecticJ 2 * squeezingDiag r₀)ᵀ * (symplecticJ 2 * squeezingDiag r₀)
          = squeezingDiag r₀ * ((symplecticJ 2)ᵀ * symplecticJ 2) * squeezingDiag r₀ := by
              simp only [transpose_mul, squeezingDiag_transpose, Matrix.mul_assoc]
        _ = squeezingDiag (r₀ + r₀) := by
              rw [(mem_orthogonalGroup_iff' (A := symplecticJ 2)).mp
                (symplecticJ_mem_orthogonalGroup 2), Matrix.mul_one, squeezingDiag_add]
    rw [hAtA] at h1
    simp only [squeezingDiag_apply_inl_inl, ↓reduceIte, Pi.add_apply, Matrix.one_apply_eq,
      r₀, Matrix.cons_val_zero] at h1
    linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2 + 2)]

/-- Explicit `4 × 4` (`Fin 2 ⊕ Fin 2`) sharpness witness showing that congruence by an orthogonal
matrix `Q ∈ O(4)` that is **not** symplectic (`Q ∉ Sp(4, ℝ)`) can simultaneously alter both
`PosDef.symplecticEigenvalues` and `PosDef.squeezingParams`. -/
theorem exists_orthogonal_not_symplectic_ne_squeezingParams_fin_two :
    ∃ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (hΓ : Γ.PosDef)
      (Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (hQΓ : (Q * Γ * Qᵀ).PosDef),
      Q ∈ Matrix.orthogonalGroup (Fin 2 ⊕ Fin 2) ℝ ∧
      Q ∉ Matrix.symplecticGroup (Fin 2) ℝ ∧
      hΓ.squeezingParams = 0 ∧
      hQΓ.squeezingParams = ![1, 1] ∧
      hQΓ.squeezingParams ≠ hΓ.squeezingParams ∧
      hQΓ.symplecticEigenvalues ≠ hΓ.symplecticEigenvalues := by
  let d₀ : Fin 2 → ℝ := ![1, Real.exp 4]
  let Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := williamsonDiag d₀
  have hd₀_pos : ∀ i : Fin 2, 0 < d₀ i := by intro i; fin_cases i <;> simp [d₀, Real.exp_pos]
  have hd₀_mono : Monotone d₀ := by
    intro i j hij; fin_cases i <;> fin_cases j
    · simp [d₀]
    · simp only [Fin.zero_eta, Fin.mk_one, d₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (Real.one_lt_exp_iff.mpr (by norm_num)).le
    · simp at hij
    · simp [d₀]
  have hΓ : Γ.PosDef := posDef_williamsonDiag_iff.mpr hd₀_pos
  let S2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hS2_symm : S2ᵀ = S2 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hS2_sq : S2 * S2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S2, Matrix.mul_apply, Fin.sum_univ_two]
  let Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks 1 0 0 S2
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin 2 ⊕ Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    simp [Q, fromBlocks_transpose, fromBlocks_multiply, hS2_symm, hS2_sq, fromBlocks_one]
  have hQ_not_symp : Q ∉ Matrix.symplecticGroup (Fin 2) ℝ := by
    intro hQs
    have h := congrFun (congrFun
      (mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul.mp hQs) (Sum.inl 0)) (Sum.inr 0)
    simp [Q, symplecticJ_def, fromBlocks_transpose, fromBlocks_multiply, S2] at h
  have hQΓ_form : Q * Γ * Qᵀ =
      Matrix.fromBlocks (diagonal ![1, Real.exp 4]) 0 0 (diagonal ![Real.exp 4, 1]) := by
    have hS2_diag : S2 * diagonal d₀ * S2 = diagonal ![Real.exp 4, 1] := by
      ext i j; rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, S2, of_apply, diagonal_apply, d₀]
      fin_cases i <;> fin_cases j <;> simp
    dsimp only [Q, Γ]
    rw [williamsonDiag_def, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, transpose_one,
      transpose_zero, Matrix.one_mul, Matrix.mul_one, hS2_symm, hS2_diag, d₀]
  have hQΓ : (Q * Γ * Qᵀ).PosDef := by
    rw [hQΓ_form]
    refine (posDef_diagonal_iff.mpr ?_).fromBlocks_zero (posDef_diagonal_iff.mpr ?_) <;>
      (intro i; fin_cases i <;> simp [Real.exp_pos])
  let U₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks (diagonal ![0, 1]) (diagonal ![1, 0]) (diagonal ![-1, 0]) (diagonal ![0, 1])
  have hU₀_comm : Commute U₀ (symplecticJ 2) := by
    rw [Commute, SemiconjBy]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [U₀, symplecticJ_def, fromBlocks_multiply]
  have hU₀_orth : U₀ ∈ Matrix.orthogonalGroup (Fin 2 ⊕ Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [U₀, fromBlocks_transpose, Matrix.mul_apply, diagonal_apply]
  have hU₀_symp : U₀ ∈ Matrix.symplecticGroup (Fin 2) ℝ :=
    (mem_symplecticGroup_iff_mem_orthogonalGroup_of_commute_symplecticJ hU₀_comm).mpr hU₀_orth
  let r₁ : Fin 2 → ℝ := ![1, 1]
  let d₁ : Fin 2 → ℝ := ![Real.exp 2, Real.exp 2]
  have hU₀_conj : U₀ᵀ * (Q * Γ * Qᵀ) * U₀ = squeezingDiag ((2 : ℕ) • r₁) * williamsonDiag d₁ := by
    rw [hQΓ_form, squeezingDiag_def, williamsonDiag_def, fromBlocks_transpose,
      fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply]
    have hexp_pos : Real.exp (2 : ℝ) * Real.exp 2 = Real.exp 4 := by rw [← Real.exp_add]; norm_num
    have hexp_neg : Real.exp (-2 : ℝ) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [r₁, d₁, hexp_pos, hexp_neg]
  have hr₁_nonneg : ∀ i : Fin 2, 0 ≤ r₁ i := by intro i; fin_cases i <;> simp [r₁]
  have hr₁_anti : Antitone r₁ := by intro i j _; fin_cases i <;> fin_cases j <;> simp [r₁]
  have hd₁_pos : ∀ i : Fin 2, 0 < d₁ i := by intro i; fin_cases i <;> simp [d₁, Real.exp_pos]
  have hd₁_mono : Monotone d₁ := by intro i j _; fin_cases i <;> fin_cases j <;> simp [d₁]
  have hRHS_pos : (squeezingDiag ((2 : ℕ) • r₁) * williamsonDiag d₁).PosDef := by
    rw [← hU₀_conj]; exact hQΓ.transpose_mul_mul_of_mem_symplecticGroup hU₀_symp
  have hQΓ_sq : hQΓ.squeezingParams = r₁ := by
    have hUQ := hQΓ.transpose_mul_mul_of_mem_symplecticGroup hU₀_symp
    rw [← hQΓ.squeezingParams_transpose_mul_mul_of_orthosymplectic hU₀_symp hU₀_orth hUQ,
      PosDef.squeezingParams_congr hU₀_conj hUQ hRHS_pos,
      PosDef.squeezingParams_squeezingDiag_two_smul_mul_williamsonDiag hr₁_nonneg hr₁_anti hd₁_pos]
  have hΓ_sq : hΓ.squeezingParams = 0 := PosDef.squeezingParams_williamsonDiag hΓ
  have hΓ_eigs : hΓ.symplecticEigenvalues = d₀ :=
    hΓ.symplecticEigenvalues_williamsonDiag_of_monotone hd₀_mono
  have hQΓ_eigs : hQΓ.symplecticEigenvalues = d₁ := by
    have hUQ := hQΓ.transpose_mul_mul_of_mem_symplecticGroup hU₀_symp
    have hfac : squeezingDiag ((2 : ℕ) • r₁) * williamsonDiag d₁ =
        squeezingDiag r₁ * williamsonDiag d₁ * (squeezingDiag r₁)ᵀ := by
      rw [two_nsmul, squeezingDiag_add, squeezingDiag_transpose, Matrix.mul_assoc]
      exact (congrArg (squeezingDiag r₁ * ·) (commute_squeezingDiag_williamsonDiag r₁ d₁).eq).trans
        (Matrix.mul_assoc _ _ _).symm
    have hW₁ : (williamsonDiag d₁).PosDef := posDef_williamsonDiag_iff.mpr hd₁_pos
    have hSR := hW₁.mul_mul_transpose_of_mem_symplecticGroup (squeezingDiag_mem_symplecticGroup r₁)
    rw [← hQΓ.symplecticEigenvalues_transpose_mul_mul hU₀_symp hUQ,
      PosDef.symplecticEigenvalues_congr (hU₀_conj.trans hfac) hUQ hSR,
      hW₁.symplecticEigenvalues_mul_mul_transpose (squeezingDiag_mem_symplecticGroup r₁) hSR,
      hW₁.symplecticEigenvalues_williamsonDiag_of_monotone hd₁_mono]
  refine ⟨Γ, hΓ, Q, hQΓ, hQ_orth, hQ_not_symp, hΓ_sq, hQΓ_sq, ?_, ?_⟩
  · rw [hQΓ_sq, hΓ_sq]; intro h; have h0 := congrFun h 0; simp [r₁] at h0
  · rw [hQΓ_eigs, hΓ_eigs]; intro h; have h0 := congrFun h 0
    simp only [d₁, d₀, Matrix.cons_val_zero] at h0
    linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)]

end Witnesses

end Matrix
