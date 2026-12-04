/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.ParisiSourlasColumns

/-!
# Parisi--Sourlas Invariance of the Elementary Step Wishart Supermatrix

Proves that every entry of the elementary `(γ₁, γ₂)` step Wick-rotated Wishart supermatrix
`B₁(u) = dysonStepWishartSupermatrix β K₀ c d ψ u` is annihilated by the Parisi--Sourlas odd
localization operator `parisiSourlasOp β K₀ c d` across all three Dyson symmetry classes
`β ∈ {1, 2, 4}`:

* `parisiSourlasOp_apply_stepWishart_P`, `_Q`, `_R`, `_S`.

The symplectic (`β = 4`) column actions are established here and combined with the orthogonal
(`β = 1`) and unitary (`β = 2`) column actions from `ParisiSourlasColumns`.

## References

* G. Parisi and N. Sourlas, *Random Magnetic Fields, Supersymmetry, and Negative Dimensions*,
  Phys. Rev. Lett. **43** (1979), 744--745, doi:10.1103/physrevlett.43.744.
* F. Constantinescu, *The supersymmetric transfer matrix for linear chains with nondiagonal
  disorder*, J. Stat. Phys. **50** (1988), 1167--1177, doi:10.1007/bf01019159.
* M. Kieburg, H. Kohler, and T. Guhr, *Integration of Grassmann variables over invariant functions
  on flat superspaces*, J. Math. Phys. **50** (2009), 013528, doi:10.1063/1.3049630.
-/

public section

noncomputable section

open ProbabilityTheory Superalgebra PaperLib.Superalgebra
open scoped BigOperators ExteriorAlgebra Matrix

namespace PaperLib.ProbabilityTheory

private lemma fin_eq_zero_of_eq_one {n : ℕ} (hn : n = 1) (x : Fin n) :
    x = ⟨0, by omega⟩ := Fin.ext (by omega)

private lemma sum_fin_eq_two {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 2)
    (f : Fin n → M) : ∑ k, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; exact Fin.sum_univ_two f

private lemma algebraMap_mul_eq_smul {K : ℕ} (c : ℂ) (w : ComplexGrassmannAlgebra K) :
    algebraMap ℂ (ComplexGrassmannAlgebra K) c * w = c • w := by
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private lemma superStar_algebraMap_grassmann {K : ℕ} (c : ℂ) :
    superStar (algebraMap ℂ (ComplexGrassmannAlgebra K) c) =
      algebraMap ℂ (ComplexGrassmannAlgebra K) (star c) := by
  rw [Algebra.algebraMap_eq_smul_one, SuperStarAlgebra.superStar_smul,
    SuperStarAlgebra.superStar_one, ← Algebra.algebraMap_eq_smul_one]

private lemma diffAt_stepX (β : DysonIndex) (c d : ℕ) (m : Fin β.gamma1) (n : Fin c)
    (l : Fin β) (u : DysonStepBosonCoord β c d) :
    DifferentiableAt ℝ (fun y : DysonStepBosonCoord β c d ↦ (y.1 m n l : ℂ)) u := by
  have h : (fun y : DysonStepBosonCoord β c d ↦ (y.1 m n l : ℂ)) = stepCoordX β c d m n l :=
    funext fun y ↦ (stepCoordX_apply β c d m n l y).symm
  rw [h]
  exact (stepCoordX β c d m n l).differentiableAt

/-! #### Case `β = 4` (symplectic) -/

private def sympColCoeff (l : Fin (DysonIndex.symplectic.gamma1 * DysonIndex.symplectic.gamma2)) :
    ℂ :=
  if l.1 = 0 then 1 else -Complex.I

private def sympCol0 : Fin (DysonIndex.symplectic.gamma2 * DysonIndex.symplectic.gamma1) :=
  ((dysonSplitEquiv DysonIndex.symplectic.gamma1).trans
    (finCongr (by simp))) (Sum.inl ⟨0, by simp⟩)

private def sympCol1 : Fin (DysonIndex.symplectic.gamma2 * DysonIndex.symplectic.gamma1) :=
  ((dysonSplitEquiv DysonIndex.symplectic.gamma1).trans
    (finCongr (by simp))) (Sum.inr ⟨0, by simp⟩)

private def sympRowSplit (c : ℕ) :
    Fin c ⊕ Fin c ≃ Fin (DysonIndex.symplectic.gamma2 * c) :=
  (dysonSplitEquiv c).trans (finCongr (by simp))

private lemma symp_sum_bos {M : Type*} [AddCommMonoid M]
    (f : Fin (DysonIndex.symplectic.gamma2 * DysonIndex.symplectic.gamma1) → M) :
    ∑ k, f k = f sympCol0 + f sympCol1 := by
  let e : Fin DysonIndex.symplectic.gamma1 ⊕ Fin DysonIndex.symplectic.gamma1 ≃
      Fin (DysonIndex.symplectic.gamma2 * DysonIndex.symplectic.gamma1) :=
    (dysonSplitEquiv DysonIndex.symplectic.gamma1).trans (finCongr (by simp))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  have h1 : ∀ g : Fin DysonIndex.symplectic.gamma1 → M,
      ∑ x, g x = g ⟨0, by simp⟩ := fun g ↦ by
    rw [Finset.sum_eq_single ⟨0, by simp⟩]
    · intro b _ hb; exact absurd (fin_eq_zero_of_eq_one (by simp) b) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h1]; rfl

private lemma psOp_symp_x_sub_I_zero (K₀ c d : ℕ) (n : Fin c)
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun y ↦ algebraMap ℂ _
        ((1 : ℂ) * (y.1 ⟨0, by simp⟩ n ⟨0, by simp⟩ : ℂ) +
          (-Complex.I) * (y.1 ⟨0, by simp⟩ n ⟨1, by simp⟩ : ℂ))) u = 0 := by
  rw [apply_complexLinComb _ 1 (-Complex.I)
      (diffAt_stepX .symplectic c d _ _ _ u)
      (diffAt_stepX .symplectic c d _ _ _ u),
    psOp_symp_x, psOp_symp_x]
  simp only [smul_smul, one_mul, ← add_smul]
  convert zero_smul ℂ _; ring_nf; rw [Complex.I_sq]; ring

private lemma col_symp_P0 (K₀ c d : ℕ) (i : Fin (DysonIndex.symplectic.gamma2 * c))
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun y ↦ ((dysonStepRectSupermatrix .symplectic K₀ c d y).P i sympCol0).1) u = 0 := by
  cases hsi : (sympRowSplit c).symm i with
  | inl n =>
    change ((dysonSplitEquiv c).trans (finCongr (by simp [DysonIndex.gamma2_def]))).symm i =
        Sum.inl n at hsi
    have heq : (fun y ↦ ((dysonStepRectSupermatrix .symplectic K₀ c d y).P i sympCol0).1) =
        fun y ↦ algebraMap ℂ _
          ((1 : ℂ) * (y.1 ⟨0, by simp⟩ n ⟨0, by simp⟩ : ℂ) +
            (-Complex.I) * (y.1 ⟨0, by simp⟩ n ⟨1, by simp⟩ : ℂ)) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
        coe_evenOfScalar]
      congr 1
      simp only [sympCol0, dysonBosonicRectBlock_def, DysonIndex.symplectic_val,
        show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, hsi, Matrix.fromBlocks_apply₁₁,
        Matrix.map_apply, Matrix.of_apply, Complex.star_def, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [heq]; exact psOp_symp_x_sub_I_zero K₀ c d n u
  | inr n =>
    change ((dysonSplitEquiv c).trans (finCongr (by simp [DysonIndex.gamma2_def]))).symm i =
        Sum.inr n at hsi
    have heq : (fun y ↦ ((dysonStepRectSupermatrix .symplectic K₀ c d y).P i sympCol0).1) =
        fun y ↦ algebraMap ℂ _
          ((-1 : ℂ) * (y.1 ⟨0, by simp⟩ n ⟨2, by simp⟩ : ℂ) +
            (-Complex.I) * (y.1 ⟨0, by simp⟩ n ⟨3, by simp⟩ : ℂ)) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
        coe_evenOfScalar]
      congr 1
      simp only [sympCol0, dysonBosonicRectBlock_def, DysonIndex.symplectic_val,
        show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, hsi, Matrix.fromBlocks_apply₂₁,
        Matrix.neg_apply, Matrix.of_apply]
      ring
    rw [heq, apply_complexLinComb _ (-1) (-Complex.I)
        (diffAt_stepX .symplectic c d _ _ _ u)
        (diffAt_stepX .symplectic c d _ _ _ u),
      psOp_symp_x, psOp_symp_x]
    simp only [smul_smul, ← add_smul]
    convert zero_smul ℂ _; ring_nf; rw [Complex.I_sq]; ring

private lemma col_symp_P1 (K₀ c d : ℕ) (i : Fin (DysonIndex.symplectic.gamma2 * c))
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun y ↦ ((dysonStepRectSupermatrix .symplectic K₀ c d y).P i sympCol1).1) u =
      ∑ l, sympColCoeff l • ((dysonStepRectSupermatrix .symplectic K₀ c d u).Q i l).1 := by
  cases hsi : (sympRowSplit c).symm i with
  | inl n =>
    change ((dysonSplitEquiv c).trans (finCongr (by simp [DysonIndex.gamma2_def]))).symm i =
        Sum.inl n at hsi
    have heq : (fun y ↦ ((dysonStepRectSupermatrix .symplectic K₀ c d y).P i sympCol1).1) =
        fun y ↦ algebraMap ℂ _
          ((1 : ℂ) * (y.1 ⟨0, by simp⟩ n ⟨2, by simp⟩ : ℂ) +
            (-Complex.I) * (y.1 ⟨0, by simp⟩ n ⟨3, by simp⟩ : ℂ)) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
        coe_evenOfScalar]
      congr 1
      simp only [sympCol1, dysonBosonicRectBlock_def, DysonIndex.symplectic_val,
        show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, hsi, Matrix.fromBlocks_apply₁₂,
        Matrix.map_apply, Matrix.of_apply, Complex.star_def, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [heq, apply_complexLinComb _ 1 (-Complex.I)
        (diffAt_stepX .symplectic c d _ _ _ u)
        (diffAt_stepX .symplectic c d _ _ _ u),
      psOp_symp_x, psOp_symp_x]
    simp only [smul_smul, one_mul, ← add_smul]
    have h1 : (1 / 2 : ℂ) + (-Complex.I) * (Complex.I / 2) = 1 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [h1, one_smul, sum_fin_eq_two (by simp)]
    simp only [sympColCoeff, ↓reduceIte, one_ne_zero, one_smul,
      dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddRightBlock_def,
      DysonIndex.symplectic_val, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply, hsi, Matrix.of_apply, finCongr_symm,
      finCongr_apply, neg_smul, sub_eq_add_neg]
    rfl
  | inr n =>
    change ((dysonSplitEquiv c).trans (finCongr (by simp [DysonIndex.gamma2_def]))).symm i =
        Sum.inr n at hsi
    have heq : (fun y ↦ ((dysonStepRectSupermatrix .symplectic K₀ c d y).P i sympCol1).1) =
        fun y ↦ algebraMap ℂ _
          ((1 : ℂ) * (y.1 ⟨0, by simp⟩ n ⟨0, by simp⟩ : ℂ) +
            Complex.I * (y.1 ⟨0, by simp⟩ n ⟨1, by simp⟩ : ℂ)) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
        coe_evenOfScalar]
      congr 1
      simp only [sympCol1, dysonBosonicRectBlock_def, DysonIndex.symplectic_val,
        show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, hsi, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, one_mul]
    rw [heq, apply_complexLinComb _ 1 Complex.I
        (diffAt_stepX .symplectic c d _ _ _ u)
        (diffAt_stepX .symplectic c d _ _ _ u),
      psOp_symp_x, psOp_symp_x]
    simp only [smul_smul, one_mul, ← add_smul]
    have h1 : (1 / 2 : ℂ) + Complex.I * -(Complex.I / 2) = 1 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [h1, one_smul, sum_fin_eq_two (by simp)]
    simp only [sympColCoeff, ↓reduceIte, one_ne_zero, one_smul,
      dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddRightBlock_def,
      DysonIndex.symplectic_val, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply, hsi, Matrix.of_apply, finCongr_symm,
      finCongr_apply, Submodule.coe_neg, smul_neg, neg_smul, neg_neg]
    rfl

private lemma col_symp_P_star0 (K₀ c d : ℕ) (j : Fin (DysonIndex.symplectic.gamma2 * c))
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun y ↦ superStar ((dysonStepRectSupermatrix .symplectic K₀ c d y).P j sympCol0).1) u =
      -∑ l, sympColCoeff l •
        (-superStar ((dysonStepRectSupermatrix .symplectic K₀ c d u).Q j l).1) := by
  let ec : Fin c ⊕ Fin c ≃ Fin (DysonIndex.symplectic.gamma2 * c) :=
    (dysonSplitEquiv c).trans (finCongr (by simp))
  cases hj : ec.symm j with
  | inl n =>
    have hsj : ((dysonSplitEquiv c).trans (finCongr (by simp [DysonIndex.gamma2_def]))).symm j =
        Sum.inl n := hj
    have heq : (fun y ↦ superStar
          ((dysonStepRectSupermatrix .symplectic K₀ c d y).P j sympCol0).1) =
        fun y ↦ algebraMap ℂ _
          ((1 : ℂ) * (y.1 ⟨0, by simp⟩ n ⟨0, by simp⟩ : ℂ) +
            Complex.I * (y.1 ⟨0, by simp⟩ n ⟨1, by simp⟩ : ℂ)) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
        coe_evenOfScalar, superStar_algebraMap_grassmann]
      congr 1
      simp only [sympCol0, dysonBosonicRectBlock_def, DysonIndex.symplectic_val,
        show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, hsj, Matrix.fromBlocks_apply₁₁,
        Matrix.map_apply, Matrix.of_apply, Complex.star_def, Complex.conj_conj, one_mul]
    rw [heq, apply_complexLinComb _ 1 Complex.I
        (diffAt_stepX .symplectic c d _ _ _ u)
        (diffAt_stepX .symplectic c d _ _ _ u),
      psOp_symp_x, psOp_symp_x]
    simp only [smul_smul, one_mul, ← add_smul]
    have h1 : (1 / 2 : ℂ) + Complex.I * -(Complex.I / 2) = 1 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [h1, one_smul, sum_fin_eq_two (by simp)]
    simp only [sympColCoeff, ↓reduceIte, one_ne_zero, one_smul,
      dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddRightBlock_def,
      DysonIndex.symplectic_val, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply, hsj, Matrix.of_apply, finCongr_symm,
      finCongr_apply, superStar_grassmannConjGen, neg_neg, neg_smul, neg_add]
    rfl
  | inr n =>
    have hsj : ((dysonSplitEquiv c).trans (finCongr (by simp [DysonIndex.gamma2_def]))).symm j =
        Sum.inr n := hj
    have heq : (fun y ↦ superStar
          ((dysonStepRectSupermatrix .symplectic K₀ c d y).P j sympCol0).1) =
        fun y ↦ algebraMap ℂ _
          ((-1 : ℂ) * (y.1 ⟨0, by simp⟩ n ⟨2, by simp⟩ : ℂ) +
            Complex.I * (y.1 ⟨0, by simp⟩ n ⟨3, by simp⟩ : ℂ)) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
        coe_evenOfScalar, superStar_algebraMap_grassmann]
      congr 1
      simp only [sympCol0, dysonBosonicRectBlock_def, DysonIndex.symplectic_val,
        show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, hsj, Matrix.fromBlocks_apply₂₁,
        Matrix.neg_apply, Matrix.of_apply, Complex.star_def, map_neg, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [heq, apply_complexLinComb _ (-1) Complex.I
        (diffAt_stepX .symplectic c d _ _ _ u)
        (diffAt_stepX .symplectic c d _ _ _ u),
      psOp_symp_x, psOp_symp_x]
    simp only [smul_smul, ← add_smul]
    have h1 : (-1 : ℂ) * (1 / 2) + Complex.I * (Complex.I / 2) = -1 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [h1, neg_one_smul, sum_fin_eq_two (by simp)]
    simp only [sympColCoeff, ↓reduceIte, one_ne_zero, one_smul,
      dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddRightBlock_def,
      DysonIndex.symplectic_val, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply, hsj, Matrix.of_apply, finCongr_symm,
      finCongr_apply, Submodule.coe_neg, superStar_neg_elem, superStar_grassmannGen,
      neg_neg, neg_smul, sub_eq_add_neg]
    rfl

private lemma psOp_symp_x23_add_I_zero (K₀ c d : ℕ) (n : Fin c)
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun y ↦ algebraMap ℂ _
        ((1 : ℂ) * (y.1 ⟨0, by simp⟩ n ⟨2, by simp⟩ : ℂ) +
          Complex.I * (y.1 ⟨0, by simp⟩ n ⟨3, by simp⟩ : ℂ))) u = 0 := by
  rw [apply_complexLinComb _ 1 Complex.I
      (diffAt_stepX .symplectic c d _ _ _ u)
      (diffAt_stepX .symplectic c d _ _ _ u),
    psOp_symp_x, psOp_symp_x]
  simp only [smul_smul, one_mul, ← add_smul]
  convert zero_smul ℂ _; ring_nf; rw [Complex.I_sq]; ring

private lemma col_symp_P_star1 (K₀ c d : ℕ) (j : Fin (DysonIndex.symplectic.gamma2 * c))
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun y ↦ superStar ((dysonStepRectSupermatrix .symplectic K₀ c d y).P j sympCol1).1) u =
      0 := by
  cases hsj : (sympRowSplit c).symm j with
  | inl n =>
    change ((dysonSplitEquiv c).trans (finCongr (by simp [DysonIndex.gamma2_def]))).symm j =
        Sum.inl n at hsj
    have heq : (fun y ↦ superStar
          ((dysonStepRectSupermatrix .symplectic K₀ c d y).P j sympCol1).1) =
        fun y ↦ algebraMap ℂ _
          ((1 : ℂ) * (y.1 ⟨0, by simp⟩ n ⟨2, by simp⟩ : ℂ) +
            Complex.I * (y.1 ⟨0, by simp⟩ n ⟨3, by simp⟩ : ℂ)) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
        coe_evenOfScalar, superStar_algebraMap_grassmann]
      congr 1
      simp only [sympCol1, dysonBosonicRectBlock_def, DysonIndex.symplectic_val,
        show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, hsj, Matrix.fromBlocks_apply₁₂,
        Matrix.map_apply, Matrix.of_apply, Complex.star_def, Complex.conj_conj, one_mul]
    rw [heq]; exact psOp_symp_x23_add_I_zero K₀ c d n u
  | inr n =>
    change ((dysonSplitEquiv c).trans (finCongr (by simp [DysonIndex.gamma2_def]))).symm j =
        Sum.inr n at hsj
    have heq : (fun y ↦ superStar
          ((dysonStepRectSupermatrix .symplectic K₀ c d y).P j sympCol1).1) =
        fun y ↦ algebraMap ℂ _
          ((1 : ℂ) * (y.1 ⟨0, by simp⟩ n ⟨0, by simp⟩ : ℂ) +
            (-Complex.I) * (y.1 ⟨0, by simp⟩ n ⟨1, by simp⟩ : ℂ)) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
        coe_evenOfScalar, superStar_algebraMap_grassmann]
      congr 1
      simp only [sympCol1, dysonBosonicRectBlock_def, DysonIndex.symplectic_val,
        show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, hsj, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [heq]; exact psOp_symp_x_sub_I_zero K₀ c d n u

private lemma col_symp_Q (K₀ c d : ℕ) (i : Fin (DysonIndex.symplectic.gamma2 * c))
    (l : Fin (DysonIndex.symplectic.gamma1 * DysonIndex.symplectic.gamma2))
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun y ↦ ((dysonStepRectSupermatrix .symplectic K₀ c d y).Q i l).1) u =
      sympColCoeff l • ((dysonStepRectSupermatrix .symplectic K₀ c d u).P i sympCol0).1 := by
  cases hsi : (sympRowSplit c).symm i with
  | inl n =>
    change ((dysonSplitEquiv c).trans (finCongr (by simp [DysonIndex.gamma2_def]))).symm i =
        Sum.inl n at hsi
    have heq : (fun y ↦ ((dysonStepRectSupermatrix .symplectic K₀ c d y).Q i l).1) =
        fun _ ↦ grassmannConjGen _
          (rightZetaIdx .symplectic K₀ c d (Fin.cast (by simp) l) n) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddRightBlock_def,
        DysonIndex.symplectic_val, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide,
        ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, hsi, Matrix.of_apply,
        finCongr_symm, finCongr_apply]
    rw [heq, psOp_symp_zetaConj]
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
      coe_evenOfScalar, ← algebraMap_mul_eq_smul, ← map_mul]
    congr 1
    simp only [sympColCoeff, sympCol0, dysonBosonicRectBlock_def, DysonIndex.symplectic_val,
      show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, hsi, Matrix.fromBlocks_apply₁₁,
      Matrix.map_apply, Matrix.of_apply, Complex.star_def, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I, Fin.val_cast]
    split_ifs <;> ring
  | inr n =>
    change ((dysonSplitEquiv c).trans (finCongr (by simp [DysonIndex.gamma2_def]))).symm i =
        Sum.inr n at hsi
    have heq : (fun y ↦ ((dysonStepRectSupermatrix .symplectic K₀ c d y).Q i l).1) =
        fun _ ↦ (-1 : ℂ) • grassmannGen _
          (rightZetaIdx .symplectic K₀ c d (Fin.cast (by simp) l) n) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddRightBlock_def,
        DysonIndex.symplectic_val, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide,
        ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, hsi, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Submodule.coe_neg, neg_one_smul]
    rw [heq, (parisiSourlasOp .symplectic K₀ c d).apply_smul_const _ (grassmannDiffAt_const _ u),
      psOp_symp_zeta]
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
      coe_evenOfScalar, ← algebraMap_mul_eq_smul, ← map_mul]
    congr 1
    simp only [sympColCoeff, sympCol0, dysonBosonicRectBlock_def, DysonIndex.symplectic_val,
      show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, hsi, Matrix.fromBlocks_apply₂₁,
      Matrix.neg_apply, Matrix.of_apply, Fin.val_cast]
    split_ifs <;> ring

private lemma col_symp_Q_adj (K₀ c d : ℕ) (j : Fin (DysonIndex.symplectic.gamma2 * c))
    (l : Fin (DysonIndex.symplectic.gamma1 * DysonIndex.symplectic.gamma2))
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun y ↦ -superStar ((dysonStepRectSupermatrix .symplectic K₀ c d y).Q j l).1) u =
      sympColCoeff l •
        superStar ((dysonStepRectSupermatrix .symplectic K₀ c d u).P j sympCol1).1 := by
  let ec : Fin c ⊕ Fin c ≃ Fin (DysonIndex.symplectic.gamma2 * c) :=
    (dysonSplitEquiv c).trans (finCongr (by simp))
  cases hj : ec.symm j with
  | inl n =>
    have hsj : ((dysonSplitEquiv c).trans (finCongr (by simp [DysonIndex.gamma2_def]))).symm j =
        Sum.inl n := hj
    have heq : (fun y ↦ -superStar ((dysonStepRectSupermatrix .symplectic K₀ c d y).Q j l).1) =
        fun _ ↦ grassmannGen _ (rightZetaIdx .symplectic K₀ c d (Fin.cast (by simp) l) n) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddRightBlock_def,
        DysonIndex.symplectic_val, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide,
        ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, hsj, Matrix.of_apply,
        finCongr_symm, finCongr_apply, superStar_grassmannConjGen, neg_neg]
    rw [heq, psOp_symp_zeta]
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
      coe_evenOfScalar, superStar_algebraMap_grassmann, ← algebraMap_mul_eq_smul, ← map_mul]
    congr 1
    simp only [sympColCoeff, sympCol1, dysonBosonicRectBlock_def, DysonIndex.symplectic_val,
      show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, hsj, Matrix.fromBlocks_apply₁₂,
      Matrix.map_apply, Matrix.of_apply, Complex.star_def, Complex.conj_conj, Fin.val_cast]
  | inr n =>
    have hsj : ((dysonSplitEquiv c).trans (finCongr (by simp [DysonIndex.gamma2_def]))).symm j =
        Sum.inr n := hj
    have heq : (fun y ↦ -superStar ((dysonStepRectSupermatrix .symplectic K₀ c d y).Q j l).1) =
        fun _ ↦ grassmannConjGen _
          (rightZetaIdx .symplectic K₀ c d (Fin.cast (by simp) l) n) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddRightBlock_def,
        DysonIndex.symplectic_val, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide,
        ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, hsj, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Submodule.coe_neg, superStar_neg_elem,
        superStar_grassmannGen, neg_neg]
    rw [heq, psOp_symp_zetaConj]
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
      coe_evenOfScalar, superStar_algebraMap_grassmann, ← algebraMap_mul_eq_smul, ← map_mul]
    congr 1
    simp only [sympColCoeff, sympCol1, dysonBosonicRectBlock_def, DysonIndex.symplectic_val,
      show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, hsj, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Fin.val_cast]
    split_ifs <;> ring

private lemma col_symp_R0 (K₀ c d : ℕ) (i : Fin (DysonIndex.symplectic.gamma1 * d))
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun y ↦ ((dysonStepRectSupermatrix .symplectic K₀ c d y).R i sympCol0).1) u = 0 := by
  have heq : (fun y ↦ ((dysonStepRectSupermatrix .symplectic K₀ c d y).R i sympCol0).1) =
      fun _ ↦ (-1 : ℂ) • grassmannConjGen _ (rightChiIdx .symplectic K₀ c d ⟨0, by simp⟩
        (Fin.cast (by simp) i)) := by
    funext y
    simp only [sympCol0, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
      dysonOddLeftBlock_def,
      DysonIndex.symplectic_val, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply,
      finCongr_symm, finCongr_apply, Submodule.coe_neg, neg_one_smul]
  rw [heq, (parisiSourlasOp .symplectic K₀ c d).apply_smul_const _ (grassmannDiffAt_const _ u),
    psOp_symp_chiConj, smul_zero]

private lemma col_symp_R1 (K₀ c d : ℕ) (i : Fin (DysonIndex.symplectic.gamma1 * d))
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun y ↦ ((dysonStepRectSupermatrix .symplectic K₀ c d y).R i sympCol1).1) u =
      -∑ l, sympColCoeff l • ((dysonStepRectSupermatrix .symplectic K₀ c d u).S i l).1 := by
  have heq : (fun y ↦ ((dysonStepRectSupermatrix .symplectic K₀ c d y).R i sympCol1).1) =
      fun _ ↦ grassmannGen _ (rightChiIdx .symplectic K₀ c d ⟨0, by simp⟩
        (Fin.cast (by simp) i)) := by
    funext y
    simp only [sympCol1, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
      dysonOddLeftBlock_def,
      DysonIndex.symplectic_val, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply,
      finCongr_symm, finCongr_apply]
  rw [heq, psOp_symp_chi, sum_fin_eq_two (by simp)]
  simp only [sympColCoeff, ↓reduceIte, one_ne_zero, one_smul, dysonStepRectSupermatrix_def,
    dysonRectSupermatrix_def, Matrix.map_apply, coe_evenOfScalar, ← algebraMap_mul_eq_smul,
    ← map_mul, ← map_add, ← map_neg]
  congr 1
  simp only [dysonFermionicRectBlock_def, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
    show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.of_apply, finCongr_symm, finCongr_apply, Fin.cast_mk]
  ring

private lemma col_symp_R_star0 (K₀ c d : ℕ) (j : Fin (DysonIndex.symplectic.gamma1 * d))
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun y ↦ superStar ((dysonStepRectSupermatrix .symplectic K₀ c d y).R j sympCol0).1) u =
      -∑ l, sympColCoeff l •
        superStar ((dysonStepRectSupermatrix .symplectic K₀ c d u).S j l).1 := by
  have heq : (fun y ↦ superStar
        ((dysonStepRectSupermatrix .symplectic K₀ c d y).R j sympCol0).1) =
      fun y ↦ ((dysonStepRectSupermatrix .symplectic K₀ c d y).R j sympCol1).1 := by
    funext y
    simp only [sympCol0, sympCol1, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
      dysonOddLeftBlock_def, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
      show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply, Equiv.symm_apply_apply, Submodule.coe_neg, superStar_neg_elem,
      superStar_grassmannConjGen, neg_neg]
  rw [heq, col_symp_R1]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
    coe_evenOfScalar, superStar_algebraMap_grassmann]
  congr 1
  simp only [dysonFermionicRectBlock_def, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
    show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]

private lemma col_symp_R_star1 (K₀ c d : ℕ) (j : Fin (DysonIndex.symplectic.gamma1 * d))
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun y ↦ superStar ((dysonStepRectSupermatrix .symplectic K₀ c d y).R j sympCol1).1) u =
      0 := by
  have heq : (fun y ↦ superStar
        ((dysonStepRectSupermatrix .symplectic K₀ c d y).R j sympCol1).1) =
      fun _ ↦ grassmannConjGen _ (rightChiIdx .symplectic K₀ c d ⟨0, by simp⟩
        (Fin.cast (by simp) j)) := by
    funext y
    simp only [sympCol1, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
      dysonOddLeftBlock_def,
      DysonIndex.symplectic_val, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply,
      finCongr_symm, finCongr_apply, superStar_grassmannGen]
  rw [heq, psOp_symp_chiConj]

private lemma col_symp_S (K₀ c d : ℕ) (i : Fin (DysonIndex.symplectic.gamma1 * d))
    (l : Fin (DysonIndex.symplectic.gamma1 * DysonIndex.symplectic.gamma2))
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun y ↦ ((dysonStepRectSupermatrix .symplectic K₀ c d y).S i l).1) u =
      -(sympColCoeff l • ((dysonStepRectSupermatrix .symplectic K₀ c d u).R i sympCol0).1) := by
  have heq : (fun y ↦ ((dysonStepRectSupermatrix .symplectic K₀ c d y).S i l).1) =
      fun y ↦ algebraMap ℂ _
        (y.2 (Fin.cast (by simp) l) (Fin.cast (by simp) i) ⟨0, by simp⟩ : ℂ) := by
    funext y
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
      coe_evenOfScalar, dysonFermionicRectBlock_def, DysonIndex.symplectic_val,
      show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.of_apply, finCongr_symm, finCongr_apply]
  rw [heq, psOp_symp_y]
  simp only [sympColCoeff, sympCol0, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
    dysonOddLeftBlock_def, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
    show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.of_apply, Equiv.symm_apply_apply, finCongr_symm, finCongr_apply,
    Submodule.coe_neg, smul_neg, neg_neg, Fin.val_cast]

private lemma col_symp_S_star (K₀ c d : ℕ) (j : Fin (DysonIndex.symplectic.gamma1 * d))
    (l : Fin (DysonIndex.symplectic.gamma1 * DysonIndex.symplectic.gamma2))
    (u : DysonStepBosonCoord .symplectic c d) :
    (parisiSourlasOp .symplectic K₀ c d).apply
      (fun y ↦ superStar ((dysonStepRectSupermatrix .symplectic K₀ c d y).S j l).1) u =
      sympColCoeff l •
        superStar ((dysonStepRectSupermatrix .symplectic K₀ c d u).R j sympCol1).1 := by
  have heq : (fun y ↦ superStar ((dysonStepRectSupermatrix .symplectic K₀ c d y).S j l).1) =
      fun y ↦ ((dysonStepRectSupermatrix .symplectic K₀ c d y).S j l).1 := by
    funext y
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
      coe_evenOfScalar, superStar_algebraMap_grassmann]
    congr 1
    simp only [dysonFermionicRectBlock_def, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
      show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
  rw [heq, col_symp_S]
  simp only [sympCol0, sympCol1, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
    dysonOddLeftBlock_def, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
    show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.of_apply, Equiv.symm_apply_apply, Submodule.coe_neg, superStar_grassmannGen,
    smul_neg, neg_neg]

/-! ### Section 3: Invariance `D_β(B₁) = 0` on All Four Blocks -/

private lemma unitary_sum_one {M : Type*} [AddCommMonoid M]
    (f : Fin (DysonIndex.unitary.gamma2 * DysonIndex.unitary.gamma1) → M) :
    ∑ k, f k = f ⟨0, by simp⟩ := by
  rw [Finset.sum_eq_single ⟨0, by simp⟩]
  · intro b _ hb; exact absurd (fin_eq_zero_of_eq_one (by simp) b) hb
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma unitary_sum_one' {M : Type*} [AddCommMonoid M]
    (f : Fin (DysonIndex.unitary.gamma1 * DysonIndex.unitary.gamma2) → M) :
    ∑ l, f l = f ⟨0, by simp⟩ := by
  rw [Finset.sum_eq_single ⟨0, by simp⟩]
  · intro b _ hb; exact absurd (fin_eq_zero_of_eq_one (by simp) b) hb
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `D_β` annihilates every entry of the top-left `P` block of `dysonStepWishartSupermatrix`. -/
theorem parisiSourlasOp_apply_stepWishart_P (β : DysonIndex) (K₀ c d : ℕ) (ψ : ℝ)
    (i j : Fin (β.gamma2 * c)) (u : DysonStepBosonCoord β c d) :
    (parisiSourlasOp β K₀ c d).apply
      (fun y ↦ ((dysonStepWishartSupermatrix β K₀ c d ψ y).P i j).1) u = 0 := by
  let D := parisiSourlasOp β K₀ c d
  have hrew : (fun y ↦ ((dysonStepWishartSupermatrix β K₀ c d ψ y).P i j).1) =
      fun y ↦ ((β.gammaTilde : ℂ)⁻¹) •
        ((∑ k, ((dysonStepRectSupermatrix β K₀ c d y).P i k).1 *
            superStar ((dysonStepRectSupermatrix β K₀ c d y).P j k).1) +
          ∑ l, ((dysonStepRectSupermatrix β K₀ c d y).Q i l).1 *
            (-superStar ((dysonStepRectSupermatrix β K₀ c d y).Q j l).1)) :=
    funext fun y ↦ dysonWickWishart_P_apply β _ ψ i j
  rw [hrew, D.apply_smul_const _ (grassmannDiffAt_add
      (grassmannDiffAt_sum _ fun k _ ↦ grassmannDiffAt_mul
        (grassmannDiffAt_stepRect_P β K₀ c d i k u)
        (grassmannDiffAt_stepRect_P_star β K₀ c d j k u))
      (grassmannDiffAt_sum _ fun l _ ↦ grassmannDiffAt_mul
        (grassmannDiffAt_stepRect_Q β K₀ c d i l u)
        (grassmannDiffAt_stepRect_Q_adj β K₀ c d j l u)))]
  suffices h0 : D.apply (fun y ↦
      (∑ k, ((dysonStepRectSupermatrix β K₀ c d y).P i k).1 *
          superStar ((dysonStepRectSupermatrix β K₀ c d y).P j k).1) +
        ∑ l, ((dysonStepRectSupermatrix β K₀ c d y).Q i l).1 *
          (-superStar ((dysonStepRectSupermatrix β K₀ c d y).Q j l).1)) u = 0 by
    rw [h0, smul_zero]
  rw [D.apply_add
      (grassmannDiffAt_sum _ fun k _ ↦ grassmannDiffAt_mul
        (grassmannDiffAt_stepRect_P β K₀ c d i k u)
        (grassmannDiffAt_stepRect_P_star β K₀ c d j k u))
      (grassmannDiffAt_sum _ fun l _ ↦ grassmannDiffAt_mul
        (grassmannDiffAt_stepRect_Q β K₀ c d i l u)
        (grassmannDiffAt_stepRect_Q_adj β K₀ c d j l u)),
    D.apply_sum _ (fun k _ ↦ grassmannDiffAt_mul
      (grassmannDiffAt_stepRect_P β K₀ c d i k u)
      (grassmannDiffAt_stepRect_P_star β K₀ c d j k u)),
    D.apply_sum _ (fun l _ ↦ grassmannDiffAt_mul
      (grassmannDiffAt_stepRect_Q β K₀ c d i l u)
      (grassmannDiffAt_stepRect_Q_adj β K₀ c d j l u))]
  simp_rw [oddLocalizationOp_apply_mul_even D (grassmannDiffAt_stepRect_P β K₀ c d i _ u)
      (grassmannDiffAt_stepRect_P_star β K₀ c d j _ u)
      ((dysonStepRectSupermatrix β K₀ c d u).P i _).2,
    oddLocalizationOp_apply_mul_odd D (grassmannDiffAt_stepRect_Q β K₀ c d i _ u)
      (grassmannDiffAt_stepRect_Q_adj β K₀ c d j _ u)
      ((dysonStepRectSupermatrix β K₀ c d u).Q i _).2]
  dsimp only [D]
  rcases β.eq_cases with rfl | rfl | rfl
  · rw [orth_sum_ferm]
    simp_rw [col_orth_P_star_eq, col_orth_P, col_orth_Q0, col_orth_Q1, col_orth_Q_adj0,
      col_orth_Q_adj1, col_orth_Q_adj0_eq, col_orth_P_star_eq]
    simp only [zero_mul, mul_zero, sub_zero, neg_mul, mul_neg, neg_neg,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    have hcomm : ∀ k,
        ((dysonStepRectSupermatrix .orthogonal K₀ c d u).Q i orthCol1).1 *
          ((dysonStepRectSupermatrix .orthogonal K₀ c d u).P j k).1 =
        ((dysonStepRectSupermatrix .orthogonal K₀ c d u).P j k).1 *
          ((dysonStepRectSupermatrix .orthogonal K₀ c d u).Q i orthCol1).1 := fun k ↦ by
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
        coe_evenOfScalar]
      exact (Algebra.commutes _ _).symm
    simp_rw [hcomm, smul_neg, Finset.sum_neg_distrib]
    abel
  · rw [unitary_sum_one, unitary_sum_one']
    rw [col_unitary_P, col_unitary_P_star, col_unitary_Q, col_unitary_Q_adj]
    simp [Fin.cast]
  · rw [symp_sum_bos]
    simp_rw [col_symp_P0, col_symp_P1, col_symp_P_star0, col_symp_P_star1, col_symp_Q,
      col_symp_Q_adj]
    simp only [zero_mul, mul_zero, zero_add, add_zero, mul_neg, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm, smul_neg, Finset.sum_neg_distrib,
      neg_neg]
    abel

/-- `D_β` annihilates every entry of the top-right `Q` block of `dysonStepWishartSupermatrix`. -/
theorem parisiSourlasOp_apply_stepWishart_Q (β : DysonIndex) (K₀ c d : ℕ) (ψ : ℝ)
    (i : Fin (β.gamma2 * c)) (j : Fin (β.gamma1 * d)) (u : DysonStepBosonCoord β c d) :
    (parisiSourlasOp β K₀ c d).apply
      (fun y ↦ ((dysonStepWishartSupermatrix β K₀ c d ψ y).Q i j).1) u = 0 := by
  let D := parisiSourlasOp β K₀ c d
  have hrew : (fun y ↦ ((dysonStepWishartSupermatrix β K₀ c d ψ y).Q i j).1) =
      fun y ↦ (Complex.exp (Complex.I * (ψ : ℂ) / 2) * (β.gammaTilde : ℂ)⁻¹) •
        ((∑ k, ((dysonStepRectSupermatrix β K₀ c d y).P i k).1 *
            superStar ((dysonStepRectSupermatrix β K₀ c d y).R j k).1) +
          ∑ l, ((dysonStepRectSupermatrix β K₀ c d y).Q i l).1 *
            superStar ((dysonStepRectSupermatrix β K₀ c d y).S j l).1) :=
    funext fun y ↦ dysonWickWishart_Q_apply β _ ψ i j
  rw [hrew, D.apply_smul_const _ (grassmannDiffAt_add
      (grassmannDiffAt_sum _ fun k _ ↦ grassmannDiffAt_mul
        (grassmannDiffAt_stepRect_P β K₀ c d i k u)
        (grassmannDiffAt_stepRect_R_star β K₀ c d j k u))
      (grassmannDiffAt_sum _ fun l _ ↦ grassmannDiffAt_mul
        (grassmannDiffAt_stepRect_Q β K₀ c d i l u)
        (grassmannDiffAt_stepRect_S_star β K₀ c d j l u)))]
  suffices h0 : D.apply (fun y ↦
      (∑ k, ((dysonStepRectSupermatrix β K₀ c d y).P i k).1 *
          superStar ((dysonStepRectSupermatrix β K₀ c d y).R j k).1) +
        ∑ l, ((dysonStepRectSupermatrix β K₀ c d y).Q i l).1 *
          superStar ((dysonStepRectSupermatrix β K₀ c d y).S j l).1) u = 0 by
    rw [h0, smul_zero]
  rw [D.apply_add
      (grassmannDiffAt_sum _ fun k _ ↦ grassmannDiffAt_mul
        (grassmannDiffAt_stepRect_P β K₀ c d i k u)
        (grassmannDiffAt_stepRect_R_star β K₀ c d j k u))
      (grassmannDiffAt_sum _ fun l _ ↦ grassmannDiffAt_mul
        (grassmannDiffAt_stepRect_Q β K₀ c d i l u)
        (grassmannDiffAt_stepRect_S_star β K₀ c d j l u)),
    D.apply_sum _ (fun k _ ↦ grassmannDiffAt_mul
      (grassmannDiffAt_stepRect_P β K₀ c d i k u)
      (grassmannDiffAt_stepRect_R_star β K₀ c d j k u)),
    D.apply_sum _ (fun l _ ↦ grassmannDiffAt_mul
      (grassmannDiffAt_stepRect_Q β K₀ c d i l u)
      (grassmannDiffAt_stepRect_S_star β K₀ c d j l u))]
  simp_rw [oddLocalizationOp_apply_mul_even D (grassmannDiffAt_stepRect_P β K₀ c d i _ u)
      (grassmannDiffAt_stepRect_R_star β K₀ c d j _ u)
      ((dysonStepRectSupermatrix β K₀ c d u).P i _).2,
    oddLocalizationOp_apply_mul_odd D (grassmannDiffAt_stepRect_Q β K₀ c d i _ u)
      (grassmannDiffAt_stepRect_S_star β K₀ c d j _ u)
      ((dysonStepRectSupermatrix β K₀ c d u).Q i _).2]
  dsimp only [D]
  rcases β.eq_cases with rfl | rfl | rfl
  · rw [orth_sum_ferm]
    simp_rw [col_orth_P, col_orth_R_star, col_orth_Q0, col_orth_Q1, col_orth_S_star0,
      col_orth_S_star1]
    simp only [zero_mul, mul_zero, sub_zero, zero_sub, neg_mul, mul_neg, neg_neg,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      smul_neg, Finset.sum_neg_distrib]
    abel
  · rw [unitary_sum_one, unitary_sum_one']
    rw [col_unitary_P, col_unitary_R_star, col_unitary_Q, col_unitary_S_star]
    simp [Fin.cast]
  · rw [symp_sum_bos]
    simp_rw [col_symp_P0, col_symp_P1, col_symp_R_star0, col_symp_R_star1, col_symp_Q,
      col_symp_S_star]
    simp only [zero_mul, mul_zero, zero_add, add_zero, mul_neg, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm]
    abel

/-- `D_β` annihilates every entry of the bottom-left `R` block of `dysonStepWishartSupermatrix`. -/
theorem parisiSourlasOp_apply_stepWishart_R (β : DysonIndex) (K₀ c d : ℕ) (ψ : ℝ)
    (i : Fin (β.gamma1 * d)) (j : Fin (β.gamma2 * c)) (u : DysonStepBosonCoord β c d) :
    (parisiSourlasOp β K₀ c d).apply
      (fun y ↦ ((dysonStepWishartSupermatrix β K₀ c d ψ y).R i j).1) u = 0 := by
  let D := parisiSourlasOp β K₀ c d
  have hrew : (fun y ↦ ((dysonStepWishartSupermatrix β K₀ c d ψ y).R i j).1) =
      fun y ↦ (Complex.exp (Complex.I * (ψ : ℂ) / 2) * (β.gammaTilde : ℂ)⁻¹) •
        ((∑ k, ((dysonStepRectSupermatrix β K₀ c d y).R i k).1 *
            superStar ((dysonStepRectSupermatrix β K₀ c d y).P j k).1) +
          ∑ l, ((dysonStepRectSupermatrix β K₀ c d y).S i l).1 *
            (-superStar ((dysonStepRectSupermatrix β K₀ c d y).Q j l).1)) :=
    funext fun y ↦ dysonWickWishart_R_apply β _ ψ i j
  rw [hrew, D.apply_smul_const _ (grassmannDiffAt_add
      (grassmannDiffAt_sum _ fun k _ ↦ grassmannDiffAt_mul
        (grassmannDiffAt_stepRect_R β K₀ c d i k u)
        (grassmannDiffAt_stepRect_P_star β K₀ c d j k u))
      (grassmannDiffAt_sum _ fun l _ ↦ grassmannDiffAt_mul
        (grassmannDiffAt_stepRect_S β K₀ c d i l u)
        (grassmannDiffAt_stepRect_Q_adj β K₀ c d j l u)))]
  suffices h0 : D.apply (fun y ↦
      (∑ k, ((dysonStepRectSupermatrix β K₀ c d y).R i k).1 *
          superStar ((dysonStepRectSupermatrix β K₀ c d y).P j k).1) +
        ∑ l, ((dysonStepRectSupermatrix β K₀ c d y).S i l).1 *
          (-superStar ((dysonStepRectSupermatrix β K₀ c d y).Q j l).1)) u = 0 by
    rw [h0, smul_zero]
  rw [D.apply_add
      (grassmannDiffAt_sum _ fun k _ ↦ grassmannDiffAt_mul
        (grassmannDiffAt_stepRect_R β K₀ c d i k u)
        (grassmannDiffAt_stepRect_P_star β K₀ c d j k u))
      (grassmannDiffAt_sum _ fun l _ ↦ grassmannDiffAt_mul
        (grassmannDiffAt_stepRect_S β K₀ c d i l u)
        (grassmannDiffAt_stepRect_Q_adj β K₀ c d j l u)),
    D.apply_sum _ (fun k _ ↦ grassmannDiffAt_mul
      (grassmannDiffAt_stepRect_R β K₀ c d i k u)
      (grassmannDiffAt_stepRect_P_star β K₀ c d j k u)),
    D.apply_sum _ (fun l _ ↦ grassmannDiffAt_mul
      (grassmannDiffAt_stepRect_S β K₀ c d i l u)
      (grassmannDiffAt_stepRect_Q_adj β K₀ c d j l u))]
  simp_rw [oddLocalizationOp_apply_mul_odd D (grassmannDiffAt_stepRect_R β K₀ c d i _ u)
      (grassmannDiffAt_stepRect_P_star β K₀ c d j _ u)
      ((dysonStepRectSupermatrix β K₀ c d u).R i _).2,
    oddLocalizationOp_apply_mul_even D (grassmannDiffAt_stepRect_S β K₀ c d i _ u)
      (grassmannDiffAt_stepRect_Q_adj β K₀ c d j _ u)
      ((dysonStepRectSupermatrix β K₀ c d u).S i _).2]
  dsimp only [D]
  rcases β.eq_cases with rfl | rfl | rfl
  · rw [orth_sum_ferm]
    simp_rw [col_orth_P_star_eq, col_orth_R, col_orth_P, col_orth_S0, col_orth_S1,
      col_orth_Q_adj0, col_orth_Q_adj1, col_orth_Q_adj0_eq, col_orth_P_star_eq]
    simp only [zero_mul, mul_zero, add_zero, mul_neg, smul_neg, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    abel
  · rw [unitary_sum_one, unitary_sum_one']
    rw [col_unitary_R, col_unitary_P_star, col_unitary_S, col_unitary_Q_adj]
    simp [Fin.cast]
  · rw [symp_sum_bos]
    simp_rw [col_symp_R0, col_symp_R1, col_symp_P_star0, col_symp_P_star1, col_symp_S,
      col_symp_Q_adj]
    simp only [zero_mul, mul_zero, zero_sub, sub_zero, neg_mul, mul_neg, neg_neg,
      Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm,
      smul_neg, Finset.sum_neg_distrib]
    abel

/-- `D_β` annihilates every entry of the bottom-right `S` block of
`dysonStepWishartSupermatrix`. -/
theorem parisiSourlasOp_apply_stepWishart_S (β : DysonIndex) (K₀ c d : ℕ) (ψ : ℝ)
    (i j : Fin (β.gamma1 * d)) (u : DysonStepBosonCoord β c d) :
    (parisiSourlasOp β K₀ c d).apply
      (fun y ↦ ((dysonStepWishartSupermatrix β K₀ c d ψ y).S i j).1) u = 0 := by
  let D := parisiSourlasOp β K₀ c d
  have hrew : (fun y ↦ ((dysonStepWishartSupermatrix β K₀ c d ψ y).S i j).1) =
      fun y ↦ (Complex.exp (Complex.I * (ψ : ℂ) / 2) *
          (Complex.exp (Complex.I * (ψ : ℂ) / 2) * (β.gammaTilde : ℂ)⁻¹)) •
        ((∑ k, ((dysonStepRectSupermatrix β K₀ c d y).R i k).1 *
            superStar ((dysonStepRectSupermatrix β K₀ c d y).R j k).1) +
          ∑ l, ((dysonStepRectSupermatrix β K₀ c d y).S i l).1 *
            superStar ((dysonStepRectSupermatrix β K₀ c d y).S j l).1) :=
    funext fun y ↦ dysonWickWishart_S_apply β _ ψ i j
  rw [hrew, D.apply_smul_const _ (grassmannDiffAt_add
      (grassmannDiffAt_sum _ fun k _ ↦ grassmannDiffAt_mul
        (grassmannDiffAt_stepRect_R β K₀ c d i k u)
        (grassmannDiffAt_stepRect_R_star β K₀ c d j k u))
      (grassmannDiffAt_sum _ fun l _ ↦ grassmannDiffAt_mul
        (grassmannDiffAt_stepRect_S β K₀ c d i l u)
        (grassmannDiffAt_stepRect_S_star β K₀ c d j l u)))]
  suffices h0 : D.apply (fun y ↦
      (∑ k, ((dysonStepRectSupermatrix β K₀ c d y).R i k).1 *
          superStar ((dysonStepRectSupermatrix β K₀ c d y).R j k).1) +
        ∑ l, ((dysonStepRectSupermatrix β K₀ c d y).S i l).1 *
          superStar ((dysonStepRectSupermatrix β K₀ c d y).S j l).1) u = 0 by
    rw [h0, smul_zero]
  rw [D.apply_add
      (grassmannDiffAt_sum _ fun k _ ↦ grassmannDiffAt_mul
        (grassmannDiffAt_stepRect_R β K₀ c d i k u)
        (grassmannDiffAt_stepRect_R_star β K₀ c d j k u))
      (grassmannDiffAt_sum _ fun l _ ↦ grassmannDiffAt_mul
        (grassmannDiffAt_stepRect_S β K₀ c d i l u)
        (grassmannDiffAt_stepRect_S_star β K₀ c d j l u)),
    D.apply_sum _ (fun k _ ↦ grassmannDiffAt_mul
      (grassmannDiffAt_stepRect_R β K₀ c d i k u)
      (grassmannDiffAt_stepRect_R_star β K₀ c d j k u)),
    D.apply_sum _ (fun l _ ↦ grassmannDiffAt_mul
      (grassmannDiffAt_stepRect_S β K₀ c d i l u)
      (grassmannDiffAt_stepRect_S_star β K₀ c d j l u))]
  simp_rw [oddLocalizationOp_apply_mul_odd D (grassmannDiffAt_stepRect_R β K₀ c d i _ u)
      (grassmannDiffAt_stepRect_R_star β K₀ c d j _ u)
      ((dysonStepRectSupermatrix β K₀ c d u).R i _).2,
    oddLocalizationOp_apply_mul_even D (grassmannDiffAt_stepRect_S β K₀ c d i _ u)
      (grassmannDiffAt_stepRect_S_star β K₀ c d j _ u)
      ((dysonStepRectSupermatrix β K₀ c d u).S i _).2]
  dsimp only [D]
  rcases β.eq_cases with rfl | rfl | rfl
  · rw [orth_sum_ferm]
    simp_rw [col_orth_R, col_orth_R_star, col_orth_S0, col_orth_S1, col_orth_S_star0,
      col_orth_S_star1]
    simp only [zero_mul, mul_zero, add_zero, zero_add, mul_neg,
      Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    abel
  · rw [unitary_sum_one, unitary_sum_one']
    rw [col_unitary_R, col_unitary_R_star, col_unitary_S, col_unitary_S_star]
    simp [Fin.cast]
  · rw [symp_sum_bos]
    simp_rw [col_symp_R0, col_symp_R1, col_symp_R_star0, col_symp_R_star1, col_symp_S,
      col_symp_S_star]
    simp only [zero_mul, mul_zero, zero_sub, sub_zero, neg_mul, mul_neg, neg_neg,
      Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm,
      Finset.sum_neg_distrib]
    abel

end PaperLib.ProbabilityTheory

end
