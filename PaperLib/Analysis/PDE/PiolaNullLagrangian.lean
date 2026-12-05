/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import TauCeti.Analysis.Calculus.FDeriv.Adjugate

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Matrix

/-!
# 3D Piola Identity, Levi-Civita Cofactor Algebra, and Polyconvex Null-Lagrangian Laws

Develops the 3D Levi-Civita symbol, the cofactor matrix
$\mathrm{cof}(F) = (\mathrm{adj}\, F)^{\mathsf{T}}$ and its symmetric bilinear polarization on
`Matrix (Fin 3) (Fin 3) ℝ`, Fréchet derivatives and exact relative-flux Taylor remainders, the 3D
Piola identity for curl-free matrix fields and $C^2$ deformations, and Qin's polyconvex
null-Lagrangian evolution identities.

## Main declarations

* `Matrix.leviCivita3`, `Matrix.sum_leviCivita3_mul_leviCivita3`,
  `Matrix.det_fin_three_eq_leviCivita3`, `Matrix.det_fin_three_eq_sixth_leviCivita3`.
* `Matrix.cofactor3`, `Matrix.cofactor3_apply_eq_leviCivita3`, `Matrix.mul_cofactor3_transpose`,
  `Matrix.cofactor3Bilin`, `Matrix.cofactor3_add`, `Matrix.det_add_fin_three`.
* `Matrix.fderiv_det_eq_frobInner_cofactor3`, `Matrix.fderiv_cofactor3_apply`,
  `Matrix.cofactor3_apply_sub_fderiv`, `Matrix.det_sub_fderiv_fin_three`, `Matrix.cofactorFlux3`,
  `Matrix.cofactorFlux3_rel`, `Matrix.detFlux3`, `Matrix.detFlux3_rel`,
  `Matrix.detFlux3_rel_eq_leviCivita3`.
* `Matrix.sum_fderiv_cofactor3_eq_zero_of_comm`, `Matrix.deformationGrad3`,
  `Matrix.sum_fderiv_cofactor3_deformationGrad3_eq_zero`, `Matrix.deformationVel3`,
  `Matrix.deriv_det_eq_sum_fderiv_detFlux3_of_comm`,
  `Matrix.deriv_cofactor3_eq_sum_fderiv_cofactorFlux3_of_comm`,
  `Matrix.deriv_det_deformationGrad3_eq_sum_fderiv_detFlux3`,
  `Matrix.deriv_cofactor3_deformationGrad3_eq_sum_fderiv_cofactorFlux3`.
* `Matrix.exists_nondiag_cofactor3_witness`, `Matrix.exists_noncurlfree_cofactor3_div_ne_zero`,
  `Matrix.exists_detFlux3_rel_cross_term_ne_zero`.
-/

@[expose] public section

namespace Matrix

open scoped Matrix Matrix.Norms.Operator Topology

/-! ### Three-dimensional Levi-Civita symbol and contractions -/

/-- The 3D Levi-Civita permutation symbol $\varepsilon_{ijk} \in \{-1, 0, 1\}$. -/
def leviCivita3 (i j k : Fin 3) : ℝ :=
  match i.val, j.val, k.val with
  | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
  | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
  | _, _, _ => 0

/-- Definitional pattern-matching formula for `Matrix.leviCivita3`. -/
lemma leviCivita3_def (i j k : Fin 3) :
    leviCivita3 i j k = match i.val, j.val, k.val with
      | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
      | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
      | _, _, _ => 0 := rfl

@[simp, grind =] lemma leviCivita3_012 : leviCivita3 0 1 2 = 1 := rfl

@[simp, grind =] lemma leviCivita3_120 : leviCivita3 1 2 0 = 1 := rfl

@[simp, grind =] lemma leviCivita3_201 : leviCivita3 2 0 1 = 1 := rfl

@[simp, grind =] lemma leviCivita3_021 : leviCivita3 0 2 1 = -1 := rfl

@[simp, grind =] lemma leviCivita3_210 : leviCivita3 2 1 0 = -1 := rfl

@[simp, grind =] lemma leviCivita3_102 : leviCivita3 1 0 2 = -1 := rfl

@[simp, grind =] lemma leviCivita3_self_left (i k : Fin 3) : leviCivita3 i i k = 0 := by
  fin_cases i <;> fin_cases k <;> rfl

@[simp, grind =] lemma leviCivita3_self_right (i j : Fin 3) : leviCivita3 i j j = 0 := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =] lemma leviCivita3_self_outer (i j : Fin 3) : leviCivita3 i j i = 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Antisymmetry of `Matrix.leviCivita3` under swapping the first two indices. -/
lemma leviCivita3_swap_left (i j k : Fin 3) : leviCivita3 j i k = -leviCivita3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [leviCivita3]

/-- Antisymmetry of `Matrix.leviCivita3` under swapping the last two indices. -/
lemma leviCivita3_swap_right (i j k : Fin 3) : leviCivita3 i k j = -leviCivita3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [leviCivita3]

/-- Antisymmetry of `Matrix.leviCivita3` under swapping the outer two indices. -/
lemma leviCivita3_swap_outer (i j k : Fin 3) : leviCivita3 k j i = -leviCivita3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [leviCivita3]

/-- Cyclic invariance of `Matrix.leviCivita3`. -/
lemma leviCivita3_cyclic (i j k : Fin 3) : leviCivita3 j k i = leviCivita3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- Every value of `Matrix.leviCivita3` belongs to `{1, -1, 0}`. -/
lemma leviCivita3_mem_values (i j k : Fin 3) :
    leviCivita3 i j k = 1 ∨ leviCivita3 i j k = -1 ∨ leviCivita3 i j k = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita3]

/-- Every value of `Matrix.leviCivita3` has absolute value at most `1`. -/
lemma abs_leviCivita3_le_one (i j k : Fin 3) : |leviCivita3 i j k| ≤ 1 := by
  rcases leviCivita3_mem_values i j k with h | h | h <;> rw [h] <;> norm_num

/-- One-index $\varepsilon$--$\delta$ contraction identity. -/
theorem sum_leviCivita3_mul_leviCivita3 (i j p q : Fin 3) :
    ∑ k : Fin 3, leviCivita3 i j k * leviCivita3 p q k =
      (if i = p then (1 : ℝ) else 0) * (if j = q then 1 else 0) -
        (if i = q then 1 else 0) * (if j = p then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
    simp [Fin.sum_univ_three, leviCivita3]

/-- Two-index $\varepsilon$--$\delta$ contraction identity. -/
theorem sum_sum_leviCivita3_mul_leviCivita3 (i p : Fin 3) :
    ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * leviCivita3 p j k =
      if i = p then (2 : ℝ) else 0 := by
  fin_cases i <;> fin_cases p <;> simp [Fin.sum_univ_three, leviCivita3] <;> norm_num

/-- Full three-index contraction identity: $\sum_{i, j, k} \varepsilon_{ijk}^2 = 6$. -/
theorem sum_sum_sum_leviCivita3_sq :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k ^ 2 = 6 := by
  simp [Fin.sum_univ_three, leviCivita3]; norm_num

/-- Levi-Civita expansion of the $3 \times 3$ determinant along the three rows of `F`. -/
theorem det_fin_three_eq_leviCivita3 (F : Matrix (Fin 3) (Fin 3) ℝ) :
    F.det = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      leviCivita3 i j k * F 0 i * F 1 j * F 2 k := by
  rw [Matrix.det_fin_three]; simp [Fin.sum_univ_three, leviCivita3]; ring

/-- Fully symmetric six-index Levi-Civita expansion of the $3 \times 3$ determinant. -/
theorem det_fin_three_eq_sixth_leviCivita3 (F : Matrix (Fin 3) (Fin 3) ℝ) :
    F.det = (1 / 6 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      ∑ α : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
        leviCivita3 i j k * leviCivita3 α β γ * F i α * F j β * F k γ := by
  have hinner (i j k : Fin 3) :
      ∑ α, ∑ β, ∑ γ, leviCivita3 i j k * leviCivita3 α β γ * F i α * F j β * F k γ =
        leviCivita3 i j k ^ 2 * F.det := by
    by_cases h : leviCivita3 i j k = 0
    · simp [h]
    · rw [Matrix.det_fin_three]; fin_cases i <;> fin_cases j <;> fin_cases k
      all_goals try (exfalso; exact h rfl)
      all_goals simp [Fin.sum_univ_three, leviCivita3]; ring
  simp_rw [hinner, ← Finset.sum_mul, sum_sum_sum_leviCivita3_sq]; ring

/-! ### Three-dimensional cofactor matrix and bilinear polarization -/

/-- The $3 \times 3$ cofactor matrix $\mathrm{cof}(F) = (\mathrm{adj}\, F)^{\mathsf{T}}$. -/
def cofactor3 (F : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := F.adjugateᵀ

/-- Definitional formula for `Matrix.cofactor3` as the transpose of `Matrix.adjugate`. -/
lemma cofactor3_def (F : Matrix (Fin 3) (Fin 3) ℝ) : cofactor3 F = F.adjugateᵀ := rfl

@[simp, grind =] lemma cofactor3_apply (F : Matrix (Fin 3) (Fin 3) ℝ) (i α : Fin 3) :
    cofactor3 F i α = F.adjugate α i := rfl

@[simp, grind =] lemma cofactor3_zero : cofactor3 0 = 0 := by
  ext i α; rw [cofactor3_apply, Matrix.adjugate_apply, Matrix.det_fin_three]
  fin_cases i <;> fin_cases α <;> simp

@[simp, grind =] lemma cofactor3_one : cofactor3 1 = 1 := by
  rw [cofactor3_def, Matrix.adjugate_one, Matrix.transpose_one]

@[simp, grind =] lemma cofactor3_transpose (F : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3 Fᵀ = (cofactor3 F)ᵀ := by
  rw [cofactor3_def, cofactor3_def, ← Matrix.adjugate_transpose]

@[simp, grind =] lemma cofactor3_smul (c : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3 (c • F) = c ^ 2 • cofactor3 F := by
  rw [cofactor3_def, cofactor3_def, Matrix.adjugate_smul, Matrix.transpose_smul]
  norm_num [Fintype.card_fin]

@[simp, grind =] lemma cofactor3_neg (F : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3 (-F) = cofactor3 F := by simpa using cofactor3_smul (-1) F

/-- Multiplicativity of `Matrix.cofactor3`. -/
theorem cofactor3_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3 (A * B) = cofactor3 A * cofactor3 B := by
  simp only [cofactor3_def, Matrix.adjugate_mul_distrib, Matrix.transpose_mul]

/-- Right cofactor-determinant identity $F (\mathrm{cof}\, F)^{\mathsf{T}} = (\det F)\, I$. -/
theorem mul_cofactor3_transpose (F : Matrix (Fin 3) (Fin 3) ℝ) :
    F * (cofactor3 F)ᵀ = F.det • 1 := by
  rw [cofactor3_def, Matrix.transpose_transpose, Matrix.mul_adjugate]

/-- Left cofactor-determinant identity $(\mathrm{cof}\, F)^{\mathsf{T}} F = (\det F)\, I$. -/
theorem cofactor3_transpose_mul (F : Matrix (Fin 3) (Fin 3) ℝ) :
    (cofactor3 F)ᵀ * F = F.det • 1 := by
  rw [cofactor3_def, Matrix.transpose_transpose, Matrix.adjugate_mul]

/-- Cofactor-determinant Frobenius pairing:
$\langle \mathrm{cof}(F), F \rangle_{\mathrm{F}} = 3 \det F$. -/
theorem frobInner_cofactor3_self (F : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner (cofactor3 F) F = 3 * F.det := by
  rw [frobInner_comm, frobInner_def, mul_cofactor3_transpose, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin]; simp only [Nat.cast_ofNat, smul_eq_mul]; ring

/-- Determinant of the $3 \times 3$ cofactor matrix: $\det(\mathrm{cof}\, F) = (\det F)^2$. -/
theorem det_cofactor3 (F : Matrix (Fin 3) (Fin 3) ℝ) : (cofactor3 F).det = F.det ^ 2 := by
  rw [cofactor3_def, Matrix.det_transpose, Matrix.det_adjugate]; norm_num [Fintype.card_fin]

/-- Exact Levi-Civita formula for `Matrix.cofactor3`. -/
theorem cofactor3_apply_eq_leviCivita3 (F : Matrix (Fin 3) (Fin 3) ℝ) (i α : Fin 3) :
    cofactor3 F i α =
      (1 / 2 : ℝ) * ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
        leviCivita3 i j k * leviCivita3 α β γ * F j β * F k γ := by
  rw [cofactor3_apply, Matrix.adjugate_apply, Matrix.det_fin_three]
  fin_cases i <;> fin_cases α <;>
    simp [Fin.sum_univ_three, Matrix.updateRow_apply, leviCivita3] <;> ring

/-- Symmetric bilinear polarization of `Matrix.cofactor3`. -/
def cofactor3Bilin (F H : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k γ ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∑ α : Fin 3, ∑ β : Fin 3,
    leviCivita3 i j k * leviCivita3 α β γ * F j β * H i α

/-- Definitional matrix formula for `Matrix.cofactor3Bilin`. -/
lemma cofactor3Bilin_def (F H : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3Bilin F H = Matrix.of fun k γ ↦
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ α : Fin 3, ∑ β : Fin 3,
        leviCivita3 i j k * leviCivita3 α β γ * F j β * H i α := rfl

@[simp, grind =] lemma cofactor3Bilin_apply (F H : Matrix (Fin 3) (Fin 3) ℝ) (k γ : Fin 3) :
    cofactor3Bilin F H k γ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ α : Fin 3, ∑ β : Fin 3,
      leviCivita3 i j k * leviCivita3 α β γ * F j β * H i α := rfl

/-- Symmetry of `Matrix.cofactor3Bilin` in its two matrix arguments. -/
lemma cofactor3Bilin_comm (F H : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3Bilin F H = cofactor3Bilin H F := by
  ext k γ; simp only [cofactor3Bilin_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ by
    rw [leviCivita3_swap_left i j k, leviCivita3_swap_left α β γ]; ring

@[simp, grind =] lemma cofactor3Bilin_add_left (F₁ F₂ H : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3Bilin (F₁ + F₂) H = cofactor3Bilin F₁ H + cofactor3Bilin F₂ H := by
  ext k γ; simp only [cofactor3Bilin_apply, Matrix.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]

@[simp, grind =] lemma cofactor3Bilin_add_right (F H₁ H₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3Bilin F (H₁ + H₂) = cofactor3Bilin F H₁ + cofactor3Bilin F H₂ := by
  rw [cofactor3Bilin_comm, cofactor3Bilin_add_left, cofactor3Bilin_comm H₁ F,
    cofactor3Bilin_comm H₂ F]

@[simp, grind =] lemma cofactor3Bilin_smul_left (c : ℝ) (F H : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3Bilin (c • F) H = c • cofactor3Bilin F H := by
  ext k γ; simp only [cofactor3Bilin_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

@[simp, grind =] lemma cofactor3Bilin_smul_right (c : ℝ) (F H : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3Bilin F (c • H) = c • cofactor3Bilin F H := by
  rw [cofactor3Bilin_comm, cofactor3Bilin_smul_left, cofactor3Bilin_comm]

@[simp, grind =] lemma cofactor3Bilin_zero_left (H : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3Bilin 0 H = 0 := by ext k γ; simp [cofactor3Bilin_apply]

@[simp, grind =] lemma cofactor3Bilin_zero_right (F : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3Bilin F 0 = 0 := by rw [cofactor3Bilin_comm, cofactor3Bilin_zero_left]

@[simp, grind =] lemma cofactor3Bilin_neg_left (F H : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3Bilin (-F) H = -cofactor3Bilin F H := by simpa using cofactor3Bilin_smul_left (-1) F H

@[simp, grind =] lemma cofactor3Bilin_neg_right (F H : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3Bilin F (-H) = -cofactor3Bilin F H := by simpa using cofactor3Bilin_smul_right (-1) F H

@[simp, grind =] lemma cofactor3Bilin_sub_left (F₁ F₂ H : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3Bilin (F₁ - F₂) H = cofactor3Bilin F₁ H - cofactor3Bilin F₂ H := by
  rw [sub_eq_add_neg, cofactor3Bilin_add_left, cofactor3Bilin_neg_left, sub_eq_add_neg]

@[simp, grind =] lemma cofactor3Bilin_sub_right (F H₁ H₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3Bilin F (H₁ - H₂) = cofactor3Bilin F H₁ - cofactor3Bilin F H₂ := by
  rw [sub_eq_add_neg, cofactor3Bilin_add_right, cofactor3Bilin_neg_right, sub_eq_add_neg]

private lemma half_sum_leviCivita3_symm (F H : Matrix (Fin 3) (Fin 3) ℝ) (k γ : Fin 3) :
    (1 / 2 : ℝ) * ∑ i, ∑ j, ∑ α, ∑ β,
        leviCivita3 k i j * leviCivita3 γ α β * (F i α * H j β + F j β * H i α) =
      cofactor3Bilin F H k γ := by
  have hswap :
      ∑ i, ∑ j, ∑ α, ∑ β, leviCivita3 k i j * leviCivita3 γ α β * F i α * H j β =
      ∑ i, ∑ j, ∑ α, ∑ β, leviCivita3 k i j * leviCivita3 γ α β * F j β * H i α := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ by
      rw [leviCivita3_swap_right k i j, leviCivita3_swap_right γ α β]; ring
  have hcyc :
      ∑ i, ∑ j, ∑ α, ∑ β, leviCivita3 k i j * leviCivita3 γ α β * F j β * H i α =
        cofactor3Bilin F H k γ := by
    rw [cofactor3Bilin_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
        rw [leviCivita3_cyclic k i j, leviCivita3_cyclic γ α β]
  simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]; rw [hswap, hcyc]; ring

/-- Diagonal evaluation $\mathrm{cofBilin}(F, F) = 2\,\mathrm{cof}(F)$. -/
theorem cofactor3Bilin_self (F : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3Bilin F F = (2 : ℝ) • cofactor3 F := by
  ext k γ; rw [← half_sum_leviCivita3_symm, Matrix.smul_apply, smul_eq_mul,
    cofactor3_apply_eq_leviCivita3]; simp_rw [← mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

/-- Exact quadratic expansion of `Matrix.cofactor3` under matrix addition. -/
theorem cofactor3_add (F H : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactor3 (F + H) = cofactor3 F + cofactor3Bilin F H + cofactor3 H := by
  have h2 := cofactor3Bilin_self (F + H)
  rw [cofactor3Bilin_add_left, cofactor3Bilin_add_right, cofactor3Bilin_add_right,
    cofactor3Bilin_self, cofactor3Bilin_self, cofactor3Bilin_comm H F] at h2
  ext k γ; have hpt := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M k γ) h2
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hpt ⊢; linarith

private lemma frobInner_cofactor3Bilin_self_left (F H : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner (cofactor3Bilin F H) F = 2 * frobInner (cofactor3 F) H := by
  let g (i j k α β γ : Fin 3) : ℝ :=
    leviCivita3 i j k * leviCivita3 α β γ * F j β * F k γ * H i α
  have hlhs : frobInner (cofactor3Bilin F H) F =
      ∑ k, ∑ γ, ∑ i, ∑ j, ∑ α, ∑ β, g i j k α β γ := by
    rw [frobInner_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [cofactor3Bilin_apply]; simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by simp only [g]; ring
  have hrhs : 2 * frobInner (cofactor3 F) H =
      ∑ i, ∑ α, ∑ j, ∑ k, ∑ β, ∑ γ, g i j k α β γ := by
    rw [frobInner_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [cofactor3_apply_eq_leviCivita3, ← mul_assoc, ← mul_assoc,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]; simp_rw [Finset.sum_mul]; rfl
  have h1 (k : Fin 3) : ∑ γ, ∑ i, ∑ j, ∑ α, ∑ β, g i j k α β γ =
      ∑ i, ∑ j, ∑ α, ∑ β, ∑ γ, g i j k α β γ := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
  rw [hlhs, hrhs]; simp_rw [h1]; conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm.symm

/-- Exact cubic expansion of the $3 \times 3$ determinant. -/
theorem det_add_fin_three (F H : Matrix (Fin 3) (Fin 3) ℝ) :
    (F + H).det = F.det + frobInner (cofactor3 F) H + frobInner F (cofactor3 H) + H.det := by
  have h1 := frobInner_cofactor3Bilin_self_left F H
  have h2 : frobInner (cofactor3Bilin F H) H = 2 * frobInner F (cofactor3 H) := by
    rw [cofactor3Bilin_comm, frobInner_comm F]; exact frobInner_cofactor3Bilin_self_left H F
  have h3 := frobInner_cofactor3_self (F + H)
  rw [cofactor3_add, frobInner_add_left, frobInner_add_left, frobInner_add_right,
    frobInner_add_right, frobInner_add_right, frobInner_cofactor3_self, frobInner_cofactor3_self,
    h1, h2, frobInner_comm (cofactor3 H) F] at h3; linarith

/-- Exact cubic polynomial expansion of $\det(F + t H)$ for $3 \times 3$ real matrices. -/
theorem det_add_smul_fin_three (F H : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    (F + t • H).det = F.det + t * frobInner (cofactor3 F) H +
      t ^ 2 * frobInner F (cofactor3 H) + t ^ 3 * H.det := by
  rw [det_add_fin_three, frobInner_smul_right, cofactor3_smul, frobInner_smul_right,
    Matrix.det_smul, Fintype.card_fin]

/-! ### Fréchet derivatives and exact relative-flux Taylor remainders -/

private noncomputable def entryCLM (i α : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  { toLinearMap :=
      { toFun := fun M ↦ M i α, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    cont := (continuous_apply α).comp (continuous_apply i) }

private noncomputable def coordCLM (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

/-- Jacobi's formula on `Matrix (Fin 3) (Fin 3) ℝ` in Frobenius-cofactor form. -/
theorem fderiv_det_eq_frobInner_cofactor3 (F H : Matrix (Fin 3) (Fin 3) ℝ) :
    fderiv ℝ Matrix.det F H = frobInner (cofactor3 F) H := by
  rw [Matrix.fderiv_det_apply_adjugate, frobInner_def, cofactor3_def, ← Matrix.transpose_mul,
    Matrix.trace_transpose, Matrix.trace_mul_comm]

/-- Explicit entrywise sum form of Jacobi's formula on `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem fderiv_det_eq_sum_cofactor3 (F H : Matrix (Fin 3) (Fin 3) ℝ) :
    fderiv ℝ Matrix.det F H = ∑ i : Fin 3, ∑ α : Fin 3, cofactor3 F i α * H i α := by
  rw [fderiv_det_eq_frobInner_cofactor3, frobInner_eq_sum]

/-- Exact Taylor remainder of `Matrix.det` on `Matrix (Fin 3) (Fin 3) ℝ` at `Fbar`. -/
theorem det_sub_fderiv_fin_three (F Fbar : Matrix (Fin 3) (Fin 3) ℝ) :
    F.det - Fbar.det - fderiv ℝ Matrix.det Fbar (F - Fbar) =
      frobInner Fbar (cofactor3 (F - Fbar)) + (F - Fbar).det := by
  have h := det_add_fin_three Fbar (F - Fbar)
  rw [add_sub_cancel, ← fderiv_det_eq_frobInner_cofactor3] at h; linarith

private lemma hasFDerivAt_cofactor3_apply_aux (F : Matrix (Fin 3) (Fin 3) ℝ) (k γ : Fin 3) :
    HasFDerivAt (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ cofactor3 M k γ)
      (∑ i, ∑ j, ∑ α, ∑ β,
        (leviCivita3 i j k * leviCivita3 α β γ * F j β) • entryCLM i α) F := by
  have hfun : (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ cofactor3 M k γ) =
      fun M ↦ (1 / 2 : ℝ) * ∑ i, ∑ j, ∑ α, ∑ β,
        leviCivita3 k i j * leviCivita3 γ α β * (entryCLM i α M * entryCLM j β M) := by
    funext M; rw [cofactor3_apply_eq_leviCivita3]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
        change _ = _ * (M i α * M j β); ring
  rw [hfun]
  refine (HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
    HasFDerivAt.fun_sum fun α _ ↦ HasFDerivAt.fun_sum fun β _ ↦
      ((entryCLM i α).hasFDerivAt.mul (entryCLM j β).hasFDerivAt).const_mul _)
    (1 / 2 : ℝ)).congr_fderiv ?_
  ext H; simp only [smul_apply, sum_apply, add_apply, smul_eq_mul]
  exact half_sum_leviCivita3_symm F H k γ

/-- Each entry of `Matrix.cofactor3` is everywhere Fréchet differentiable. -/
theorem differentiable_cofactor3_apply (k γ : Fin 3) :
    Differentiable ℝ (fun F : Matrix (Fin 3) (Fin 3) ℝ ↦ cofactor3 F k γ) :=
  fun F ↦ (hasFDerivAt_cofactor3_apply_aux F k γ).differentiableAt

/-- Fréchet derivative of each entry of `Matrix.cofactor3`. -/
theorem fderiv_cofactor3_apply (F H : Matrix (Fin 3) (Fin 3) ℝ) (k γ : Fin 3) :
    fderiv ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ cofactor3 M k γ) F H =
      cofactor3Bilin F H k γ := by
  rw [(hasFDerivAt_cofactor3_apply_aux F k γ).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul, cofactor3Bilin_apply]; rfl

/-- Explicit Levi-Civita sum formula for the Fréchet derivative of `Matrix.cofactor3`. -/
theorem fderiv_cofactor3_apply_eq_sum (F H : Matrix (Fin 3) (Fin 3) ℝ) (k γ : Fin 3) :
    fderiv ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ cofactor3 M k γ) F H =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ α : Fin 3, ∑ β : Fin 3,
        leviCivita3 i j k * leviCivita3 α β γ * F j β * H i α := by
  rw [fderiv_cofactor3_apply, cofactor3Bilin_apply]

/-- Exact quadratic Taylor remainder of each entry of `Matrix.cofactor3`. -/
theorem cofactor3_apply_sub_fderiv (F Fbar : Matrix (Fin 3) (Fin 3) ℝ) (k γ : Fin 3) :
    cofactor3 F k γ - cofactor3 Fbar k γ -
        fderiv ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ cofactor3 M k γ) Fbar (F - Fbar) =
      cofactor3 (F - Fbar) k γ := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M k γ) (cofactor3_add Fbar (F - Fbar))
  rw [add_sub_cancel] at h
  simp only [Matrix.add_apply] at h; rw [fderiv_cofactor3_apply]; linarith

/-- Bilinear null-Lagrangian cofactor flux $\Psi_{\alpha, k, \gamma}(F, v)$. -/
def cofactorFlux3 (α k γ : Fin 3) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ β : Fin 3,
    leviCivita3 i j k * leviCivita3 α β γ * F j β * v i

/-- Definitional sum formula for `Matrix.cofactorFlux3`. -/
lemma cofactorFlux3_def (α k γ : Fin 3) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    cofactorFlux3 α k γ F v = ∑ i : Fin 3, ∑ j : Fin 3, ∑ β : Fin 3,
      leviCivita3 i j k * leviCivita3 α β γ * F j β * v i := rfl

@[simp, grind =] lemma cofactorFlux3_zero_left (α k γ : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    cofactorFlux3 α k γ 0 v = 0 := by simp [cofactorFlux3_def]

@[simp, grind =] lemma cofactorFlux3_zero_right (α k γ : Fin 3) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactorFlux3 α k γ F 0 = 0 := by simp [cofactorFlux3_def]

private lemma hasFDerivAt_cofactorFlux3_aux (α k γ : Fin 3)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun p : Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
        cofactorFlux3 α k γ p.1 p.2)
      (∑ i, ∑ j, ∑ β, (leviCivita3 i j k * leviCivita3 α β γ) •
        (F j β • ((coordCLM i).comp (ContinuousLinearMap.snd ℝ _ _)) +
          v i • ((entryCLM j β).comp (ContinuousLinearMap.fst ℝ _ _)))) (F, v) := by
  have hfun : (fun p : Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
        cofactorFlux3 α k γ p.1 p.2) = fun p ↦ ∑ i, ∑ j, ∑ β,
        (leviCivita3 i j k * leviCivita3 α β γ) * (((entryCLM j β) ∘ Prod.fst) p *
          ((coordCLM i) ∘ Prod.snd) p) := funext fun p ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ by
      change _ = (leviCivita3 i j k * leviCivita3 α β γ) * (p.1 j β * p.2 i); ring
  rw [hfun]
  exact HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
    HasFDerivAt.fun_sum fun β _ ↦ (((entryCLM j β).hasFDerivAt.comp (F, v)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (F, v)))).mul
      ((coordCLM i).hasFDerivAt.comp (F, v)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (F, v))))).const_mul _

/-- `Matrix.cofactorFlux3` is everywhere jointly Fréchet differentiable in `(F, v)`. -/
theorem differentiable_cofactorFlux3 (α k γ : Fin 3) :
    Differentiable ℝ (fun p : Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
      cofactorFlux3 α k γ p.1 p.2) :=
  fun p ↦ (hasFDerivAt_cofactorFlux3_aux α k γ p.1 p.2).differentiableAt

/-- Fréchet derivative of the bilinear cofactor flux `Matrix.cofactorFlux3`. -/
theorem fderiv_cofactorFlux3 (α k γ : Fin 3) (F H : Matrix (Fin 3) (Fin 3) ℝ)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun p : Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
      cofactorFlux3 α k γ p.1 p.2) (F, v) (H, w) =
      cofactorFlux3 α k γ H v + cofactorFlux3 α k γ F w := by
  rw [(hasFDerivAt_cofactorFlux3_aux α k γ F v).fderiv]
  simp only [sum_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, cofactorFlux3_def]
  simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun β _ ↦ by change _ * (F j β * w i + v i * H j β) = _; ring

/-- Exact relative-flux Taylor remainder of `Matrix.cofactorFlux3`. -/
theorem cofactorFlux3_rel (α k γ : Fin 3) (F Fbar : Matrix (Fin 3) (Fin 3) ℝ)
    (v vbar : EuclideanSpace ℝ (Fin 3)) :
    cofactorFlux3 α k γ F v - cofactorFlux3 α k γ Fbar vbar -
        fderiv ℝ (fun p : Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
          cofactorFlux3 α k γ p.1 p.2) (Fbar, vbar) (F - Fbar, v - vbar) =
      cofactorFlux3 α k γ (F - Fbar) (v - vbar) := by
  rw [fderiv_cofactorFlux3]; simp only [cofactorFlux3_def, Matrix.sub_apply, PiLp.sub_apply]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun β _ ↦ by ring

/-- Cubic null-Lagrangian determinant flux $\Phi_\alpha(F, v)$. -/
def detFlux3 (α : Fin 3) (F : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, cofactor3 F i α * v i

/-- Definitional sum formula for `Matrix.detFlux3`. -/
lemma detFlux3_def (α : Fin 3) (F : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    detFlux3 α F v = ∑ i : Fin 3, cofactor3 F i α * v i := rfl

@[simp, grind =] lemma detFlux3_zero_left (α : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    detFlux3 α 0 v = 0 := by simp [detFlux3_def]

@[simp, grind =] lemma detFlux3_zero_right (α : Fin 3) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    detFlux3 α F 0 = 0 := by simp [detFlux3_def]

private lemma hasFDerivAt_detFlux3_aux (α : Fin 3) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt
      (fun p : Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦ detFlux3 α p.1 p.2)
      (∑ i, (cofactor3 F i α • ((coordCLM i).comp (ContinuousLinearMap.snd ℝ _ _)) +
        v i • ((fderiv ℝ (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ cofactor3 M i α) F).comp
          (ContinuousLinearMap.fst ℝ _ _)))) (F, v) := by
  have hfun : (fun p : Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
        detFlux3 α p.1 p.2) = fun p ↦ ∑ i,
      ((fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ cofactor3 M i α) ∘ Prod.fst) p *
        ((coordCLM i) ∘ Prod.snd) p := funext fun _ ↦ rfl
  rw [hfun]
  exact HasFDerivAt.fun_sum fun i _ ↦
    ((differentiable_cofactor3_apply i α F).hasFDerivAt.comp (F, v)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (F, v)))).mul
      ((coordCLM i).hasFDerivAt.comp (F, v) (hasFDerivAt_snd (𝕜 := ℝ) (p := (F, v))))

/-- `Matrix.detFlux3` is everywhere jointly Fréchet differentiable in `(F, v)`. -/
theorem differentiable_detFlux3 (α : Fin 3) :
    Differentiable ℝ (fun p : Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
      detFlux3 α p.1 p.2) :=
  fun p ↦ (hasFDerivAt_detFlux3_aux α p.1 p.2).differentiableAt

/-- Fréchet derivative of the cubic determinant flux `Matrix.detFlux3`. -/
theorem fderiv_detFlux3 (α : Fin 3) (F H : Matrix (Fin 3) (Fin 3) ℝ)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun p : Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
      detFlux3 α p.1 p.2) (F, v) (H, w) =
      (∑ i : Fin 3, cofactor3Bilin F H i α * v i) + detFlux3 α F w := by
  rw [(hasFDerivAt_detFlux3_aux α F v).fderiv]
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, fderiv_cofactor3_apply, detFlux3_def]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Exact relative-flux Taylor remainder of `Matrix.detFlux3`. -/
theorem detFlux3_rel (α : Fin 3) (F Fbar : Matrix (Fin 3) (Fin 3) ℝ)
    (v vbar : EuclideanSpace ℝ (Fin 3)) :
    detFlux3 α F v - detFlux3 α Fbar vbar -
        fderiv ℝ (fun p : Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
          detFlux3 α p.1 p.2) (Fbar, vbar) (F - Fbar, v - vbar) =
      detFlux3 α (F - Fbar) v +
        ∑ i : Fin 3, cofactor3Bilin Fbar (F - Fbar) i α * (v i - vbar i) := by
  rw [fderiv_detFlux3]
  have hcof (i : Fin 3) : cofactor3 F i α =
      cofactor3 Fbar i α + cofactor3Bilin Fbar (F - Fbar) i α + cofactor3 (F - Fbar) i α := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i α)
      (cofactor3_add Fbar (F - Fbar))
    rw [add_sub_cancel] at h; simpa only [Matrix.add_apply] using h
  simp only [detFlux3_def, PiLp.sub_apply]
  simp_rw [hcof, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact Levi-Civita expansion of the relative-flux Taylor remainder of `Matrix.detFlux3`. -/
theorem detFlux3_rel_eq_leviCivita3 (α : Fin 3) (F Fbar : Matrix (Fin 3) (Fin 3) ℝ)
    (v vbar : EuclideanSpace ℝ (Fin 3)) :
    detFlux3 α F v - detFlux3 α Fbar vbar -
        fderiv ℝ (fun p : Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
          detFlux3 α p.1 p.2) (Fbar, vbar) (F - Fbar, v - vbar) =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
          leviCivita3 i j k * leviCivita3 α β γ *
            (F j β - Fbar j β) * (F k γ - Fbar k γ) * v i +
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
          leviCivita3 i j k * leviCivita3 α β γ *
            Fbar k γ * (F j β - Fbar j β) * (v i - vbar i) := by
  rw [detFlux3_rel, detFlux3_def]; congr 1
  · simp_rw [cofactor3_apply_eq_leviCivita3, Matrix.sub_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun γ _ ↦ by ring
  · simp_rw [cofactor3Bilin_apply, Matrix.sub_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun γ _ ↦ by
          rw [leviCivita3_cyclic i j k, leviCivita3_cyclic α β γ]

/-! ### 3D Piola identity and Qin's polyconvex null-Lagrangian evolution identities -/

/-- **3D Piola identity**: each row of $\mathrm{cof}(F)$ is divergence-free if $F$ is curl-free. -/
theorem sum_fderiv_cofactor3_eq_zero_of_comm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Matrix (Fin 3) (Fin 3) ℝ) (e : Fin 3 → E) (x : E)
    (hF : ∀ i α, DifferentiableAt ℝ (fun z ↦ F z i α) x)
    (hcomm : ∀ β α i,
      fderiv ℝ (fun z ↦ F z i α) x (e β) = fderiv ℝ (fun z ↦ F z i β) x (e α))
    (i : Fin 3) :
    ∑ α : Fin 3, fderiv ℝ (fun z ↦ cofactor3 (F z) i α) x (e α) = 0 := by
  have hpiola := Matrix.sum_fderiv_adjugate_eq_zero_of_comm
    (fun z ↦ (F z)ᵀ) e x (fun α j ↦ hF j α) (fun β α j ↦ hcomm β α j) i
  have heq (α : Fin 3) : (fun z ↦ ((F z)ᵀ).adjugate i α) = (fun z ↦ cofactor3 (F z) i α) :=
    funext fun z ↦ congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i α)
      (Matrix.adjugate_transpose (F z)).symm
  simpa only [heq] using hpiola

/-- The spatial deformation gradient $(\nabla y(x))_{i\alpha} = \partial_\alpha y_i(x)$. -/
noncomputable def deformationGrad3
    (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i α ↦ fderiv ℝ (fun z ↦ y z i) x (EuclideanSpace.single α 1)

/-- Definitional matrix formula for `Matrix.deformationGrad3`. -/
lemma deformationGrad3_def (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    deformationGrad3 y x =
      Matrix.of fun i α ↦ fderiv ℝ (fun z ↦ y z i) x (EuclideanSpace.single α 1) := rfl

@[simp, grind =] lemma deformationGrad3_apply
    (y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i α : Fin 3) :
    deformationGrad3 y x i α = fderiv ℝ (fun z ↦ y z i) x (EuclideanSpace.single α 1) := rfl

/-- **3D Piola identity for $C^2$ deformations**. -/
theorem sum_fderiv_cofactor3_deformationGrad3_eq_zero
    {y : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hy : ContDiffAt ℝ 2 y x) (i : Fin 3) :
    ∑ α : Fin 3,
      fderiv ℝ (fun z ↦ cofactor3 (deformationGrad3 y z) i α) x (EuclideanSpace.single α 1) =
        0 := by
  have hyi (j : Fin 3) : ContDiffAt ℝ 2 (fun z ↦ y z j) x :=
    (coordCLM j).contDiff.contDiffAt.fun_comp x hy
  have hDi (j : Fin 3) : ContDiffAt ℝ 1 (fderiv ℝ fun z ↦ y z j) x :=
    (hyi j).fderiv_right (by norm_num)
  refine sum_fderiv_cofactor3_eq_zero_of_comm (deformationGrad3 y)
    (fun α ↦ EuclideanSpace.single α 1) x ?_ ?_ i
  · intro j α; exact ((hDi j).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  · intro β α j; simp only [deformationGrad3_apply]
    rw [TauCeti.fderiv_clm_apply_const_apply ((hDi j).differentiableAt one_ne_zero),
      TauCeti.fderiv_clm_apply_const_apply ((hDi j).differentiableAt one_ne_zero)]
    exact (hyi j).isSymmSndFDerivAt (by norm_num) _ _

private lemma deriv_cofactor3_comp_real (M : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ)
    (hM : ∀ i α, DifferentiableAt ℝ (fun s ↦ M s i α) t) (k γ : Fin 3) :
    deriv (fun s ↦ cofactor3 (M s) k γ) t =
      cofactor3Bilin (M t) (Matrix.of fun i α ↦ deriv (fun s ↦ M s i α) t) k γ := by
  have hfun : (fun s ↦ cofactor3 (M s) k γ) =
      fun s ↦ (1 / 2 : ℝ) * ∑ i, ∑ j, ∑ α, ∑ β,
        leviCivita3 k i j * leviCivita3 γ α β * (M s i α * M s j β) := funext fun s ↦ by
    rw [cofactor3_apply_eq_leviCivita3]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  have hd := HasDerivAt.const_mul (1 / 2 : ℝ) (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun α _ ↦
        HasDerivAt.fun_sum (u := Finset.univ) fun β _ ↦
          ((hM i α).hasDerivAt.fun_mul (hM j β).hasDerivAt).const_mul
            (leviCivita3 k i j * leviCivita3 γ α β))
  rw [hfun, hd.deriv, ← half_sum_leviCivita3_symm]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
      simp only [Matrix.of_apply]; ring

private lemma deriv_det_comp_real (M : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ)
    (hM : ∀ i α, DifferentiableAt ℝ (fun s ↦ M s i α) t) :
    deriv (fun s ↦ (M s).det) t =
      ∑ i : Fin 3, ∑ α : Fin 3, cofactor3 (M t) i α * deriv (fun s ↦ M s i α) t := by
  have hfun : (fun s ↦ (M s).det) = fun s ↦ ∑ i, ∑ j, ∑ k,
      leviCivita3 i j k * (M s 0 i * (M s 1 j * M s 2 k)) := funext fun s ↦ by
    rw [det_fin_three_eq_leviCivita3]; exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
        ((hM 0 i).hasDerivAt.fun_mul ((hM 1 j).hasDerivAt.fun_mul (hM 2 k).hasDerivAt)).const_mul
          (leviCivita3 i j k)
  rw [hfun, hd.deriv]; simp_rw [cofactor3_apply_eq_leviCivita3]
  simp [Fin.sum_univ_three, leviCivita3]; ring

/-- **Qin's determinant evolution identity for curl-free compatible fields**. -/
theorem deriv_det_eq_sum_fderiv_detFlux3_of_comm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × E → Matrix (Fin 3) (Fin 3) ℝ) (v : ℝ × E → EuclideanSpace ℝ (Fin 3))
    (e : Fin 3 → E) (t : ℝ) (x : E)
    (hFt : ∀ i α, DifferentiableAt ℝ (fun s ↦ F (s, x) i α) t)
    (hFx : ∀ i α, DifferentiableAt ℝ (fun z ↦ F (t, z) i α) x)
    (hvx : ∀ i, DifferentiableAt ℝ (fun z ↦ v (t, z) i) x)
    (hcurl : ∀ β α i,
      fderiv ℝ (fun z ↦ F (t, z) i α) x (e β) = fderiv ℝ (fun z ↦ F (t, z) i β) x (e α))
    (hcompat : ∀ i α,
      deriv (fun s ↦ F (s, x) i α) t = fderiv ℝ (fun z ↦ v (t, z) i) x (e α)) :
    deriv (fun s ↦ (F (s, x)).det) t =
      ∑ α : Fin 3, fderiv ℝ (fun z ↦ detFlux3 α (F (t, z)) (v (t, z))) x (e α) := by
  have hmul := Matrix.sum_fderiv_mulVec_eq_trace_of_sum_fderiv_eq_zero
    (fun z ↦ (F (t, z)).adjugate) (fun z i ↦ v (t, z) i) e x
    (Matrix.differentiableAt_adjugate_apply (fun z ↦ F (t, z)) x hFx) hvx
    (sum_fderiv_cofactor3_eq_zero_of_comm (fun z ↦ F (t, z)) e x hFx hcurl)
  have hflux (α : Fin 3) : (fun z ↦ ((F (t, z)).adjugate *ᵥ fun i ↦ v (t, z) i) α) =
      (fun z ↦ detFlux3 α (F (t, z)) (v (t, z))) :=
    funext fun z ↦ by simp [Matrix.mulVec, dotProduct, detFlux3_def, cofactor3_apply]
  simp_rw [hflux] at hmul; rw [deriv_det_comp_real (fun s ↦ F (s, x)) t hFt, hmul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [cofactor3_apply, hcompat i α]

/-- **Qin's cofactor evolution identity for curl-free compatible fields**. -/
theorem deriv_cofactor3_eq_sum_fderiv_cofactorFlux3_of_comm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × E → Matrix (Fin 3) (Fin 3) ℝ) (v : ℝ × E → EuclideanSpace ℝ (Fin 3))
    (e : Fin 3 → E) (t : ℝ) (x : E)
    (hFt : ∀ i α, DifferentiableAt ℝ (fun s ↦ F (s, x) i α) t)
    (hFx : ∀ i α, DifferentiableAt ℝ (fun z ↦ F (t, z) i α) x)
    (hvx : ∀ i, DifferentiableAt ℝ (fun z ↦ v (t, z) i) x)
    (hcurl : ∀ β α i,
      fderiv ℝ (fun z ↦ F (t, z) i α) x (e β) = fderiv ℝ (fun z ↦ F (t, z) i β) x (e α))
    (hcompat : ∀ i α,
      deriv (fun s ↦ F (s, x) i α) t = fderiv ℝ (fun z ↦ v (t, z) i) x (e α))
    (k γ : Fin 3) :
    deriv (fun s ↦ cofactor3 (F (s, x)) k γ) t =
      ∑ α : Fin 3,
        fderiv ℝ (fun z ↦ cofactorFlux3 α k γ (F (t, z)) (v (t, z))) x (e α) := by
  have hfluxDeriv (α : Fin 3) :
      fderiv ℝ (fun z ↦ cofactorFlux3 α k γ (F (t, z)) (v (t, z))) x (e α) =
        ∑ i, ∑ j, ∑ β, leviCivita3 i j k * leviCivita3 α β γ *
          (F (t, x) j β * fderiv ℝ (fun z ↦ v (t, z) i) x (e α) +
            v (t, x) i * fderiv ℝ (fun z ↦ F (t, z) j β) x (e α)) := by
    have hfun : (fun z ↦ cofactorFlux3 α k γ (F (t, z)) (v (t, z))) =
        fun z ↦ ∑ i, ∑ j, ∑ β,
          (leviCivita3 i j k * leviCivita3 α β γ) * (F (t, z) j β * v (t, z) i) :=
      funext fun z ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun β _ ↦ by ring
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        HasFDerivAt.fun_sum (u := Finset.univ) fun β _ ↦
          ((hFx j β).hasFDerivAt.fun_mul (hvx i).hasFDerivAt).const_mul
            (leviCivita3 i j k * leviCivita3 α β γ)
    rw [hfun, hsum.fderiv]; simp only [sum_apply, smul_apply, add_apply, smul_eq_mul]
  have hvanish (j : Fin 3) :
      ∑ α, ∑ β, leviCivita3 α β γ * fderiv ℝ (fun z ↦ F (t, z) j β) x (e α) = 0 := by
    set S := ∑ α, ∑ β, leviCivita3 α β γ * fderiv ℝ (fun z ↦ F (t, z) j β) x (e α)
    have hneg : S = -S := by
      dsimp only [S]; conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by
        rw [leviCivita3_swap_left α β γ, hcurl α β j]; ring
    linarith
  rw [deriv_cofactor3_comp_real (fun s ↦ F (s, x)) t hFt k γ, cofactor3Bilin_apply]
  simp_rw [Matrix.of_apply, hcompat, hfluxDeriv, mul_add, Finset.sum_add_distrib]
  have hzero : ∑ α, ∑ i, ∑ j, ∑ β, leviCivita3 i j k * leviCivita3 α β γ *
      (v (t, x) i * fderiv ℝ (fun z ↦ F (t, z) j β) x (e α)) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    calc _ = (leviCivita3 i j k * v (t, x) i) *
          ∑ α, ∑ β, leviCivita3 α β γ * fderiv ℝ (fun z ↦ F (t, z) j β) x (e α) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
      _ = 0 := by rw [hvanish j, mul_zero]
  rw [hzero, add_zero]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦
    Finset.sum_congr rfl fun β _ ↦ by ring

/-- The material velocity field $v(t, x) = \partial_t y(t, x)$ of a spacetime deformation. -/
noncomputable def deformationVel3
    (y : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  deriv (fun s ↦ y (s, x)) t

/-- Definitional formula for `Matrix.deformationVel3`. -/
lemma deformationVel3_def (y : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    deformationVel3 y t x = deriv (fun s ↦ y (s, x)) t := rfl

/-- Component evaluation of `Matrix.deformationVel3` at a point of temporal differentiability. -/
lemma deformationVel3_apply_of_differentiableAt
    {y : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hy : DifferentiableAt ℝ (fun s ↦ y (s, x)) t) (i : Fin 3) :
    deformationVel3 y t x i = deriv (fun s ↦ y (s, x) i) t :=
  (((coordCLM i).hasFDerivAt.comp_hasDerivAt t hy.hasDerivAt).deriv).symm

private lemma contDiffAt_spacetime_aux
    {y : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hy : ContDiffAt ℝ 2 y (t, x)) :
    (∀ i α, DifferentiableAt ℝ (fun s ↦ deformationGrad3 (fun z ↦ y (s, z)) x i α) t) ∧
    (∀ i α, DifferentiableAt ℝ (fun z ↦ deformationGrad3 (fun w ↦ y (t, w)) z i α) x) ∧
    (∀ i, DifferentiableAt ℝ (fun z ↦ deformationVel3 y t z i) x) ∧
    (∀ β α i, fderiv ℝ (fun z ↦ deformationGrad3 (fun w ↦ y (t, w)) z i α) x
        (EuclideanSpace.single β 1) =
      fderiv ℝ (fun z ↦ deformationGrad3 (fun w ↦ y (t, w)) z i β) x
        (EuclideanSpace.single α 1)) ∧
    (∀ i α, deriv (fun s ↦ deformationGrad3 (fun z ↦ y (s, z)) x i α) t =
      fderiv ℝ (fun z ↦ deformationVel3 y t z i) x (EuclideanSpace.single α 1)) := by
  let e (α : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single α 1
  let D (i : Fin 3) (p : ℝ × EuclideanSpace ℝ (Fin 3)) := fderiv ℝ (fun q ↦ y q i) p
  have hyi (i : Fin 3) : ContDiffAt ℝ 2 (fun p ↦ y p i) (t, x) :=
    (coordCLM i).contDiff.contDiffAt.fun_comp (t, x) hy
  have hDi (i : Fin 3) : ContDiffAt ℝ 1 (D i) (t, x) := (hyi i).fderiv_right (by norm_num)
  have hdEv (i : Fin 3) (u : ℝ × EuclideanSpace ℝ (Fin 3)) :
      DifferentiableAt ℝ (fun p ↦ D i p u) (t, x) :=
    ((hDi i).clm_apply (contDiffAt_const (c := u))).differentiableAt one_ne_zero
  have hev : ∀ᶠ p in 𝓝 (t, x), DifferentiableAt ℝ y p := by
    have h2 : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞) := by norm_num
    filter_upwards [hy.eventually h2] with p hp; exact hp.differentiableAt (by norm_num)
  have hGrad_eq (i α : Fin 3) : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        deformationGrad3 (fun z ↦ y (p.1, z)) p.2 i α)
      =ᶠ[𝓝 (t, x)] (fun p ↦ D i p (0, e α)) := by
    filter_upwards [hev] with p hp; rw [deformationGrad3_apply]
    have hpi : DifferentiableAt ℝ (fun q ↦ y q i) p := (coordCLM i).differentiableAt.comp p hp
    have hc := hpi.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    change fderiv ℝ ((fun q ↦ y q i) ∘ fun z ↦ (p.1, z)) p.2 (e α) = _; rw [hc.fderiv]; rfl
  have hVel_eq (i : Fin 3) :
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ deformationVel3 y p.1 p.2 i) =ᶠ[𝓝 (t, x)]
      (fun p ↦ D i p (1, 0)) := by
    filter_upwards [hev] with p hp
    have hpi : DifferentiableAt ℝ (fun q ↦ y q i) p := (coordCLM i).differentiableAt.comp p hp
    have hmk : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, 0) p.1 :=
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2).hasDerivAt
    rw [deformationVel3_apply_of_differentiableAt
      (hp.hasFDerivAt.comp_hasDerivAt p.1 hmk).differentiableAt]
    change deriv ((fun q ↦ y q i) ∘ fun s ↦ (s, p.2)) p.1 = _
    rw [(hpi.hasFDerivAt.comp_hasDerivAt p.1 hmk).deriv]
  have hGt (i α : Fin 3) : (fun s ↦ deformationGrad3 (fun z ↦ y (s, z)) x i α) =ᶠ[𝓝 t]
      (fun s ↦ D i (s, x) (0, e α)) :=
    (continuousAt_id.prodMk continuousAt_const).eventually (hGrad_eq i α)
  have hGx (i α : Fin 3) : (fun z ↦ deformationGrad3 (fun w ↦ y (t, w)) z i α) =ᶠ[𝓝 x]
      (fun z ↦ D i (t, z) (0, e α)) :=
    (continuousAt_const.prodMk continuousAt_id).eventually (hGrad_eq i α)
  have hVx (i : Fin 3) : (fun z ↦ deformationVel3 y t z i) =ᶠ[𝓝 x]
      (fun z ↦ D i (t, z) (1, 0)) :=
    (continuousAt_const.prodMk continuousAt_id).eventually (hVel_eq i)
  have hD2x (i : Fin 3) (u : ℝ × EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fun z ↦ D i (t, z) u) x w = fderiv ℝ (D i) (t, x) (0, w) u := by
    have hc := (hdEv i u).hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    change fderiv ℝ ((fun p ↦ D i p u) ∘ fun z ↦ (t, z)) x w = _; rw [hc.fderiv]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
      TauCeti.fderiv_clm_apply_const_apply ((hDi i).differentiableAt one_ne_zero) u (0, w)
  have hL := (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt
  have hR := (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).differentiableAt
  refine ⟨fun i α ↦ by rw [(hGt i α).differentiableAt_iff]; exact (hdEv i _).comp t hL,
    fun i α ↦ by rw [(hGx i α).differentiableAt_iff]; exact (hdEv i _).comp x hR,
    fun i ↦ by rw [(hVx i).differentiableAt_iff]; exact (hdEv i _).comp x hR,
    fun β α i ↦ by
      rw [(hGx i α).fderiv_eq, (hGx i β).fderiv_eq, hD2x, hD2x]
      exact (hyi i).isSymmSndFDerivAt (by norm_num) _ _,
    fun i α ↦ by
      rw [(hGt i α).deriv_eq, (hVx i).fderiv_eq, hD2x]
      have hct := (hdEv i (0, e α)).hasFDerivAt.comp_hasDerivAt t
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasDerivAt
      change deriv ((fun p ↦ D i p (0, e α)) ∘ fun s ↦ (s, x)) t = _
      rw [hct.deriv, TauCeti.fderiv_clm_apply_const_apply ((hDi i).differentiableAt one_ne_zero)]
      exact (hyi i).isSymmSndFDerivAt (by norm_num) _ _⟩

/-- **Qin's determinant evolution identity for $C^2$ spacetime deformations**. -/
theorem deriv_det_deformationGrad3_eq_sum_fderiv_detFlux3
    {y : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hy : ContDiffAt ℝ 2 y (t, x)) :
    deriv (fun s ↦ (deformationGrad3 (fun z ↦ y (s, z)) x).det) t =
      ∑ α : Fin 3, fderiv ℝ (fun z ↦ detFlux3 α (deformationGrad3 (fun w ↦ y (t, w)) z)
        (deformationVel3 y t z)) x (EuclideanSpace.single α 1) := by
  obtain ⟨hFt, hFx, hvx, hcurl, hcompat⟩ := contDiffAt_spacetime_aux hy
  exact deriv_det_eq_sum_fderiv_detFlux3_of_comm
    (fun p ↦ deformationGrad3 (fun z ↦ y (p.1, z)) p.2) (fun p ↦ deformationVel3 y p.1 p.2)
    (fun α ↦ EuclideanSpace.single α 1) t x hFt hFx hvx hcurl hcompat

/-- **Qin's cofactor evolution identity for $C^2$ spacetime deformations**. -/
theorem deriv_cofactor3_deformationGrad3_eq_sum_fderiv_cofactorFlux3
    {y : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hy : ContDiffAt ℝ 2 y (t, x)) (k γ : Fin 3) :
    deriv (fun s ↦ cofactor3 (deformationGrad3 (fun z ↦ y (s, z)) x) k γ) t =
      ∑ α : Fin 3, fderiv ℝ (fun z ↦ cofactorFlux3 α k γ
        (deformationGrad3 (fun w ↦ y (t, w)) z)
        (deformationVel3 y t z)) x (EuclideanSpace.single α 1) := by
  obtain ⟨hFt, hFx, hvx, hcurl, hcompat⟩ := contDiffAt_spacetime_aux hy
  exact deriv_cofactor3_eq_sum_fderiv_cofactorFlux3_of_comm
    (fun p ↦ deformationGrad3 (fun z ↦ y (p.1, z)) p.2) (fun p ↦ deformationVel3 y p.1 p.2)
    (fun α ↦ EuclideanSpace.single α 1) t x hFt hFx hvx hcurl hcompat k γ

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

/-- Non-vacuity witness: an explicit non-diagonal $M$ with $\det M = 15$,
$\mathrm{cof}(M) \neq M$, $\mathrm{cof}(M) \neq 0$, and $M(\mathrm{cof}\,M)^{\mathsf{T}} = 15I$. -/
theorem exists_nondiag_cofactor3_witness :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M.det = 15 ∧ cofactor3 M ≠ M ∧ cofactor3 M ≠ 0 ∧
      M * (cofactor3 M)ᵀ = (15 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 1 | 0, 1 => 2 | 1, 1 => 3 | 1, 2 => 4 | 2, 2 => 5 | _, _ => 0
  have hdet : M.det = 15 := by rw [Matrix.det_fin_three]; norm_num [M]
  have hc00 : cofactor3 M 0 0 = 15 := by
    rw [cofactor3_apply_eq_leviCivita3]; simp [Fin.sum_univ_three, leviCivita3, M]; norm_num
  have h00 (A : Matrix (Fin 3) (Fin 3) ℝ) (h : cofactor3 M = A) : A 0 0 = 15 := h ▸ hc00
  exact ⟨M, hdet, fun h ↦ by have := h00 _ h; norm_num [M] at this,
    fun h ↦ by have := h00 _ h; norm_num at this, by rw [mul_cofactor3_transpose, hdet]⟩

/-- Sharpness witness: a non-curl-free smooth field with cofactor row divergence $1 \neq 0$. -/
theorem exists_noncurlfree_cofactor3_div_ne_zero :
    ∃ F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i α, DifferentiableAt ℝ (fun z ↦ F z i α) 0) ∧
        ∑ α : Fin 3,
          fderiv ℝ (fun z ↦ cofactor3 (F z) 0 α) 0 (EuclideanSpace.single α 1) ≠ 0 := by
  let F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun z ↦
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => 1 + z 0 | 2, 2 => 1 | _, _ => 0
  refine ⟨F, fun i α ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases α <;> dsimp only [F, Matrix.of_apply]
    all_goals try exact differentiableAt_const _
    exact (differentiableAt_const (1 : ℝ)).add (coordCLM 0).differentiableAt
  · have hc0 : (fun z ↦ cofactor3 (F z) 0 0) = fun z ↦ 1 + coordCLM 0 z := funext fun z ↦ by
      rw [cofactor3_apply_eq_leviCivita3]; change _ = 1 + z 0
      simp [Fin.sum_univ_three, leviCivita3, F]; ring
    have hcz (α : Fin 3) (hα : α ≠ 0) : (fun z ↦ cofactor3 (F z) 0 α) = fun _ ↦ 0 :=
      funext fun z ↦ by
        fin_cases α
        · exact absurd rfl hα
        all_goals rw [cofactor3_apply_eq_leviCivita3]; simp [Fin.sum_univ_three, leviCivita3, F]
    rw [Fin.sum_univ_three, hc0, hcz 1 (by decide), hcz 2 (by decide)]
    have hd0 := (hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 3))).fun_add
      (coordCLM 0).hasFDerivAt
    rw [zero_add] at hd0; rw [hd0.fderiv]; simp [coordCLM]

/-- Sharpness witness for the bilinear cross-term in `Matrix.detFlux3_rel`. -/
theorem exists_detFlux3_rel_cross_term_ne_zero :
    ∃ (F Fbar : Matrix (Fin 3) (Fin 3) ℝ) (v vbar : EuclideanSpace ℝ (Fin 3)),
      detFlux3 0 (F - Fbar) v = 0 ∧
        detFlux3 0 F v - detFlux3 0 Fbar vbar -
          fderiv ℝ (fun p : Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3) ↦
            detFlux3 0 p.1 p.2) (Fbar, vbar) (F - Fbar, v - vbar) = 1 := by
  let F : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => 2 | 2, 2 => 1 | _, _ => 0
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hquad : detFlux3 0 (F - 1) v = 0 := by
    rw [detFlux3_def]; simp_rw [cofactor3_apply_eq_leviCivita3]
    simp [Fin.sum_univ_three, leviCivita3, F, v]
  refine ⟨F, 1, v, 0, hquad, ?_⟩
  rw [detFlux3_rel, hquad, zero_add]; simp_rw [cofactor3Bilin_apply]
  simp [Fin.sum_univ_three, leviCivita3, F, v]; norm_num

end Matrix
