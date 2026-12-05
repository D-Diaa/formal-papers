/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.G2
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rational

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Dimension
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Laurent

/-!
# Maximal-Torus Characters for $\mathrm{SL}_2$, $\mathrm{SL}_3$, and $G_2$

Explicit, division-free maximal-torus character theory for $\mathrm{SL}_2(\mathbb{C})$ symmetric
powers, $\mathrm{SL}_3(\mathbb{C})$ rational Schur characters, and $G_2(\mathbb{C})$ characters
restricted to the maximal torus of $\mathrm{SL}_3(\mathbb{C}) \subset G_2(\mathbb{C})$, bridged
directly to `TauCeti`'s genuine representations (`symPowerFDRep`, `rationalWeylFDRep`) and $G_2$
root datum (`DynkinType.g2SimplyConnectedRootDatum`, `DynkinType.weylDimensionProduct_g2`).

## Main declarations

* $\mathrm{SL}_2$: `sl2SymChar`, `sl2SymChar_eq_sum`, `mul_sl2SymChar`,
  `sl2SymChar_{zero,one,neg_one,inv}`, `tendsto_sl2SymChar`.
* $\mathrm{SL}_3$: `sl3Weight`, `sl3Char`, `vandermonde3`, `alternant3`, `sl3Char_mul_vandermonde3`,
  `sl3Char_one`, `two_mul_weylDimension_sl3Weight`, `two_mul_sl3Char_one`,
  `sl3Char_diff_eq_prod_sub`, `sl3Char_inv_of_mul_eq_one`, `sl3Char_perm`, `tendsto_sl3Char`.
* $G_2$: `g2SL3Char`, `g2SL3Char_eq_sum_attach`, `g2WeylDenom`, `sl3Char_diff_mul_g2SL3Char`,
  `g2SL3Char_eq_div`, `g2WeylDim`, `g2SL3Char_one_eq_g2WeylDim`,
  `g2WeylDim_eq_weylDimensionProduct_g2`, `g2SL3Char_eq_top_add_lower`, `g2OrderTwoTorus`,
  `exists_perm_g2OrderTwoTorus`, `g2SL3Char_eq_of_orderTwo`.
-/

@[expose] public section

open Filter Finset Matrix MvPolynomial
open scoped Topology

namespace TauCeti

/-! ### 1. Canonical $\mathrm{SL}_2(\mathbb{C})$ symmetric-power torus characters -/

/-- Torus character of $\mathrm{Sym}^d(\mathbb{C}^2)$ at $\mathrm{diag}(x, x^{-1})$. -/
noncomputable def sl2SymChar (d : ℕ) (x : ℂˣ) : ℂ :=
  (symPowerFDRep ℂ 2 d).character (diagGL ![x, x⁻¹])

/-- Definitional unfolding of `TauCeti.sl2SymChar`. -/
theorem sl2SymChar_def (d : ℕ) (x : ℂˣ) :
    sl2SymChar d x = (symPowerFDRep ℂ 2 d).character (diagGL ![x, x⁻¹]) := rfl

/-- Geometric-sum expansion of `TauCeti.sl2SymChar`. -/
theorem sl2SymChar_eq_sum (d : ℕ) (x : ℂˣ) :
    sl2SymChar d x = ∑ j ∈ range (d + 1), (x : ℂ) ^ j * ((x⁻¹ : ℂˣ) : ℂ) ^ (d - j) := by
  rw [sl2SymChar_def, char_symPowerFDRep_diagonal, eval_hsymm_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Cleared-denominator Weyl character identity for $\mathrm{SL}_2(\mathbb{C})$ symmetric powers,
valid for every `x : ℂˣ` (`x = ±1` included). -/
theorem mul_sl2SymChar (d : ℕ) (x : ℂˣ) :
    ((x : ℂ) - ((x⁻¹ : ℂˣ) : ℂ)) * sl2SymChar d x =
      (x : ℂ) ^ (d + 1) - ((x⁻¹ : ℂˣ) : ℂ) ^ (d + 1) := by
  rw [sl2SymChar_eq_sum]
  simpa only [Nat.add_sub_cancel] using
    (Commute.all (x : ℂ) ((x⁻¹ : ℂˣ) : ℂ)).mul_geom_sum₂ (d + 1)

@[simp] theorem sl2SymChar_zero (x : ℂˣ) : sl2SymChar 0 x = 1 := by simp [sl2SymChar_eq_sum]

@[simp] theorem sl2SymChar_one (d : ℕ) : sl2SymChar d 1 = (d : ℂ) + 1 := by simp [sl2SymChar_eq_sum]

@[simp] theorem sl2SymChar_neg_one (d : ℕ) : sl2SymChar d (-1) = (-1 : ℂ) ^ d * ((d : ℂ) + 1) := by
  rw [sl2SymChar_eq_sum, sum_congr rfl (g := fun _ ↦ (-1 : ℂ) ^ d) fun j hj ↦ by
    simp only [inv_neg, inv_one, Units.val_neg, Units.val_one, ← pow_add,
      Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hj))],
    sum_const, card_range, nsmul_eq_mul]; push_cast; ring

@[simp] theorem sl2SymChar_inv (d : ℕ) (x : ℂˣ) : sl2SymChar d x⁻¹ = sl2SymChar d x := by
  rw [sl2SymChar_eq_sum, sl2SymChar_eq_sum, ← sum_range_reflect]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
  simp only [inv_inv, Nat.add_sub_cancel_right]; rw [show d - (d - j) = j by omega, mul_comm]

/-- Continuity of `TauCeti.sl2SymChar d` along any filter where `(f t : ℂ) → (x : ℂ)`. -/
theorem tendsto_sl2SymChar {α : Type*} {l : Filter α} (d : ℕ) {f : α → ℂˣ} {x : ℂˣ}
    (hf : Tendsto (fun t ↦ (f t : ℂ)) l (𝓝 (x : ℂ))) :
    Tendsto (fun t ↦ sl2SymChar d (f t)) l (𝓝 (sl2SymChar d x)) := by
  simp_rw [sl2SymChar_eq_sum, Units.val_inv_eq_inv_val]
  exact tendsto_finsetSum _ fun j _ ↦ (hf.pow j).mul ((hf.inv₀ x.ne_zero).pow (d - j))

/-! ### 2. Explicit $\mathrm{SL}_3(\mathbb{C})$ Schur characters and bialternant identities -/

/-- Dominant weight `(a, b, 0)` for $\mathrm{GL}_3(\mathbb{C})$ / $\mathrm{SL}_3(\mathbb{C})$. -/
def sl3Weight (a b : ℕ) (hba : b ≤ a) : DominantWeight 3 :=
  ⟨![(a : ℤ), (b : ℤ), 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Definitional unfolding of `TauCeti.sl3Weight`. -/
theorem sl3Weight_def (a b : ℕ) (hba : b ≤ a) : (sl3Weight a b hba).1 = ![(a : ℤ), b, 0] := rfl

@[simp] theorem sl3Weight_apply_zero (a b : ℕ) (hba : b ≤ a) : (sl3Weight a b hba).1 0 = a := rfl

@[simp] theorem sl3Weight_apply_one (a b : ℕ) (hba : b ≤ a) : (sl3Weight a b hba).1 1 = b := rfl

@[simp] theorem sl3Weight_apply_two (a b : ℕ) (hba : b ≤ a) : (sl3Weight a b hba).1 2 = 0 := rfl

theorem detShift_sl3Weight (a b : ℕ) (hba : b ≤ a) : (sl3Weight a b hba).detShift = 0 := rfl

/-- Torus character of `TauCeti.rationalWeylFDRep ℂ 3 (sl3Weight a b hba)`. -/
noncomputable def sl3Char (a b : ℕ) (hba : b ≤ a) (x₁ x₂ x₃ : ℂˣ) : ℂ :=
  (rationalWeylFDRep ℂ 3 (sl3Weight a b hba)).character (diagGL ![x₁, x₂, x₃])

/-- Definitional unfolding of `TauCeti.sl3Char`. -/
theorem sl3Char_def (a b : ℕ) (hba : b ≤ a) (x₁ x₂ x₃ : ℂˣ) :
    sl3Char a b hba x₁ x₂ x₃ =
      (rationalWeylFDRep ℂ 3 (sl3Weight a b hba)).character (diagGL ![x₁, x₂, x₃]) := rfl

/-- Three-variable Vandermonde product `(x₁ - x₂) * (x₁ - x₃) * (x₂ - x₃)`. -/
def vandermonde3 (x₁ x₂ x₃ : ℂ) : ℂ := (x₁ - x₂) * (x₁ - x₃) * (x₂ - x₃)

/-- Definitional unfolding of `TauCeti.vandermonde3`. -/
theorem vandermonde3_def (x₁ x₂ x₃ : ℂ) :
    vandermonde3 x₁ x₂ x₃ = (x₁ - x₂) * (x₁ - x₃) * (x₂ - x₃) := rfl

/-- The $3 \times 3$ alternant determinant with row exponents `(p, q, r)`. -/
def alternant3 (p q r : ℕ) (x₁ x₂ x₃ : ℂ) : ℂ :=
  (Matrix.of ![![x₁ ^ p, x₂ ^ p, x₃ ^ p], ![x₁ ^ q, x₂ ^ q, x₃ ^ q],
    ![x₁ ^ r, x₂ ^ r, x₃ ^ r]]).det

/-- Definitional unfolding of `TauCeti.alternant3`. -/
theorem alternant3_def (p q r : ℕ) (x₁ x₂ x₃ : ℂ) :
    alternant3 p q r x₁ x₂ x₃ = (Matrix.of ![![x₁ ^ p, x₂ ^ p, x₃ ^ p],
      ![x₁ ^ q, x₂ ^ q, x₃ ^ q], ![x₁ ^ r, x₂ ^ r, x₃ ^ r]]).det := rfl

private theorem alternant3_expand (p q r : ℕ) (x₁ x₂ x₃ : ℂ) :
    alternant3 p q r x₁ x₂ x₃ = x₁ ^ p * (x₂ ^ q * x₃ ^ r - x₃ ^ q * x₂ ^ r) -
      x₂ ^ p * (x₁ ^ q * x₃ ^ r - x₃ ^ q * x₁ ^ r) +
      x₃ ^ p * (x₁ ^ q * x₂ ^ r - x₂ ^ q * x₁ ^ r) := by
  rw [alternant3_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring

private theorem sl3Char_eq_eval (a b : ℕ) (hba : b ≤ a) (x₁ x₂ x₃ : ℂˣ) :
    sl3Char a b hba x₁ x₂ x₃ = MvPolynomial.eval (fun i : Fin 3 ↦ (![x₁, x₂, x₃] i : ℂ))
      (diagramSchurPoly 3 ℂ (sl3Weight a b hba).detShiftShape) := by
  rw [sl3Char_def, char_rationalWeylFDRep_diagonal_eq_eval_diagramSchurPoly,
    detShift_sl3Weight, zpow_zero, Units.val_one, one_mul]

private theorem eval_alternant_fin3 (α : Fin 3 → ℕ) (x₁ x₂ x₃ : ℂ) :
    MvPolynomial.eval ![x₁, x₂, x₃] (alternant (Fin 3) ℂ α) =
      alternant3 (α 0) (α 1) (α 2) x₁ x₂ x₃ := by
  rw [alternant_def, RingHom.map_det, ← Matrix.det_transpose, alternant3_def]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply, Matrix.of_apply]

private theorem sl3Weight_betaNumber (a b : ℕ) (hba : b ≤ a) :
    (fun j : Fin 3 ↦ (sl3Weight a b hba).detShiftShape.betaNumber 3 j) = ![a + 2, b + 1, 0] := by
  ext j; rw [YoungDiagram.betaNumber_def, DominantWeight.rowLen_detShiftShape]; fin_cases j <;> simp

/-- **Jacobi bialternant identity for $\mathrm{SL}_3(\mathbb{C})$**: multiplying `sl3Char a b hba`
by `vandermonde3` yields `alternant3 (a + 2) (b + 1) 0`. -/
theorem sl3Char_mul_vandermonde3 (a b : ℕ) (hba : b ≤ a) (x₁ x₂ x₃ : ℂˣ) :
    sl3Char a b hba x₁ x₂ x₃ * vandermonde3 x₁ x₂ x₃ = alternant3 (a + 2) (b + 1) 0 x₁ x₂ x₃ := by
  have hev := congrArg (MvPolynomial.eval ![(x₁ : ℂ), (x₂ : ℂ), (x₃ : ℂ)])
    (diagramSchurPoly_mul_alternant (R := ℂ) 3 (sl3Weight a b hba).detShiftShape
      (sl3Weight a b hba).colLen_zero_detShiftShape_le)
  rw [map_mul, sl3Weight_betaNumber, eval_alternant_fin3, eval_alternant_fin3] at hev
  rw [sl3Char_eq_eval, show (fun i : Fin 3 ↦ (![x₁, x₂, x₃] i : ℂ)) = ![(x₁ : ℂ), x₂, x₃] by
    ext i; fin_cases i <;> rfl, show vandermonde3 (x₁ : ℂ) x₂ x₃ = alternant3 2 1 0 x₁ x₂ x₃ by
      rw [alternant3_expand, vandermonde3_def]; ring]
  exact hev

/-- Evaluation of `sl3Char` at `(1, 1, 1)` recovers `TauCeti.weylDimension`. -/
@[simp] theorem sl3Char_one (a b : ℕ) (hba : b ≤ a) :
    sl3Char a b hba 1 1 1 = (weylDimension (sl3Weight a b hba) : ℂ) := by
  rw [sl3Char_def, show ![(1 : ℂˣ), 1, 1] = 1 by ext i; fin_cases i <;> rfl,
    map_one, FDRep.char_one, finrank_rationalWeylFDRep]

/-- Exact cleared-denominator $\mathrm{SL}_3(\mathbb{C})$ Weyl dimension formula in `ℕ`. -/
theorem two_mul_weylDimension_sl3Weight (a b : ℕ) (hba : b ≤ a) :
    2 * weylDimension (sl3Weight a b hba) = (a - b + 1) * (b + 1) * (a + 2) := by
  have hmul := weylDimension_mul_superFactorial (sl3Weight a b hba)
  rw [show ((3 - 1 : ℕ).superFactorial : ℤ) = 2 by decide, weylDimensionNumerator_eq_prod_prod,
    Fin.prod_univ_three, show Ioi (0 : Fin 3) = {1, 2} by decide,
    show Ioi (1 : Fin 3) = {2} by decide, show Ioi (2 : Fin 3) = ∅ by decide] at hmul
  simp only [prod_insert, mem_singleton, Fin.reduceEq, not_false_eq_true, prod_singleton,
    prod_empty, mul_one, sl3Weight_apply_zero, sl3Weight_apply_one, sl3Weight_apply_two,
    Fin.val_zero, Fin.val_one, Fin.val_two] at hmul
  zify; rw [Int.ofNat_sub hba]; push_cast at hmul ⊢; linarith

/-- Cleared-denominator $\mathrm{SL}_3(\mathbb{C})$ dimension identity on `sl3Char`. -/
theorem two_mul_sl3Char_one (a b : ℕ) (hba : b ≤ a) :
    2 * sl3Char a b hba 1 1 1 = ((a - b + 1 : ℕ) * (b + 1) * (a + 2) : ℂ) := by
  rw [sl3Char_one]
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
    congrArg (fun n : ℕ ↦ (n : ℂ)) (two_mul_weylDimension_sl3Weight a b hba)

private theorem alternant_fin3_expand (α : Fin 3 → ℕ) :
    alternant (Fin 3) ℂ α = (X 0 : MvPolynomial (Fin 3) ℂ) ^ α 0 *
        ((X 1) ^ α 1 * (X 2) ^ α 2 - (X 2) ^ α 1 * (X 1) ^ α 2) -
      (X 1) ^ α 0 * ((X 0) ^ α 1 * (X 2) ^ α 2 - (X 2) ^ α 1 * (X 0) ^ α 2) +
      (X 2) ^ α 0 * ((X 0) ^ α 1 * (X 1) ^ α 2 - (X 1) ^ α 1 * (X 0) ^ α 2) := by
  rw [alternant_def, ← Matrix.det_transpose, Matrix.det_fin_three]
  simp only [Matrix.transpose_apply, Matrix.of_apply]; ring

private theorem sl3Char_eq_eval_of_mul_alternant (a b : ℕ) (hba : b ≤ a)
    (P : MvPolynomial (Fin 3) ℂ)
    (hP : P * ((X 0 : MvPolynomial (Fin 3) ℂ) ^ 2 * (X 1 - X 2) - X 1 ^ 2 * (X 0 - X 2) +
        X 2 ^ 2 * (X 0 - X 1)) =
      X 0 ^ (a + 2) * (X 1 ^ (b + 1) - X 2 ^ (b + 1)) -
        X 1 ^ (a + 2) * (X 0 ^ (b + 1) - X 2 ^ (b + 1)) +
        X 2 ^ (a + 2) * (X 0 ^ (b + 1) - X 1 ^ (b + 1))) (x₁ x₂ x₃ : ℂˣ) :
    sl3Char a b hba x₁ x₂ x₃ = MvPolynomial.eval (fun i : Fin 3 ↦ (![x₁, x₂, x₃] i : ℂ)) P := by
  have heq : diagramSchurPoly 3 ℂ (sl3Weight a b hba).detShiftShape = P := by
    refine mul_right_cancel₀ (alternant_ne_zero_of_injective (injective_staircase 3)) ?_
    rw [diagramSchurPoly_mul_alternant 3 _ (sl3Weight a b hba).colLen_zero_detShiftShape_le,
      sl3Weight_betaNumber, alternant_fin3_expand, alternant_fin3_expand]
    simpa only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.reduceSub, pow_zero, pow_one,
      mul_one, one_mul] using hP.symm
  rw [sl3Char_eq_eval, heq]

@[simp] theorem sl3Char_zero_zero (a b c : ℂˣ) : sl3Char 0 0 le_rfl a b c = 1 := by
  rw [sl3Char_eq_eval_of_mul_alternant 0 0 le_rfl 1 (by ring)]; simp

/-- Explicit character of the fundamental representation $(1, 0, 0)$ of $\mathrm{SL}_3$. -/
theorem sl3Char_one_zero (a b c : ℂˣ) :
    sl3Char 1 0 (by omega) a b c = (a : ℂ) + (b : ℂ) + (c : ℂ) := by
  rw [sl3Char_eq_eval_of_mul_alternant 1 0 (by omega) (X 0 + X 1 + X 2) (by ring)]; simp

/-- Explicit character of the dual fundamental representation $(1, 1, 0)$ of $\mathrm{SL}_3$. -/
theorem sl3Char_one_one (a b c : ℂˣ) :
    sl3Char 1 1 le_rfl a b c = (a : ℂ) * (b : ℂ) + (a : ℂ) * (c : ℂ) + (b : ℂ) * (c : ℂ) := by
  rw [sl3Char_eq_eval_of_mul_alternant 1 1 le_rfl (X 0 * X 1 + X 0 * X 2 + X 1 * X 2) (by ring)]
  simp

/-- On `a * b * c = 1`, `sl3Char 1 1 - sl3Char 1 0 = (1 - a)(1 - b)(1 - c)`. -/
theorem sl3Char_diff_eq_prod_sub {a b c : ℂˣ} (habc : a * b * c = 1) :
    sl3Char 1 1 le_rfl a b c - sl3Char 1 0 (by omega) a b c =
      (1 - (a : ℂ)) * (1 - (b : ℂ)) * (1 - (c : ℂ)) := by
  rw [sl3Char_one_one, sl3Char_one_zero]
  linear_combination (by simpa [Units.val_mul] using congrArg Units.val habc : (a : ℂ) * b * c = 1)

/-- Continuity of `TauCeti.sl3Char` along any coordinatewise-converging filter. -/
theorem tendsto_sl3Char {α : Type*} {l : Filter α} (a b : ℕ) (hba : b ≤ a)
    {f₁ f₂ f₃ : α → ℂˣ} {x₁ x₂ x₃ : ℂˣ}
    (h₁ : Tendsto (fun t ↦ (f₁ t : ℂ)) l (𝓝 (x₁ : ℂ)))
    (h₂ : Tendsto (fun t ↦ (f₂ t : ℂ)) l (𝓝 (x₂ : ℂ)))
    (h₃ : Tendsto (fun t ↦ (f₃ t : ℂ)) l (𝓝 (x₃ : ℂ))) :
    Tendsto (fun t ↦ sl3Char a b hba (f₁ t) (f₂ t) (f₃ t)) l (𝓝 (sl3Char a b hba x₁ x₂ x₃)) := by
  simp_rw [sl3Char_eq_eval]
  exact (MvPolynomial.continuous_eval (p := diagramSchurPoly 3 ℂ
    (sl3Weight a b hba).detShiftShape)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ by fin_cases i <;> simpa using ‹_›)

/-- Permutation invariance of `TauCeti.sl3Char` under any `σ : Equiv.Perm (Fin 3)`. -/
theorem sl3Char_perm (a b : ℕ) (hba : b ≤ a) (t : Fin 3 → ℂˣ) (σ : Equiv.Perm (Fin 3)) :
    sl3Char a b hba (t (σ 0)) (t (σ 1)) (t (σ 2)) = sl3Char a b hba (t 0) (t 1) (t 2) := by
  rw [sl3Char_eq_eval, sl3Char_eq_eval]
  have hvec (k : Fin 3) : ![t 0, t 1, t 2] k = t k := by fin_cases k <;> rfl
  have h1 : (fun i : Fin 3 ↦ (![t (σ 0), t (σ 1), t (σ 2)] i : ℂ)) =
      (fun i : Fin 3 ↦ (![t 0, t 1, t 2] i : ℂ)) ∘ σ := by
    ext i; simp only [Function.comp_apply, hvec (σ i)]; fin_cases i <;> rfl
  rw [h1, ← MvPolynomial.eval_rename,
    (isSymmetric_diagramSchurPoly 3 ℂ (sl3Weight a b hba).detShiftShape) σ]

/-! ### Unimodular-torus curve cancellation of `vandermonde3` -/

private noncomputable def expUnit (m : ℤ) (t : ℝ) : ℂˣ :=
  Units.mk0 ((Real.exp ((m : ℝ) * t) : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))

private theorem expUnit_mul_triple (a b c : ℂˣ) (habc : a * b * c = 1) (t : ℝ) :
    (a * expUnit 1 t) * (b * expUnit 2 t) * (c * expUnit (-3) t) = 1 := by
  have he : expUnit 1 t * expUnit 2 t * expUnit (-3) t = 1 := Units.ext <| by
    simp only [Units.val_mul, Units.val_one, expUnit, Units.val_mk0, ← Complex.ofReal_mul,
      ← Real.exp_add]
    rw [show ((1 : ℤ) : ℝ) * t + ((2 : ℤ) : ℝ) * t + ((-3 : ℤ) : ℝ) * t = 0 by push_cast; ring,
      Real.exp_zero, Complex.ofReal_one]
  rw [show (a * expUnit 1 t) * (b * expUnit 2 t) * (c * expUnit (-3) t) =
    (a * b * c) * (expUnit 1 t * expUnit 2 t * expUnit (-3) t) by ac_rfl, habc, he, mul_one]

private theorem expUnit_eq_pos_bound (u v : ℂˣ) (m n : ℤ) (hmn : m ≠ n) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → u * expUnit m t ≠ v * expUnit n t := by
  have hsub (t : ℝ) : expUnit m t * (expUnit n t)⁻¹ = expUnit (m - n) t := Units.ext <| by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, expUnit, Units.val_mk0]
    rw [mul_inv_eq_iff_eq_mul₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)),
      ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; push_cast; ring
  have hr (t : ℝ) (ht : u * expUnit m t = v * expUnit n t) : expUnit (m - n) t = u⁻¹ * v := by
    rw [← hsub t, ← inv_mul_cancel_left u (expUnit m t), ht, mul_assoc, mul_inv_cancel_right]
  by_cases h : ∃ t₀ > 0, u * expUnit m t₀ = v * expUnit n t₀
  · rcases h with ⟨t₀, ht₀, heq⟩
    exact ⟨t₀, ht₀, fun t _ hlt hpt ↦ hlt.ne (mul_left_cancel₀
      (by exact_mod_cast sub_ne_zero.mpr hmn : ((m - n : ℤ) : ℝ) ≠ 0) (Real.exp_injective
        (Complex.ofReal_injective (congrArg Units.val ((hr t hpt).trans (hr t₀ heq).symm)))))⟩
  · exact ⟨1, zero_lt_one, fun t ht _ hpt ↦ h ⟨t, ht, hpt⟩⟩

private theorem tendsto_mul_expUnit (u : ℂˣ) (m : ℤ) :
    Tendsto (fun t : ℝ ↦ ((u * expUnit m t : ℂˣ) : ℂ)) (𝓝[>] 0) (𝓝 (u : ℂ)) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp ((m : ℝ) * t)) (𝓝[>] 0) (𝓝 (Real.exp ((m : ℝ) * 0))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt
  rw [mul_zero, Real.exp_zero] at h1
  simpa only [Units.val_mul, expUnit, Units.val_mk0, Function.comp_apply, Complex.ofReal_one,
    mul_one] using (tendsto_const_nhds (x := (u : ℂ))).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp h1)

private theorem tendsto_sl3Char_curve (p q : ℕ) (hqp : q ≤ p) (a b c : ℂˣ) :
    Tendsto (fun t : ℝ ↦ sl3Char p q hqp (a * expUnit 1 t) (b * expUnit 2 t) (c * expUnit (-3) t))
      (𝓝[>] 0) (𝓝 (sl3Char p q hqp a b c)) :=
  tendsto_sl3Char p q hqp (tendsto_mul_expUnit a 1) (tendsto_mul_expUnit b 2)
    (tendsto_mul_expUnit c (-3))

private theorem eq_of_mul_vandermonde3_eq_unimodular {F G : ℂˣ → ℂˣ → ℂˣ → ℂ} {a b c : ℂˣ}
    (habc : a * b * c = 1)
    (hF : Tendsto (fun t : ℝ ↦ F (a * expUnit 1 t) (b * expUnit 2 t) (c * expUnit (-3) t))
      (𝓝[>] 0) (𝓝 (F a b c)))
    (hG : Tendsto (fun t : ℝ ↦ G (a * expUnit 1 t) (b * expUnit 2 t) (c * expUnit (-3) t))
      (𝓝[>] 0) (𝓝 (G a b c)))
    (heq : ∀ x y z : ℂˣ, x * y * z = 1 →
      F x y z * vandermonde3 x y z = G x y z * vandermonde3 x y z) : F a b c = G a b c := by
  obtain ⟨δ₁, hδ₁, h1⟩ := expUnit_eq_pos_bound a b 1 2 (by omega)
  obtain ⟨δ₂, hδ₂, h2⟩ := expUnit_eq_pos_bound a c 1 (-3) (by omega)
  obtain ⟨δ₃, hδ₃, h3⟩ := expUnit_eq_pos_bound b c 2 (-3) (by omega)
  refine tendsto_nhds_unique hF (hG.congr' (Filter.eventually_of_mem
    (Ioo_mem_nhdsGT (lt_min hδ₁ (lt_min hδ₂ hδ₃))) fun t ht ↦ ?_))
  have hne (δ : ℝ) (hδ : min δ₁ (min δ₂ δ₃) ≤ δ) {u v : ℂˣ}
      (hf : 0 < t → t < δ → u ≠ v) : (u : ℂ) - (v : ℂ) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hf ht.1 (ht.2.trans_le hδ) (Units.ext h)
  exact (mul_right_cancel₀ (mul_ne_zero (mul_ne_zero
    (hne δ₁ (min_le_left _ _) (h1 t))
    (hne δ₂ ((min_le_right _ _).trans (min_le_left _ _)) (h2 t)))
    (hne δ₃ ((min_le_right _ _).trans (min_le_right _ _)) (h3 t)))
    (heq _ _ _ (expUnit_mul_triple a b c habc t))).symm

/-- **Contragredient duality on the unimodular torus**: for `a * b * c = 1` and `q ≤ p`,
inverting all three coordinates sends `(p, q, 0)` to `(p, p - q, 0)`. -/
theorem sl3Char_inv_of_mul_eq_one (p q : ℕ) (hqp : q ≤ p) {a b c : ℂˣ} (habc : a * b * c = 1) :
    sl3Char p q hqp a⁻¹ b⁻¹ c⁻¹ = sl3Char p (p - q) (Nat.sub_le p q) a b c := by
  have hi (u : ℂˣ) (m : ℤ) :
      Tendsto (fun t : ℝ ↦ (((u * expUnit m t)⁻¹ : ℂˣ) : ℂ)) (𝓝[>] 0) (𝓝 ((u⁻¹ : ℂˣ) : ℂ)) := by
    simpa only [Units.val_inv_eq_inv_val] using (tendsto_mul_expUnit u m).inv₀ u.ne_zero
  refine eq_of_mul_vandermonde3_eq_unimodular
    (F := fun x y z ↦ sl3Char p q hqp x⁻¹ y⁻¹ z⁻¹)
    (G := fun x y z ↦ sl3Char p (p - q) (Nat.sub_le p q) x y z) habc
    (tendsto_sl3Char p q hqp (hi a 1) (hi b 2) (hi c (-3)))
    (tendsto_sl3Char_curve p (p - q) (Nat.sub_le p q) a b c) fun x y z hxyz ↦ ?_
  have hval : (x : ℂ) * y * z = 1 := by simpa [Units.val_mul] using congrArg Units.val hxyz
  have hvan : vandermonde3 ((x⁻¹ : ℂˣ) : ℂ) ((y⁻¹ : ℂˣ) : ℂ) ((z⁻¹ : ℂˣ) : ℂ) =
      -vandermonde3 (x : ℂ) (y : ℂ) (z : ℂ) := by
    rw [vandermonde3_def, vandermonde3_def]; simp only [Units.val_inv_eq_inv_val]
    have hx := x.ne_zero; have hy := y.ne_zero; have hz := z.ne_zero; field_simp
    linear_combination ((x : ℂ) - y) * (x - z) * (y - z) * ((x : ℂ) * y * z + 1) * hval
  have h1 (u : ℂˣ) : ((u⁻¹ : ℂˣ) : ℂ) ^ (p + 2) * (u : ℂ) ^ (p + 2) = 1 := by
    rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  have h2 (u : ℂˣ) : ((u⁻¹ : ℂˣ) : ℂ) ^ (q + 1) * (u : ℂ) ^ (p + 2) = (u : ℂ) ^ (p - q + 1) := by
    rw [show (u : ℂ) ^ (p + 2) = (u : ℂ) ^ (q + 1) * (u : ℂ) ^ (p - q + 1) by
        rw [← pow_add]; congr 1; omega,
      ← mul_assoc, ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow, one_mul]
  let D := Matrix.diagonal ![(x : ℂ) ^ (p + 2), (y : ℂ) ^ (p + 2), (z : ℂ) ^ (p + 2)]
  have hdetD : D.det = 1 := by
    simp only [D, Matrix.det_diagonal, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [← mul_pow, ← mul_pow, hval, one_pow]
  have halt : alternant3 (p + 2) (q + 1) 0 ((x⁻¹ : ℂˣ) : ℂ) ((y⁻¹ : ℂˣ) : ℂ) ((z⁻¹ : ℂˣ) : ℂ) =
      -alternant3 (p + 2) (p - q + 1) 0 (x : ℂ) (y : ℂ) (z : ℂ) := by
    rw [alternant3_def, ← mul_one (Matrix.det _), ← hdetD, ← Matrix.det_mul, Matrix.det_fin_three,
      alternant3_expand]
    simp only [D, Matrix.mul_diagonal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, pow_zero, one_mul, h1, h2]; ring
  rw [sl3Char_mul_vandermonde3]
  exact neg_inj.mp (by
    simpa only [hvan, halt, mul_neg] using sl3Char_mul_vandermonde3 p q hqp x⁻¹ y⁻¹ z⁻¹)

/-! ### 3. Genuine $G_2(\mathbb{C})$ torus character via $\mathrm{SL}_3(\mathbb{C})$ branching -/

/-- Torus character of the irreducible $G_2(\mathbb{C})$ representation $V_{k, l}$ restricted to
the maximal torus of $\mathrm{SL}_3(\mathbb{C}) \subset G_2(\mathbb{C})$, defined directly by the
multiplicity-free $\mathrm{SL}_3(\mathbb{C})$ branching sum of `TauCeti.sl3Char`. -/
noncomputable def g2SL3Char (k l : ℕ) (a b c : ℂˣ) : ℂ :=
  ∑ p ∈ Icc l (k + l), ∑ q ∈ range (l + 1), ∑ r ∈ Icc q p,
    if h : r ≤ p + q then sl3Char (p + q) r h a b c else 0

/-- Definitional unfolding of `TauCeti.g2SL3Char`. -/
theorem g2SL3Char_def (k l : ℕ) (a b c : ℂˣ) : g2SL3Char k l a b c = ∑ p ∈ Icc l (k + l),
    ∑ q ∈ range (l + 1), ∑ r ∈ Icc q p,
      if h : r ≤ p + q then sl3Char (p + q) r h a b c else 0 := rfl

/-- Attached-index form of `TauCeti.g2SL3Char`, showing every summand is a genuine `sl3Char`. -/
theorem g2SL3Char_eq_sum_attach (k l : ℕ) (a b c : ℂˣ) :
    g2SL3Char k l a b c = ∑ p ∈ Icc l (k + l), ∑ q ∈ range (l + 1), ∑ r ∈ (Icc q p).attach,
      sl3Char (p + q) r.1 ((mem_Icc.mp r.2).2.trans (Nat.le_add_right p q)) a b c := by
  rw [g2SL3Char_def]; refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
  rw [← sum_attach (Icc q p)]
  exact sum_congr rfl fun r _ ↦ by simp [(mem_Icc.mp r.2).2.trans (Nat.le_add_right p q)]

/-- The $G_2$ Weyl denominator evaluated on the $\mathrm{SL}_3(\mathbb{C})$ maximal torus. -/
noncomputable def g2WeylDenom (a b c : ℂˣ) : ℂ :=
  vandermonde3 a b c * (sl3Char 1 1 le_rfl a b c - sl3Char 1 0 (by omega) a b c)

/-- Definitional unfolding of `TauCeti.g2WeylDenom`. -/
theorem g2WeylDenom_def (a b c : ℂˣ) : g2WeylDenom a b c =
    vandermonde3 a b c * (sl3Char 1 1 le_rfl a b c - sl3Char 1 0 (by omega) a b c) := rfl

/-- Six-root product factorization of the $G_2$ Weyl denominator on `a * b * c = 1`. -/
theorem g2WeylDenom_eq_prod_of_mul_eq_one {a b c : ℂˣ} (habc : a * b * c = 1) :
    g2WeylDenom a b c = ((a : ℂ) - b) * ((a : ℂ) - c) * ((b : ℂ) - c) *
      (1 - (a : ℂ)) * (1 - (b : ℂ)) * (1 - (c : ℂ)) := by
  rw [g2WeylDenom_def, vandermonde3_def, sl3Char_diff_eq_prod_sub habc]; ring

/-- Continuity of `TauCeti.g2SL3Char` along any coordinatewise-converging filter. -/
theorem tendsto_g2SL3Char {α : Type*} {l_f : Filter α} (k l : ℕ)
    {f₁ f₂ f₃ : α → ℂˣ} {x₁ x₂ x₃ : ℂˣ}
    (h₁ : Tendsto (fun t ↦ (f₁ t : ℂ)) l_f (𝓝 (x₁ : ℂ)))
    (h₂ : Tendsto (fun t ↦ (f₂ t : ℂ)) l_f (𝓝 (x₂ : ℂ)))
    (h₃ : Tendsto (fun t ↦ (f₃ t : ℂ)) l_f (𝓝 (x₃ : ℂ))) :
    Tendsto (fun t ↦ g2SL3Char k l (f₁ t) (f₂ t) (f₃ t)) l_f (𝓝 (g2SL3Char k l x₁ x₂ x₃)) := by
  simp_rw [g2SL3Char_eq_sum_attach]
  exact tendsto_finsetSum _ fun p _ ↦ tendsto_finsetSum _ fun q _ ↦
    tendsto_finsetSum _ fun r _ ↦ tendsto_sl3Char (p + q) r.1 _ h₁ h₂ h₃

/-- Permutation invariance of `TauCeti.g2SL3Char` under any `σ : Equiv.Perm (Fin 3)`. -/
theorem g2SL3Char_perm (k l : ℕ) (t : Fin 3 → ℂˣ) (σ : Equiv.Perm (Fin 3)) :
    g2SL3Char k l (t (σ 0)) (t (σ 1)) (t (σ 2)) = g2SL3Char k l (t 0) (t 1) (t 2) := by
  simp_rw [g2SL3Char_eq_sum_attach]
  exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦
    sum_congr rfl fun r _ ↦ sl3Char_perm (p + q) r.1 _ t σ

/-- Self-duality of every $G_2(\mathbb{C})$ character on `a * b * c = 1`. -/
theorem g2SL3Char_inv_of_mul_eq_one (k l : ℕ) {a b c : ℂˣ} (habc : a * b * c = 1) :
    g2SL3Char k l a⁻¹ b⁻¹ c⁻¹ = g2SL3Char k l a b c := by
  rw [g2SL3Char_def, g2SL3Char_def]
  refine sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ ?_
  have hqp : q ≤ p := by
    have := (mem_Icc.mp hp).1; have := Nat.lt_succ_iff.mp (mem_range.mp hq); omega
  have hm (r : ℕ) (hr : r ∈ Icc q p) : p + q - r ∈ Icc q p :=
    mem_Icc.mpr ⟨by have := (mem_Icc.mp hr).2; omega, by have := (mem_Icc.mp hr).1; omega⟩
  have hi (r : ℕ) (hr : r ∈ Icc q p) : p + q - (p + q - r) = r := by have := mem_Icc.mp hr; omega
  refine sum_nbij' (fun r ↦ p + q - r) (fun r ↦ p + q - r) hm hm hi hi fun r hr ↦ ?_
  have hr' := mem_Icc.mp hr; have h1 : r ≤ p + q := by omega
  simp only [h1, show p + q - r ≤ p + q by omega, ↓reduceDIte]
  exact sl3Char_inv_of_mul_eq_one (p + q) r h1 habc

/-! #### Cleared-denominator branching identity (telescoping in `alternant3`) -/

private theorem sum_Icc_sub_eq {R : Type*} [AddCommGroup R] {a b : ℕ} (hab : a ≤ b) (f g : ℕ → R)
    (hf : ∀ i, f i = g (i + 1)) : ∑ i ∈ Icc a b, (f i - g i) = g (b + 1) - g a := by
  simp_rw [hf]; induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [sum_Icc_succ_top (by omega), ih, sub_add_sub_cancel']

private theorem sum_Icc_sub_rev_eq {a b : ℕ} (hab : a ≤ b) (f g : ℕ → ℂ)
    (hg : ∀ i, g i = f (i + 1)) : ∑ i ∈ Icc a b, (f i - g i) = f a - f (b + 1) := by
  simpa only [neg_sub_neg] using
    sum_Icc_sub_eq hab (fun i ↦ -g i) (fun i ↦ -f i) (fun i ↦ by rw [hg i])

private theorem sum_range_sub_eq (n : ℕ) (f g : ℕ → ℂ) (hf : ∀ i, f i = g (i + 1)) :
    ∑ i ∈ range n, (f i - g i) = g n - g 0 := by simp_rw [hf]; exact sum_range_sub g n

private abbrev alt0 (x y z : ℂ) (M N : ℕ) : ℂ := alternant3 M N 0 x y z

private theorem sum_alternant3_inner {x y z : ℂ} (hxyz : x * y * z = 1) {p q : ℕ} (hqp : q ≤ p) :
    ∑ r ∈ Icc q p, (x * y + x * z + y * z - (x + y + z)) * alt0 x y z (p + q + 2) (r + 1) =
      ((alt0 x y z (p + q + 3) (p + 2) - alt0 x y z (p + q + 2) (p + 2)) -
        (alt0 x y z (p + q + 2) (p + 1) - alt0 x y z (p + q + 1) (p + 1))) +
      ((alt0 x y z (p + q + 2) (q + 1) - alt0 x y z (p + q + 3) (q + 1)) +
        (alt0 x y z (p + q + 2) q - alt0 x y z (p + q + 1) q)) := by
  set A := alt0 x y z
  have hsh (M N : ℕ) : alternant3 (M + 1) (N + 1) 1 x y z = A M N := by
    rw [show alternant3 (M + 1) (N + 1) 1 x y z = (x * y * z) * A M N by
      simp only [A, alternant3_expand, pow_succ, pow_zero]; ring, hxyz, one_mul]
  have hstep (r : ℕ) : (x * y + x * z + y * z - (x + y + z)) * A (p + q + 2) (r + 1) =
      (A (p + q + 3) (r + 2) - A (p + q + 3) (r + 1)) + (A (p + q + 1) (r + 1) - A (p + q + 1) r) +
      (A (p + q + 2) r - A (p + q + 2) (r + 1)) +
      (A (p + q + 2) (r + 1) - A (p + q + 2) (r + 2)) := by
    have h1 : (x * y + x * z + y * z - (x + y + z)) * A (p + q + 2) (r + 1) =
        A (p + q + 3) (r + 2) - A (p + q + 3) (r + 1) - A (p + q + 2) (r + 2) +
        alternant3 (p + q + 3) (r + 1) 1 x y z + alternant3 (p + q + 2) (r + 2) 1 x y z -
        alternant3 (p + q + 2) (r + 1) 1 x y z := by
      simp only [A, alternant3_expand, pow_succ, pow_zero]; ring
    rw [h1, hsh (p + q + 2) r, hsh (p + q + 1) (r + 1), hsh (p + q + 1) r]; ring
  simp_rw [hstep, sum_add_distrib]
  rw [sum_Icc_sub_eq hqp _ (fun r ↦ A (p + q + 3) (r + 1)) (fun _ ↦ rfl),
    sum_Icc_sub_eq hqp _ (A (p + q + 1)) (fun _ ↦ rfl),
    sum_Icc_sub_rev_eq hqp _ _ (fun _ ↦ rfl), sum_Icc_sub_rev_eq hqp _ _ (fun _ ↦ rfl)]; ring

private theorem sum_alternant3_triple {x y z : ℂ} (hxyz : x * y * z = 1) (k l : ℕ) :
    (x * y + x * z + y * z - (x + y + z)) *
      (∑ p ∈ Icc l (k + l), ∑ q ∈ range (l + 1), ∑ r ∈ Icc q p, alt0 x y z (p + q + 2) (r + 1)) =
      alt0 x y z (k + 2 * l + 3) (k + l + 2) - alt0 x y z (k + 2 * l + 3) (l + 1) := by
  set A := alt0 x y z
  let fP (p q : ℕ) := (A (p + q + 3) (p + 2) - A (p + q + 2) (p + 2)) -
    (A (p + q + 2) (p + 1) - A (p + q + 1) (p + 1))
  let fQ (p q : ℕ) :=
    (A (p + q + 2) (q + 1) - A (p + q + 3) (q + 1)) + (A (p + q + 2) q - A (p + q + 1) q)
  have hAd (m : ℕ) : A m m = 0 := by simp only [A, alternant3_expand]; ring
  have hAz (m : ℕ) : A m 0 = 0 := by simp only [A, alternant3_expand]; ring
  have hkl : l ≤ k + l := by omega
  let sr := sum_range_sub_eq (l + 1)
  have hP : ∑ p ∈ Icc l (k + l), ∑ q ∈ range (l + 1), fP p q =
      A (k + 2 * l + 3) (k + l + 2) - A (2 * l + 2) (l + 1) := by
    have hPq (p : ℕ) : ∑ q ∈ range (l + 1), fP p q =
        A (p + l + 3) (p + 2) - A (p + l + 2) (p + 1) := by
      dsimp only [fP]; rw [sum_sub_distrib,
        sr (fun q ↦ A (p + q + 3) (p + 2)) (fun q ↦ A (p + q + 2) (p + 2)) (fun _ ↦ rfl),
        sr (fun q ↦ A (p + q + 2) (p + 1)) (fun q ↦ A (p + q + 1) (p + 1)) (fun _ ↦ rfl)]
      simp only [Nat.add_zero, hAd, sub_zero]
      rw [show p + (l + 1) + 2 = p + l + 3 by omega, show p + (l + 1) + 1 = p + l + 2 by omega]
    simp_rw [hPq]
    rw [sum_Icc_sub_eq hkl _ (fun p ↦ A (p + l + 2) (p + 1)) (fun p ↦ by congr 1; omega),
      show k + l + 1 + l + 2 = k + 2 * l + 3 by omega, show k + l + 1 + 1 = k + l + 2 by omega,
      show l + l + 2 = 2 * l + 2 by omega]
  have hQ : ∑ p ∈ Icc l (k + l), ∑ q ∈ range (l + 1), fQ p q =
      A (2 * l + 2) (l + 1) - A (k + 2 * l + 3) (l + 1) := by
    rw [sum_comm]
    have hQp (q : ℕ) : ∑ p ∈ Icc l (k + l), fQ p q =
        (A (l + q + 2) (q + 1) - A (l + q + 1) q) -
          (A (k + l + q + 3) (q + 1) - A (k + l + q + 2) q) := by
      dsimp only [fQ]; rw [sum_add_distrib,
        sum_Icc_sub_rev_eq hkl (fun p ↦ A (p + q + 2) (q + 1)) _ (fun p ↦ by congr 1; omega),
        sum_Icc_sub_eq hkl _ (fun p ↦ A (p + q + 1) q) (fun p ↦ by congr 1; omega),
        show k + l + 1 + q + 2 = k + l + q + 3 by omega,
        show k + l + 1 + q + 1 = k + l + q + 2 by omega]; ring
    simp_rw [hQp]; rw [sum_sub_distrib,
      sr (fun q ↦ A (l + q + 2) (q + 1)) (fun q ↦ A (l + q + 1) q) (fun _ ↦ rfl),
      sr (fun q ↦ A (k + l + q + 3) (q + 1)) (fun q ↦ A (k + l + q + 2) q) (fun _ ↦ rfl)]
    simp only [Nat.add_zero, hAz, sub_zero]
    rw [show l + (l + 1) + 1 = 2 * l + 2 by omega,
      show k + l + (l + 1) + 2 = k + 2 * l + 3 by omega]
  rw [mul_sum, show (∑ p ∈ Icc l (k + l), (x * y + x * z + y * z - (x + y + z)) *
      ∑ q ∈ range (l + 1), ∑ r ∈ Icc q p, A (p + q + 2) (r + 1)) =
      (∑ p ∈ Icc l (k + l), ∑ q ∈ range (l + 1), fP p q) +
        ∑ p ∈ Icc l (k + l), ∑ q ∈ range (l + 1), fQ p q by
    rw [← sum_add_distrib]; refine sum_congr rfl fun p hp ↦ ?_
    rw [← sum_add_distrib, mul_sum]; refine sum_congr rfl fun q hq ↦ ?_
    rw [mul_sum]; exact sum_alternant3_inner hxyz (by
      have := (mem_Icc.mp hp).1; have := Nat.lt_succ_iff.mp (mem_range.mp hq); omega),
    hP, hQ]; ring

/-- **Cleared-denominator $G_2 \downarrow \mathrm{SL}_3$ branching identity**: for every dominant
weight `(k, l)` and every unimodular triple `a * b * c = 1`, multiplying `g2SL3Char k l a b c` by
`sl3Char 1 1 - sl3Char 1 0` equals the difference of two shifted $\mathrm{SL}_3$ characters. -/
theorem sl3Char_diff_mul_g2SL3Char (k l : ℕ) {a b c : ℂˣ} (habc : a * b * c = 1) :
    (sl3Char 1 1 le_rfl a b c - sl3Char 1 0 (by omega) a b c) * g2SL3Char k l a b c =
      sl3Char (k + 2 * l + 1) (k + l + 1) (by omega) a b c -
        sl3Char (k + 2 * l + 1) l (by omega) a b c := by
  let tc (p q : ℕ) (h : q ≤ p) := tendsto_sl3Char_curve p q h a b c
  refine eq_of_mul_vandermonde3_eq_unimodular
    (F := fun x y z ↦ (sl3Char 1 1 le_rfl x y z - sl3Char 1 0 (by omega) x y z) *
      g2SL3Char k l x y z)
    (G := fun x y z ↦ sl3Char (k + 2 * l + 1) (k + l + 1) (by omega) x y z -
      sl3Char (k + 2 * l + 1) l (by omega) x y z) habc
    (((tc 1 1 le_rfl).sub (tc 1 0 (by omega))).mul (tendsto_g2SL3Char k l
      (tendsto_mul_expUnit a 1) (tendsto_mul_expUnit b 2) (tendsto_mul_expUnit c (-3))))
    ((tc (k + 2 * l + 1) (k + l + 1) (by omega)).sub (tc (k + 2 * l + 1) l (by omega)))
    fun x y z hxyz ↦ ?_
  have hval : (x : ℂ) * y * z = 1 := by simpa [Units.val_mul] using congrArg Units.val hxyz
  rw [mul_assoc, sl3Char_one_one, sl3Char_one_zero]
  conv_rhs => rw [sub_mul, sl3Char_mul_vandermonde3, sl3Char_mul_vandermonde3]
  have hg : g2SL3Char k l x y z * vandermonde3 x y z = ∑ p ∈ Icc l (k + l),
      ∑ q ∈ range (l + 1), ∑ r ∈ Icc q p, alt0 x y z (p + q + 2) (r + 1) := by
    rw [g2SL3Char_def]; simp_rw [sum_mul]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r hr ↦ ?_
    have hle : r ≤ p + q := (mem_Icc.mp hr).2.trans (Nat.le_add_right p q)
    simp only [hle, ↓reduceDIte]; exact sl3Char_mul_vandermonde3 (p + q) r hle x y z
  rw [hg]; simpa only [show k + 2 * l + 1 + 2 = k + 2 * l + 3 by omega,
    show k + l + 1 + 1 = k + l + 2 by omega] using sum_alternant3_triple hval k l

/-- Quotient form of the $G_2 \downarrow \mathrm{SL}_3$ branching identity whenever
`sl3Char 1 1 - sl3Char 1 0 ≠ 0`. -/
theorem g2SL3Char_eq_div (k l : ℕ) {a b c : ℂˣ} (habc : a * b * c = 1)
    (hdiff : sl3Char 1 1 le_rfl a b c - sl3Char 1 0 (by omega) a b c ≠ 0) :
    g2SL3Char k l a b c = (sl3Char (k + 2 * l + 1) (k + l + 1) (by omega) a b c -
        sl3Char (k + 2 * l + 1) l (by omega) a b c) /
      (sl3Char 1 1 le_rfl a b c - sl3Char 1 0 (by omega) a b c) := by
  rw [eq_div_iff hdiff, mul_comm]; exact sl3Char_diff_mul_g2SL3Char k l habc

/-- Non-vacuity witness showing the denominator difference in `TauCeti.g2SL3Char_eq_div` is
nonzero at the unimodular triple `(2, 2, 1/4)`. -/
theorem exists_unimodular_sl3Char_diff_ne_zero :
    ∃ a b c : ℂˣ, a * b * c = 1 ∧ sl3Char 1 1 le_rfl a b c - sl3Char 1 0 (by omega) a b c ≠ 0 := by
  let a : ℂˣ := Units.mk0 2 (by norm_num); let c : ℂˣ := Units.mk0 (4 : ℂ)⁻¹ (by norm_num)
  have habc : a * a * c = 1 := Units.ext (by simp [a, c]; norm_num)
  exact ⟨a, a, c, habc, by rw [sl3Char_diff_eq_prod_sub habc]; simp [a, c]; norm_num⟩

/-! #### Dimension formula and bridge to `TauCeti.DynkinType.weylDimensionProduct_g2` -/

/-- Weyl dimension of the irreducible $G_2(\mathbb{C})$ representation with fundamental-weight
coordinates `(k, l)`. -/
def g2WeylDim (k l : ℕ) : ℕ :=
  ((k + 1) * (l + 1) * (k + 3 * l + 4) * (2 * k + 3 * l + 5) * (k + l + 2) * (k + 2 * l + 3)) / 120

/-- Definitional unfolding of `TauCeti.g2WeylDim`. -/
theorem g2WeylDim_def (k l : ℕ) : g2WeylDim k l = ((k + 1) * (l + 1) * (k + 3 * l + 4) *
    (2 * k + 3 * l + 5) * (k + l + 2) * (k + 2 * l + 3)) / 120 := rfl

private def g2DimPoly (k l : ℤ) : ℤ :=
  (k + 1) * (l + 1) * (k + 3 * l + 4) * (2 * k + 3 * l + 5) * (k + l + 2) * (k + 2 * l + 3)

private theorem sum_Icc_dim_inner (A : ℤ) {q p : ℕ} (hqp : q ≤ p) :
    6 * ∑ r ∈ Icc q p, (A - (r : ℤ) + 1) * ((r : ℤ) + 1) =
      6 * (A + 1) * ((p : ℤ) - q + 1) + 3 * A * ((p : ℤ) + q) * ((p : ℤ) - q + 1) -
        ((p : ℤ) * (p + 1) * (2 * p + 1) - ((q : ℤ) - 1) * q * (2 * q - 1)) := by
  induction p, hqp using Nat.le_induction with
  | base => simp; ring
  | succ p hqp ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; push_cast; ring

private theorem sum_range_dim_middle (p : ℤ) (l : ℕ) :
    10 * ∑ q ∈ range (l + 1), (p + (q : ℤ) + 2) *
        (6 * (p + q + 1) * (p - q + 1) + 3 * (p + q) * (p + q) * (p - q + 1) -
          (p * (p + 1) * (2 * p + 1) - ((q : ℤ) - 1) * q * (2 * q - 1))) =
      g2DimPoly (p - l) l - g2DimPoly (p - l - 1) l := by
  induction l with
  | zero => simp [g2DimPoly]; ring
  | succ l ih => rw [sum_range_succ, mul_add, ih]; simp only [g2DimPoly]; push_cast; ring

private theorem sum_weylDimension_sl3Weight_mul_120 (k l : ℕ) :
    120 * (∑ p ∈ Icc l (k + l), ∑ q ∈ range (l + 1), ∑ r ∈ Icc q p,
        if h : r ≤ p + q then weylDimension (sl3Weight (p + q) r h) else 0) =
      (k + 1) * (l + 1) * (k + 3 * l + 4) * (2 * k + 3 * l + 5) * (k + l + 2) *
        (k + 2 * l + 3) := by
  let S : ℕ := ∑ p ∈ Icc l (k + l), ∑ q ∈ range (l + 1), ∑ r ∈ Icc q p,
    if h : r ≤ p + q then weylDimension (sl3Weight (p + q) r h) else 0
  suffices h : (120 : ℤ) * (S : ℤ) = g2DimPoly (k : ℤ) l by
    exact_mod_cast (by simpa [g2DimPoly] using h : ((120 * S : ℕ) : ℤ) =
      (((k + 1) * (l + 1) * (k + 3 * l + 4) * (2 * k + 3 * l + 5) *
        (k + l + 2) * (k + 2 * l + 3) : ℕ) : ℤ))
  have h120 : (120 : ℤ) * (S : ℤ) = ∑ p ∈ Icc l (k + l),
      (g2DimPoly ((p : ℤ) - l) l - g2DimPoly ((p : ℤ) - l - 1) l) := by
    simp only [S, Nat.cast_sum]
    rw [show (120 : ℤ) = 10 * (6 * 2) by norm_num, mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [← sum_range_dim_middle (p : ℤ) l, mul_assoc, mul_sum]
    refine congrArg (10 * ·) (sum_congr rfl fun q hq ↦ ?_)
    have hqp : q ≤ p := by
      have := (mem_Icc.mp hp).1; have := Nat.lt_succ_iff.mp (mem_range.mp hq); omega
    rw [mul_assoc, mul_sum, mul_sum, ← sum_Icc_dim_inner ((p : ℤ) + q) hqp,
      mul_left_comm, mul_sum, mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    have hle : r ≤ p + q := (mem_Icc.mp hr).2.trans (Nat.le_add_right p q)
    simp only [hle, ↓reduceDIte]
    have hw := congrArg (fun n : ℕ ↦ (n : ℤ)) (two_mul_weylDimension_sl3Weight (p + q) r hle)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hw
    rw [Int.ofNat_sub hle] at hw; push_cast at hw; linear_combination (6 : ℤ) * hw
  rw [h120, sum_Icc_sub_eq (show l ≤ k + l by omega) _ (fun p ↦ g2DimPoly ((p : ℤ) - l - 1) l)
    (fun p ↦ by congr 1; push_cast; ring),
    show ((k + l + 1 : ℕ) : ℤ) - l - 1 = k by push_cast; ring,
    show (l : ℤ) - l - 1 = -1 by ring, show g2DimPoly (-1) l = 0 by simp [g2DimPoly], sub_zero]

/-- Exact divisibility of the $G_2$ Weyl dimension numerator by `120`. -/
theorem dvd_g2WeylDim_numerator (k l : ℕ) :
    120 ∣ (k + 1) * (l + 1) * (k + 3 * l + 4) * (2 * k + 3 * l + 5) * (k + l + 2) *
      (k + 2 * l + 3) := ⟨_, (sum_weylDimension_sl3Weight_mul_120 k l).symm⟩

/-- Cleared-denominator identity for `TauCeti.g2WeylDim`. -/
theorem mul_g2WeylDim (k l : ℕ) :
    120 * g2WeylDim k l = (k + 1) * (l + 1) * (k + 3 * l + 4) * (2 * k + 3 * l + 5) *
      (k + l + 2) * (k + 2 * l + 3) := Nat.mul_div_cancel' (dvd_g2WeylDim_numerator k l)

/-- Every irreducible $G_2(\mathbb{C})$ representation has strictly positive Weyl dimension. -/
theorem g2WeylDim_pos (k l : ℕ) : 0 < g2WeylDim k l := by
  have h := mul_g2WeylDim k l
  have : 0 < (k + 1) * (l + 1) * (k + 3 * l + 4) * (2 * k + 3 * l + 5) *
      (k + l + 2) * (k + 2 * l + 3) := by positivity
  omega

/-- Evaluating `g2SL3Char k l` at `(1, 1, 1)` yields `g2WeylDim k l`. -/
@[simp] theorem g2SL3Char_one_eq_g2WeylDim (k l : ℕ) :
    g2SL3Char k l 1 1 1 = (g2WeylDim k l : ℂ) := by
  have hnat : (∑ p ∈ Icc l (k + l), ∑ q ∈ range (l + 1), ∑ r ∈ Icc q p,
      if h : r ≤ p + q then weylDimension (sl3Weight (p + q) r h) else 0) = g2WeylDim k l :=
    Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 120)
      (by rw [sum_weylDimension_sl3Weight_mul_120, mul_g2WeylDim])
  rw [← hnat, g2SL3Char_def]; push_cast
  exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦
    sum_congr rfl fun r _ ↦ by split_ifs with h <;> simp [sl3Char_one]

open DynkinType in
/-- Bridge between `TauCeti.g2WeylDim` and `TauCeti.DynkinType.weylDimensionProduct_g2`. -/
theorem g2WeylDim_eq_weylDimensionProduct_g2 (k l : ℕ) :
    (g2WeylDim k l : ℚ) =
      ((∏ i ∈ posRootsFinset g2SimplyConnectedRootDatum g2SimplyConnectedBase,
        (g2SimplyConnectedRootDatum.toLinearMap ![(k : ℤ), (l : ℤ)]
          (g2SimplyConnectedRootDatum.coroot i) + g2SimplyConnectedBase.flip.height i) : ℤ) : ℚ) /
      ((∏ i ∈ posRootsFinset g2SimplyConnectedRootDatum g2SimplyConnectedBase,
        g2SimplyConnectedBase.flip.height i : ℤ) : ℚ) := by
  rw [weylDimensionProduct_g2]
  have h := congrArg (fun n : ℕ ↦ (n : ℚ)) (mul_g2WeylDim k l); push_cast at h ⊢; linarith

@[simp] theorem g2WeylDim_zero_zero : g2WeylDim 0 0 = 1 := by rw [g2WeylDim_def]

/-- The first fundamental representation of $G_2(\mathbb{C})$ has dimension `7`. -/
theorem g2WeylDim_one_zero : g2WeylDim 1 0 = 7 := by rw [g2WeylDim_def]

/-- The adjoint (second fundamental) representation of $G_2(\mathbb{C})$ has dimension `14`. -/
theorem g2WeylDim_zero_one : g2WeylDim 0 1 = 14 := by rw [g2WeylDim_def]

/-! #### Isolation of the top $\mathrm{SL}_3(\mathbb{C})$ summand -/

/-- Explicit decomposition of `TauCeti.g2SL3Char k l` isolating the unique top $\mathrm{SL}_3$
summand `sl3Char (k + 2 * l) (k + l)` from the strictly lower-degree branching summands. -/
theorem g2SL3Char_eq_top_add_lower (k l : ℕ) (a b c : ℂˣ) :
    g2SL3Char k l a b c = sl3Char (k + 2 * l) (k + l) (by omega) a b c +
      (∑ r ∈ Ico l (k + l),
          (if h : r ≤ k + 2 * l then sl3Char (k + 2 * l) r h a b c else 0) +
        (∑ q ∈ range l, ∑ r ∈ Icc q (k + l),
          (if h : r ≤ k + l + q then sl3Char (k + l + q) r h a b c else 0) +
        ∑ p ∈ Ico l (k + l), ∑ q ∈ range (l + 1), ∑ r ∈ Icc q p,
          (if h : r ≤ p + q then sl3Char (p + q) r h a b c else 0))) := by
  have hsplit (m n : ℕ) (hmn : m ≤ n) (f : ℕ → ℂ) :
      ∑ i ∈ Icc m n, f i = f n + ∑ i ∈ Ico m n, f i := by
    rw [show Icc m n = insert n (Ico m n) by ext i; simp; omega, sum_insert (by simp)]
  rw [g2SL3Char_def, hsplit l (k + l) (by omega), sum_range_succ, hsplit l (k + l) (by omega)]
  simp only [show k + l + l = k + 2 * l by omega, show k + l ≤ k + 2 * l by omega, ↓reduceDIte]
  ring

/-! #### Uniqueness of the order-2 conjugacy class in the unimodular torus -/

/-- Representative `(1, -1, -1)` of the unique order-2 Weyl-group orbit in the unimodular
maximal torus of $\mathrm{SL}_3(\mathbb{C}) \subset G_2(\mathbb{C})$. -/
def g2OrderTwoTorus : Fin 3 → ℂˣ := ![1, -1, -1]

/-- Definitional unfolding of `TauCeti.g2OrderTwoTorus`. -/
theorem g2OrderTwoTorus_def : g2OrderTwoTorus = ![1, -1, -1] := rfl

@[simp] theorem g2OrderTwoTorus_apply_zero : g2OrderTwoTorus 0 = 1 := rfl

@[simp] theorem g2OrderTwoTorus_apply_one : g2OrderTwoTorus 1 = -1 := rfl

@[simp] theorem g2OrderTwoTorus_apply_two : g2OrderTwoTorus 2 = -1 := rfl

/-- `TauCeti.g2OrderTwoTorus` is unimodular. -/
theorem g2OrderTwoTorus_mul :
    g2OrderTwoTorus 0 * g2OrderTwoTorus 1 * g2OrderTwoTorus 2 = 1 := by simp

/-- `TauCeti.g2OrderTwoTorus` has order dividing `2`. -/
theorem g2OrderTwoTorus_sq : g2OrderTwoTorus ^ 2 = 1 := by ext i; fin_cases i <;> simp

/-- `TauCeti.g2OrderTwoTorus` is nontrivial (hence has exact order `2`). -/
theorem g2OrderTwoTorus_ne_one : g2OrderTwoTorus ≠ 1 := fun h ↦ by
  have : (-1 : ℂ) = 1 := by simpa using congrArg Units.val (congrFun h 1)
  norm_num at this

/-- Every nontrivial order-2 element of the unimodular torus
`{t : Fin 3 → ℂˣ | t 0 * t 1 * t 2 = 1}` is a permutation of `TauCeti.g2OrderTwoTorus`. -/
theorem exists_perm_g2OrderTwoTorus {t : Fin 3 → ℂˣ}
    (ht_mul : t 0 * t 1 * t 2 = 1) (ht_sq : t ^ 2 = 1) (ht_ne : t ≠ 1) :
    ∃ σ : Equiv.Perm (Fin 3), t = g2OrderTwoTorus ∘ σ := by
  have hcoord (i : Fin 3) : t i = 1 ∨ t i = -1 := by
    have hsq : (t i : ℂ) ^ 2 = 1 := by
      simpa [Pi.pow_apply, Units.val_pow_eq_pow_val] using congrArg Units.val (congrFun ht_sq i)
    exact (sq_eq_one_iff.mp hsq).imp Units.ext (fun h ↦ Units.ext (by simpa using h))
  rcases hcoord 0 with h0 | h0 <;> rcases hcoord 1 with h1 | h1 <;>
    rcases hcoord 2 with h2 | h2 <;> simp [h0, h1, h2] at ht_mul
  · exact absurd (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2]) ht_ne
  · exact ⟨1, funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩
  · exact ⟨Equiv.swap 0 1, funext fun i ↦ by fin_cases i <;> simp_all [Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 0 2, funext fun i ↦ by fin_cases i <;> simp_all [Equiv.swap_apply_def]⟩

/-- All nontrivial order-2 elements of the unimodular torus share the same $G_2(\mathbb{C})$
character value, equal to `g2SL3Char k l 1 (-1) (-1)`. -/
theorem g2SL3Char_eq_of_orderTwo (k l : ℕ) {t : Fin 3 → ℂˣ}
    (ht_mul : t 0 * t 1 * t 2 = 1) (ht_sq : t ^ 2 = 1) (ht_ne : t ≠ 1) :
    g2SL3Char k l (t 0) (t 1) (t 2) = g2SL3Char k l 1 (-1) (-1) := by
  obtain ⟨σ, rfl⟩ := exists_perm_g2OrderTwoTorus ht_mul ht_sq ht_ne
  simpa only [Function.comp_apply, g2OrderTwoTorus_apply_zero, g2OrderTwoTorus_apply_one,
    g2OrderTwoTorus_apply_two] using g2SL3Char_perm k l g2OrderTwoTorus σ

end TauCeti
