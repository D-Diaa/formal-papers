/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.JonesPolynomial.RootOfUnityEvaluations.JonesRoots

import TauCeti.KnotTheory.Markov.Skein

/-!
# Cube/Sixth-Root Jones Evaluation and First Mod-3 Homology Rank of Double Branched Covers

This module builds directly on precompiled `TauCeti` braid, Markov-braid, and Seifert-matrix
carriers (via `PaperLib.KnotTheory.JonesPolynomial.RootOfUnityEvaluations.JonesRoots`). It
establishes the Lickorish--Millett evaluation at `unitZeta12 = exp (π * I / 6)` (corresponding to
`t = exp (π * I / 3)`), expressing `V_β(unitZeta12)` via
`PaperLib.KnotTheory.JonesPolynomial.seifertModThreeGaussSum (V + Vᵀ)` and deducing
`‖V_β(unitZeta12)‖ = √3 ^ PaperLib.KnotTheory.JonesPolynomial.braidFirstHomologyModThreeRank β`,
together with evaluations for the right-handed trefoil, positive Hopf link, two-component unlink,
`(2, 5)` torus knot, and `(2, 6)` torus link. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.JonesPolynomial.unitZeta12`,
  `PaperLib.KnotTheory.JonesPolynomial.zeta3`: distinguished primitive twelfth and cube roots of
  unity in `ℂ`.
* `PaperLib.KnotTheory.JonesPolynomial.seifertModThreeGaussSum`: normalized mod-`3` quadratic
  Gauss sum `G_3(S)` of an integer matrix `S`.
* `PaperLib.KnotTheory.JonesPolynomial.wordFirstHomologyModThreeRank`,
  `PaperLib.KnotTheory.JonesPolynomial.braidFirstHomologyModThreeRank`: first mod-`3` homology
  rank of the double branched cover of a closed braid.

## Main results

* `PaperLib.KnotTheory.JonesPolynomial.seifertModThreeGaussSum_congr`,
  `PaperLib.KnotTheory.JonesPolynomial.seifertModThreeGaussSum_enlargeColumn_add_transpose`,
  `PaperLib.KnotTheory.JonesPolynomial.seifertModThreeGaussSum_enlargeRow_add_transpose`:
  unimodular congruence and Seifert-matrix enlargement formulas for `seifertModThreeGaussSum`.
* `PaperLib.KnotTheory.JonesPolynomial.seifertModThreeGaussSum_norm_sq`: polarization
  norm-squared identity for symmetric integer matrices.
* `PaperLib.KnotTheory.JonesPolynomial.eval₂_unitZeta12_braidJones_eq_gaussSum`: exact
  Lickorish--Millett Gauss-sum evaluation of `braidJones β` at `unitZeta12`.
* `PaperLib.KnotTheory.JonesPolynomial.jonesEval_cubeSixthRoot_firstHomologyRank`,
  `PaperLib.KnotTheory.JonesPolynomial.norm_eval₂_unitZeta12_braidJones`: headline
  Lickorish--Millett modulus and mod-`3` homology rank identities.

## References

* W. B. R. Lickorish and K. C. Millett, *Some evaluations of link polynomials* (1986), Commentarii
  Mathematici Helvetici **61**, 349--359, Theorem 3.
* W. B. R. Lickorish, *An Introduction to Knot Theory* (1997), Graduate Texts in Mathematics
  **175**, Springer-Verlag, New York, Ch. 10.
* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), 2nd ed., Graduate Texts in Mathematics **84**, Springer-Verlag, New York, Ch. 6,
  doi:10.1007/978-1-4757-2103-4, ISBN 0-387-97329-X.
* [C. Kassel, *Quantum Groups*][Kassel1995] (1995), Graduate Texts in Mathematics **155**,
  Springer-Verlag, New York, Ch. XII--XIII, doi:10.1007/978-1-4612-0783-2, ISBN 0-387-94370-6,
  MR1321145.

## Tags

knot theory, Jones polynomial, Lickorish-Millett, Gauss sum, double branched cover, mod-3 homology
-/

public section

namespace PaperLib.KnotTheory.JonesPolynomial

open TauCeti LaurentPolynomial KnotTheory.BMWTangleJonesRoots
open scoped Matrix

/-! ### Section 1: Primitive Twelfth and Third Roots of Unity -/

private theorem real_sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem complex_sqrt3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  exact_mod_cast real_sqrt3_sq

/-- Primitive twelfth root of unity `exp (pi * I / 6)` as a unit of `ℂ`. -/
@[expose] noncomputable def unitZeta12 : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I / 6)) (Complex.exp_ne_zero _)

/-- Defining expression for `unitZeta12`. -/
theorem unitZeta12_def : unitZeta12 =
    Units.mk0 (Complex.exp (Real.pi * Complex.I / 6)) (Complex.exp_ne_zero _) := rfl

/-- Underlying complex exponential value of `unitZeta12`. -/
theorem val_unitZeta12_exp : (unitZeta12 : ℂ) = Complex.exp (Real.pi * Complex.I / 6) := rfl

/-- Cartesian form `(√3 + i) / 2` of `unitZeta12`. -/
@[simp]
theorem val_unitZeta12 : (unitZeta12 : ℂ) = (Real.sqrt 3 + Complex.I) / 2 := by
  rw [val_unitZeta12_exp, show Real.pi * Complex.I / 6 = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast; ring

/-- Cartesian form `(√3 - i) / 2` of `unitZeta12⁻¹`. -/
theorem val_unitZeta12_inv : ((unitZeta12⁻¹ : ℂˣ) : ℂ) = (Real.sqrt 3 - Complex.I) / 2 := by
  apply mul_left_cancel₀ unitZeta12.ne_zero
  rw [Units.mul_inv, val_unitZeta12]
  linear_combination -(1 / 4 : ℂ) * complex_sqrt3_sq + (1 / 4 : ℂ) * Complex.I_sq

/-- Sum `unitZeta12 + unitZeta12⁻¹ = √3`. -/
theorem val_unitZeta12_add_inv : (unitZeta12 : ℂ) + ((unitZeta12⁻¹ : ℂˣ) : ℂ) = Real.sqrt 3 := by
  rw [val_unitZeta12, val_unitZeta12_inv]; ring

/-- Difference `unitZeta12 - unitZeta12⁻¹ = i`. -/
theorem val_unitZeta12_sub_inv : (unitZeta12 : ℂ) - ((unitZeta12⁻¹ : ℂˣ) : ℂ) = Complex.I := by
  rw [val_unitZeta12, val_unitZeta12_inv]; ring

/-- Complex exponential form `exp (π i / 3)` of `unitZeta12 ^ 2`. -/
theorem val_unitZeta12_sq_exp :
    ((unitZeta12 ^ 2 : ℂˣ) : ℂ) = Complex.exp (Real.pi * Complex.I / 3) := by
  rw [Units.val_pow_eq_pow_val, val_unitZeta12_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- Cartesian form `(1 + i √3) / 2` of `unitZeta12 ^ 2`. -/
theorem val_unitZeta12_sq : ((unitZeta12 ^ 2 : ℂˣ) : ℂ) = (1 + Complex.I * Real.sqrt 3) / 2 := by
  rw [Units.val_pow_eq_pow_val, val_unitZeta12]
  linear_combination (1 / 4 : ℂ) * complex_sqrt3_sq + (1 / 4 : ℂ) * Complex.I_sq

/-- Cartesian form `(1 - i √3) / 2` of `unitZeta12⁻¹ ^ 2`. -/
theorem val_unitZeta12_inv_sq :
    ((unitZeta12⁻¹ ^ 2 : ℂˣ) : ℂ) = (1 - Complex.I * Real.sqrt 3) / 2 := by
  rw [Units.val_pow_eq_pow_val, val_unitZeta12_inv]
  linear_combination (1 / 4 : ℂ) * complex_sqrt3_sq + (1 / 4 : ℂ) * Complex.I_sq

/-- Primitive cube root of unity `exp (2 * pi * I / 3)` in `ℂ`. -/
@[expose] noncomputable def zeta3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Defining expression for `zeta3`. -/
theorem zeta3_def : zeta3 = Complex.exp (2 * Real.pi * Complex.I / 3) := rfl

/-- Cartesian form `(-1 + i √3) / 2` of `zeta3`. -/
theorem zeta3_eq : zeta3 = (-1 + Complex.I * Real.sqrt 3) / 2 := by
  rw [show zeta3 = ((unitZeta12 ^ 2 : ℂˣ) : ℂ) ^ 2 by
      rw [zeta3_def, val_unitZeta12_sq_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring,
    val_unitZeta12_sq]
  linear_combination (Complex.I ^ 2 / 4) * complex_sqrt3_sq + (3 / 4 : ℂ) * Complex.I_sq

/-- Cyclotomic relation `1 + zeta3 + zeta3 ^ 2 = 0`. -/
theorem one_add_zeta3_add_zeta3_sq : 1 + zeta3 + zeta3 ^ 2 = 0 := by
  rw [zeta3_eq]
  linear_combination (Complex.I ^ 2 / 4) * complex_sqrt3_sq + (3 / 4 : ℂ) * Complex.I_sq

/-- Cube-root identity `zeta3 ^ 3 = 1`. -/
theorem zeta3_pow_three : zeta3 ^ 3 = 1 := by
  linear_combination (zeta3 - 1) * one_add_zeta3_add_zeta3_sq

/-- Complex conjugate of `zeta3` equals `zeta3 ^ 2`. -/
theorem star_zeta3 : starRingEnd ℂ zeta3 = zeta3 ^ 2 := by
  rw [show zeta3 ^ 2 = -1 - zeta3 by linear_combination one_add_zeta3_add_zeta3_sq, zeta3_eq]
  simp only [map_div₀, map_add, map_neg, map_one, map_mul, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal]; ring

/-- `zeta3` has unit complex norm. -/
theorem norm_zeta3 : ‖zeta3‖ = 1 := by
  rw [zeta3_def, show 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Skein cancellation identity `unitZeta12⁻¹ ^ 2 * zeta3 - unitZeta12 ^ 2 = 0`. -/
theorem unitZeta12_inv_sq_mul_zeta3_sub_sq :
    ((unitZeta12⁻¹ ^ 2 : ℂˣ) : ℂ) * zeta3 - ((unitZeta12 ^ 2 : ℂˣ) : ℂ) = 0 := by
  rw [val_unitZeta12_inv_sq, zeta3_eq, val_unitZeta12_sq]
  linear_combination -(Complex.I ^ 2 / 4) * complex_sqrt3_sq - (3 / 4 : ℂ) * Complex.I_sq

/-- Difference identity `unitZeta12⁻¹ ^ 2 - unitZeta12 ^ 2 = -i √3`. -/
theorem unitZeta12_inv_sq_sub_sq :
    ((unitZeta12⁻¹ ^ 2 : ℂˣ) : ℂ) - ((unitZeta12 ^ 2 : ℂˣ) : ℂ) = -Complex.I * Real.sqrt 3 := by
  rw [val_unitZeta12_inv_sq, val_unitZeta12_sq]; ring

/-! ### Section 2: Mod-3 Quadratic Gauss Sums and Polarization -/

private def quadModThree {ι : Type*} [Fintype ι] (S : Matrix ι ι ℤ) (x : ι → ZMod 3) : ZMod 3 :=
  ∑ a : ι, ∑ b : ι, x a * (S a b : ZMod 3) * x b

/-- Normalized mod-3 quadratic Gauss sum of an integer matrix `S`. -/
noncomputable def seifertModThreeGaussSum {ι : Type*} [Fintype ι] (S : Matrix ι ι ℤ) : ℂ :=
  let _ := Classical.decEq ι
  ∑ x : ι → ZMod 3, zeta3 ^ (∑ a : ι, ∑ b : ι, x a * (S a b : ZMod 3) * x b).val

/-- Defining sum formula for `seifertModThreeGaussSum`. -/
theorem seifertModThreeGaussSum_def {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℤ) :
    seifertModThreeGaussSum S =
      ∑ x : ι → ZMod 3, zeta3 ^ (∑ a : ι, ∑ b : ι, x a * (S a b : ZMod 3) * x b).val := by
  unfold seifertModThreeGaussSum
  exact Finset.sum_congr
    (congrArg (@Finset.univ (ι → ZMod 3)) (Subsingleton.elim _ _)) fun _ _ ↦ rfl

private theorem seifertModThreeGaussSum_eq_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℤ) :
    seifertModThreeGaussSum S = ∑ x : ι → ZMod 3, zeta3 ^ (quadModThree S x).val :=
  seifertModThreeGaussSum_def S

private theorem quadModThree_eq_dotProduct {ι : Type*} [Fintype ι] (S : Matrix ι ι ℤ)
    (x : ι → ZMod 3) : quadModThree S x = x ⬝ᵥ (S.map (Int.castRingHom (ZMod 3))) *ᵥ x := by
  simp [quadModThree, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

private theorem zeta3_pow_val_add (a b : ZMod 3) :
    zeta3 ^ (a + b).val = zeta3 ^ a.val * zeta3 ^ b.val := by
  have hmod (k : ℕ) : zeta3 ^ (k % 3) = zeta3 ^ k := by
    conv_rhs => rw [← Nat.div_add_mod k 3]
    rw [pow_add, pow_mul, zeta3_pow_three, one_pow, one_mul]
  rw [ZMod.val_add, hmod, pow_add]

private theorem zeta3_pow_val_sub (a b : ZMod 3) :
    zeta3 ^ (a - b).val = zeta3 ^ a.val * starRingEnd ℂ (zeta3 ^ b.val) := by
  have h := zeta3_pow_val_add (a - b) b; rw [sub_add_cancel] at h
  have hu : zeta3 ^ b.val * starRingEnd ℂ (zeta3 ^ b.val) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, norm_zeta3]; simp
  calc zeta3 ^ (a - b).val
      = zeta3 ^ (a - b).val * (zeta3 ^ b.val * starRingEnd ℂ (zeta3 ^ b.val)) := by rw [hu, mul_one]
    _ = zeta3 ^ a.val * starRingEnd ℂ (zeta3 ^ b.val) := by rw [← mul_assoc, h]

private theorem sum_zmod3 (f : ZMod 3 → ℂ) : (∑ a : ZMod 3, f a) = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private theorem sum_zeta3_add_mul (c d : ZMod 3) (hd : d ≠ 0) :
    (∑ b : ZMod 3, zeta3 ^ (c + d * b).val) = 0 := by
  let e : ZMod 3 ≃ ZMod 3 :=
    { toFun := fun b ↦ c + d * b, invFun := fun r ↦ d⁻¹ * (r - c)
      left_inv := fun b ↦ by simp [← mul_assoc, inv_mul_cancel₀ hd]
      right_inv := fun r ↦ by simp [← mul_assoc, mul_inv_cancel₀ hd] }
  refine (Equiv.sum_comp e (fun r : ZMod 3 ↦ zeta3 ^ r.val)).trans ?_
  rw [sum_zmod3, show (0 : ZMod 3).val = 0 by decide, show (1 : ZMod 3).val = 1 by decide,
    show (2 : ZMod 3).val = 2 by decide, pow_zero, pow_one]; exact one_add_zeta3_add_zeta3_sq

/-- On an empty index set, `seifertModThreeGaussSum` equals `1`. -/
theorem seifertModThreeGaussSum_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (S : Matrix ι ι ℤ) : seifertModThreeGaussSum S = 1 := by
  classical
  rw [seifertModThreeGaussSum_def]
  have : Unique (ι → ZMod 3) := Pi.uniqueOfIsEmpty _; rw [Fintype.sum_unique]; simp

/-- Reindexing rows and columns by `e : κ ≃ ι` preserves `seifertModThreeGaussSum`. -/
theorem seifertModThreeGaussSum_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Matrix ι ι ℤ) (e : κ ≃ ι) :
    seifertModThreeGaussSum (S.submatrix e e) = seifertModThreeGaussSum S := by
  classical
  rw [seifertModThreeGaussSum_eq_quad, seifertModThreeGaussSum_eq_quad]
  let φ : (ι → ZMod 3) ≃ (κ → ZMod 3) := Equiv.piCongrLeft' (fun _ ↦ ZMod 3) e.symm
  rw [← Equiv.sum_comp φ]; refine Finset.sum_congr rfl fun x _ ↦ ?_; congr 2
  simp only [quadModThree, Matrix.submatrix_apply, φ, Equiv.piCongrLeft'_apply, Equiv.symm_symm]
  rw [Equiv.sum_comp e (fun a ↦ ∑ k : κ, x a * (S a (e k) : ZMod 3) * x (e k))]
  exact Finset.sum_congr rfl fun a _ ↦ Equiv.sum_comp e (fun b ↦ x a * (S a b : ZMod 3) * x b)

/-- Unimodular congruence `P * S * Pᵀ` preserves `seifertModThreeGaussSum`. -/
theorem seifertModThreeGaussSum_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S P : Matrix ι ι ℤ) (hP : IsUnit P.det) :
    seifertModThreeGaussSum (P * S * Pᵀ) = seifertModThreeGaussSum S := by
  rw [seifertModThreeGaussSum_eq_quad, seifertModThreeGaussSum_eq_quad]
  set P₃ := P.map (Int.castRingHom (ZMod 3)); set S₃ := S.map (Int.castRingHom (ZMod 3))
  have hP₃ : IsUnit P₃.det :=
    (Int.castRingHom (ZMod 3)).map_det P ▸ hP.map (Int.castRingHom (ZMod 3))
  have hPt : IsUnit (P₃ᵀ).det := by simpa [Matrix.det_transpose] using hP₃
  let φ : (ι → ZMod 3) ≃ (ι → ZMod 3) :=
    { toFun := (P₃ᵀ *ᵥ ·), invFun := ((P₃ᵀ)⁻¹ *ᵥ ·)
      left_inv := fun _ ↦ by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPt]
      right_inv := fun _ ↦ by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hPt] }
  rw [← Equiv.sum_comp φ.symm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hxy : P₃ᵀ *ᵥ φ.symm y = y := φ.apply_symm_apply y
  congr 2; rw [quadModThree_eq_dotProduct, quadModThree_eq_dotProduct, Matrix.map_mul,
    Matrix.map_mul]
  change (φ.symm y) ⬝ᵥ (P₃ * S₃ * P₃ᵀ) *ᵥ (φ.symm y) = y ⬝ᵥ S₃ *ᵥ y
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec, hxy]

/-- `seifertModThreeGaussSum` is multiplicative on block-diagonal matrices. -/
theorem seifertModThreeGaussSum_fromBlocks_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S₁ : Matrix ι ι ℤ) (S₂ : Matrix κ κ ℤ) :
    seifertModThreeGaussSum (Matrix.fromBlocks S₁ 0 0 S₂) =
      seifertModThreeGaussSum S₁ * seifertModThreeGaussSum S₂ := by
  classical
  rw [seifertModThreeGaussSum_eq_quad, seifertModThreeGaussSum_eq_quad,
    seifertModThreeGaussSum_eq_quad]
  let φ : (ι → ZMod 3) × (κ → ZMod 3) ≃ (ι ⊕ κ → ZMod 3) :=
    { toFun := fun p ↦ Sum.elim p.1 p.2
      invFun := fun x ↦ (fun i ↦ x (.inl i), fun j ↦ x (.inr j))
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun x ↦ by ext (i | j) <;> rfl }
  rw [← Equiv.sum_comp φ, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [show φ (x₁, x₂) = Sum.elim x₁ x₂ from rfl,
    show quadModThree (Matrix.fromBlocks S₁ 0 0 S₂) (Sum.elim x₁ x₂) =
      quadModThree S₁ x₁ + quadModThree S₂ x₂ by
      simp only [quadModThree, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Int.cast_zero, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add], zeta3_pow_val_add]

/-- On the `1 × 1` zero matrix, `seifertModThreeGaussSum` equals `3`. -/
theorem seifertModThreeGaussSum_zero_unit :
    seifertModThreeGaussSum (0 : Matrix Unit Unit ℤ) = 3 := by
  classical
  rw [seifertModThreeGaussSum_eq_quad]; simp [quadModThree]

private theorem quadModThree_enlargeColumn_add_transpose {ι : Type*} [Fintype ι]
    (V : Matrix ι ι ℤ) (ξ : ι → ℤ) (x₀ : ι → ZMod 3) (a b : ZMod 3) :
    quadModThree (TauCeti.KnotTheory.enlargeColumn V ξ +
        (TauCeti.KnotTheory.enlargeColumn V ξ)ᵀ) (Sum.elim x₀ ![a, b]) =
      quadModThree (V + Vᵀ) x₀ + 2 * a * (∑ i : ι, (ξ i : ZMod 3) * x₀ i) + 2 * a * b := by
  simp only [quadModThree, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply, Matrix.transpose_apply,
    TauCeti.KnotTheory.enlargeColumn_apply_inl_inl, TauCeti.KnotTheory.enlargeColumn_apply_inr_inl,
    TauCeti.KnotTheory.enlargeColumn_apply_inl_inr_zero,
    TauCeti.KnotTheory.enlargeColumn_apply_inl_inr_one,
    TauCeti.KnotTheory.enlargeColumn_apply_inr_zero_inr_zero,
    TauCeti.KnotTheory.enlargeColumn_apply_inr_zero_inr_one,
    TauCeti.KnotTheory.enlargeColumn_apply_inr_one_inr_zero,
    TauCeti.KnotTheory.enlargeColumn_apply_inr_one_inr_one, add_zero, zero_add, Int.cast_zero,
    Int.cast_one, Int.cast_add, mul_zero, zero_mul, Finset.sum_const_zero]
  simp_rw [Finset.sum_add_distrib]
  have hlin : ∑ i : ι, x₀ i * (ξ i : ZMod 3) * a + ∑ j : ι, a * (ξ j : ZMod 3) * x₀ j =
      2 * a * (∑ i : ι, (ξ i : ZMod 3) * x₀ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linear_combination hlin

private theorem sum_enlarge_aux (q₀ L : ZMod 3) :
    (∑ a : ZMod 3, ∑ b : ZMod 3, zeta3 ^ (q₀ + 2 * a * L + 2 * a * b).val) =
      3 * zeta3 ^ q₀.val := by
  rw [sum_zmod3 (fun a : ZMod 3 ↦ ∑ b : ZMod 3, zeta3 ^ (q₀ + 2 * a * L + 2 * a * b).val),
    show (∑ _b : ZMod 3, zeta3 ^ (q₀ + 2 * (0 : ZMod 3) * L + 2 * (0 : ZMod 3) * _b).val) =
      3 * zeta3 ^ q₀.val by simp [Finset.sum_const, ZMod.card],
    sum_zeta3_add_mul (q₀ + 2 * (1 : ZMod 3) * L) (2 * 1) (by decide),
    sum_zeta3_add_mul (q₀ + 2 * (2 : ZMod 3) * L) (2 * 2) (by decide), add_zero, add_zero]

/-- Column enlargement multiplies `seifertModThreeGaussSum (V + Vᵀ)` by `3`. -/
theorem seifertModThreeGaussSum_enlargeColumn_add_transpose {ι : Type*} [Fintype ι]
    (V : Matrix ι ι ℤ) (ξ : ι → ℤ) :
    seifertModThreeGaussSum
        (TauCeti.KnotTheory.enlargeColumn V ξ + (TauCeti.KnotTheory.enlargeColumn V ξ)ᵀ) =
      3 * seifertModThreeGaussSum (V + Vᵀ) := by
  classical
  rw [seifertModThreeGaussSum_eq_quad, seifertModThreeGaussSum_eq_quad, Finset.mul_sum]
  let φ : (ι → ZMod 3) × ZMod 3 × ZMod 3 ≃ (ι ⊕ Fin 2 → ZMod 3) :=
    { toFun := fun p ↦ Sum.elim p.1 ![p.2.1, p.2.2]
      invFun := fun x ↦ (fun i ↦ x (.inl i), x (.inr 0), x (.inr 1))
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun x ↦ by ext (i | j) <;> [rfl; fin_cases j <;> rfl] }
  rw [← Equiv.sum_comp φ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_; rw [Fintype.sum_prod_type]
  have hterm (a b : ZMod 3) := quadModThree_enlargeColumn_add_transpose V ξ x₀ a b
  change (∑ a : ZMod 3, ∑ b : ZMod 3, zeta3 ^ (quadModThree _ (Sum.elim x₀ ![a, b])).val) = _
  simp only [hterm]; exact sum_enlarge_aux _ _

/-- Row enlargement multiplies `seifertModThreeGaussSum (V + Vᵀ)` by `3`. -/
theorem seifertModThreeGaussSum_enlargeRow_add_transpose {ι : Type*} [Fintype ι]
    (V : Matrix ι ι ℤ) (η : ι → ℤ) :
    seifertModThreeGaussSum
        (TauCeti.KnotTheory.enlargeRow V η + (TauCeti.KnotTheory.enlargeRow V η)ᵀ) =
      3 * seifertModThreeGaussSum (V + Vᵀ) := by
  rw [TauCeti.KnotTheory.enlargeRow_def, Matrix.transpose_transpose, add_comm]
  simpa only [Matrix.transpose_transpose, add_comm] using
    seifertModThreeGaussSum_enlargeColumn_add_transpose Vᵀ η

private theorem quadModThree_add_sub {ι : Type*} [Fintype ι] (S : Matrix ι ι ℤ) (hS : Sᵀ = S)
    (y z : ι → ZMod 3) : quadModThree S (y + z) - quadModThree S y =
      quadModThree S z + 2 * (y ⬝ᵥ (S.map (Int.castRingHom (ZMod 3))) *ᵥ z) := by
  have hsym (a b : ι) : (S b a : ZMod 3) = (S a b : ZMod 3) := by
    simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix ι ι ℤ ↦ (M a b : ZMod 3)) hS
  have hcross : ∑ a : ι, ∑ b : ι, z a * (S a b : ZMod 3) * y b =
      ∑ a : ι, ∑ b : ι, y a * (S a b : ZMod 3) * z b :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
      rw [hsym a b]; ring)
  have hdot : y ⬝ᵥ (S.map (Int.castRingHom (ZMod 3))) *ᵥ z =
      ∑ a : ι, ∑ b : ι, y a * (S a b : ZMod 3) * z b := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [quadModThree, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  rw [hcross, hdot]; ring

/-- Polarization norm-squared formula for `seifertModThreeGaussSum S` when `S` is symmetric. -/
theorem seifertModThreeGaussSum_norm_sq {ι : Type*} [Fintype ι] (S : Matrix ι ι ℤ) (hS : Sᵀ = S) :
    ‖seifertModThreeGaussSum S‖ ^ 2 =
      (3 : ℝ) ^ (Fintype.card ι + Module.finrank (ZMod 3)
        (LinearMap.ker (S.map (Int.castRingHom (ZMod 3))).mulVecLin)) := by
  classical
  set S₃ := S.map (Int.castRingHom (ZMod 3))
  -- Step 1: Expand `‖G_3(S)‖^2 = G_3(S) * conj G_3(S)` and polarize along `x = y + z`.
  have hnorm : (‖seifertModThreeGaussSum S‖ ^ 2 : ℂ) =
      seifertModThreeGaussSum S * starRingEnd ℂ (seifertModThreeGaussSum S) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hprod : seifertModThreeGaussSum S * starRingEnd ℂ (seifertModThreeGaussSum S) =
      ∑ z : ι → ZMod 3, ∑ y : ι → ZMod 3,
        zeta3 ^ (quadModThree S z + 2 * (y ⬝ᵥ S₃ *ᵥ z)).val := by
    rw [seifertModThreeGaussSum_eq_quad, map_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans Finset.sum_comm
    rw [← Equiv.sum_comp (Equiv.addLeft y)]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← zeta3_pow_val_sub, Equiv.coe_addLeft, quadModThree_add_sub S hS y z]
  -- Step 2: Evaluate the inner linear character sum over `y`, killing `z ∉ ker S₃`.
  have hinner (z : ι → ZMod 3) :
      (∑ y : ι → ZMod 3, zeta3 ^ (quadModThree S z + 2 * (y ⬝ᵥ S₃ *ᵥ z)).val) =
        if S₃ *ᵥ z = 0 then (3 : ℂ) ^ Fintype.card ι else 0 := by
    by_cases hz : S₃ *ᵥ z = 0
    · have hqz : quadModThree S z = 0 := by rw [quadModThree_eq_dotProduct, hz, dotProduct_zero]
      simp [hz, hqz]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]
      obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ι, (S₃ *ᵥ z) a₀ ≠ 0 := not_forall.1 fun h ↦ hz (funext h)
      let sumz : ℂ := ∑ y : ι → ZMod 3, zeta3 ^ (quadModThree S z + 2 * (y ⬝ᵥ S₃ *ᵥ z)).val
      have hreidx : sumz = zeta3 ^ (2 * (S₃ *ᵥ z) a₀).val * sumz := by
        dsimp only [sumz]; conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (Pi.single a₀ 1))]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hdotδ : (y + Pi.single a₀ 1) ⬝ᵥ S₃ *ᵥ z = y ⬝ᵥ S₃ *ᵥ z + (S₃ *ᵥ z) a₀ := by
          simp [add_dotProduct]
        rw [Equiv.coe_addRight, hdotδ, mul_add, ← add_assoc, zeta3_pow_val_add, mul_comm]
      have hne1 : 1 - zeta3 ^ (2 * (S₃ *ᵥ z) a₀).val ≠ 0 := by
        intro h0; have him0 := congrArg Complex.im (sub_eq_zero.mp h0).symm
        rcases (by decide : ∀ c : ZMod 3, c ≠ 0 → c = 1 ∨ c = 2) _ ha₀ with hc | hc <;>
          rw [hc] at him0
        · rw [show (2 * (1 : ZMod 3)).val = 2 by decide, show zeta3 ^ 2 = -1 - zeta3 by
            linear_combination one_add_zeta3_add_zeta3_sq, zeta3_eq] at him0; simp at him0
        · rw [show (2 * (2 : ZMod 3)).val = 1 by decide, pow_one, zeta3_eq] at him0; simp at him0
      exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, ← hreidx, sub_self])).resolve_left hne1
  -- Step 3: Count `ker S₃` via `Module.card_eq_pow_finrank` and project to `ℝ`.
  have hsum : seifertModThreeGaussSum S * starRingEnd ℂ (seifertModThreeGaussSum S) =
      ((Fintype.card (LinearMap.ker S₃.mulVecLin) : ℕ) : ℂ) * (3 : ℂ) ^ Fintype.card ι := by
    rw [hprod]; simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 2; rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun z ↦ by simp [LinearMap.mem_ker])
  have hker : Fintype.card (LinearMap.ker S₃.mulVecLin) =
      3 ^ Module.finrank (ZMod 3) (LinearMap.ker S₃.mulVecLin) := by
    simpa [ZMod.card] using
      Module.card_eq_pow_finrank (K := ZMod 3) (V := LinearMap.ker S₃.mulVecLin)
  have hreal := congrArg Complex.re (hnorm.trans (by rw [hsum, hker]))
  simp only [Nat.cast_pow, Nat.cast_ofNat, ← pow_add] at hreal; rw [add_comm] at hreal
  norm_cast at hreal ⊢

/-! ### Section 3: Exact Lickorish--Millett Gauss-Sum Evaluation -/

private def unusedLevelCount {n : ℕ} (w : BraidWord (n + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ ¬∃ x ∈ w, x.1 = i).card

private noncomputable def modThreeEvalWord {n : ℕ} (w : BraidWord (n + 1)) : ℂ :=
  (-Real.sqrt 3 : ℂ) ^ ((unusedLevelCount w : ℤ) - (w.seifertLoops.card : ℤ)) *
    seifertModThreeGaussSum (w.seifertMatrix + w.seifertMatrixᵀ)

private theorem neg_sqrt_three_ne_zero : (-Real.sqrt 3 : ℂ) ≠ 0 :=
  fun h0 ↦ by simpa using congrArg Complex.re h0

private theorem modThreeEval_mul_three (e : ℤ) (g : ℂ) :
    (-Real.sqrt 3 : ℂ) ^ (e + (-2 : ℤ)) * (3 * g) = (-Real.sqrt 3 : ℂ) ^ e * g := by
  have hsq : (-Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast (by rw [neg_sq]; exact real_sqrt3_sq : (-Real.sqrt 3 : ℝ) ^ 2 = 3)
  have h2 : (-Real.sqrt 3 : ℂ) ^ (-2 : ℤ) * 3 = 1 := by
    rw [zpow_neg, zpow_ofNat, hsq, inv_mul_cancel₀ (by norm_num)]
  rw [zpow_add₀ neg_sqrt_three_ne_zero]; linear_combination ((-Real.sqrt 3 : ℂ) ^ e * g) * h2

private theorem neg_sqrt_three_zpow_neg_one_mul_factor :
    (-Real.sqrt 3 : ℂ) ^ (-1 : ℤ) * (-Complex.I * Real.sqrt 3) = Complex.I := by
  have hnz : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num) : (0 : ℝ) < Real.sqrt 3).ne'
  rw [zpow_neg_one]; field_simp [hnz]

private theorem unusedLevelCount_eq_of_iff {n : ℕ} {w w' : BraidWord (n + 1)}
    (h : ∀ i : Fin n, (∃ x ∈ w, x.1 = i) ↔ (∃ x ∈ w', x.1 = i)) :
    unusedLevelCount w = unusedLevelCount w' := by
  simp only [unusedLevelCount]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ,
    true_and, h i]

private theorem unusedLevelCount_insert_single {n : ℕ} (w w' : BraidWord (n + 1)) (i : Fin n)
    (hi : ¬∃ x ∈ w, x.1 = i) (hi' : ∃ x ∈ w', x.1 = i)
    (hother : ∀ l : Fin n, l ≠ i → ((∃ x ∈ w, x.1 = l) ↔ (∃ x ∈ w', x.1 = l))) :
    unusedLevelCount w = unusedLevelCount w' + 1 := by
  classical
  unfold unusedLevelCount
  set s := Finset.univ.filter fun l : Fin n ↦ ¬∃ x ∈ w', x.1 = l
  rw [show (Finset.univ.filter fun l : Fin n ↦ ¬∃ x ∈ w, x.1 = l) = insert i s by
      ext l; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hli : l = i
      · subst hli; simp only [true_or, iff_true]; exact hi
      · simp only [hli, false_or, not_iff_not]; exact hother l hli,
    Finset.card_insert_of_notMem (by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not]; exact hi')]

private theorem modThreeEvalWord_submatrix_congr {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (V : Matrix ι ι ℤ) (W : Matrix κ κ ℤ) (e : ι ≃ κ) (P : Matrix κ κ ℤ)
    (hP : IsUnit P.det) (h : V = (P * W * Pᵀ).submatrix e e) :
    seifertModThreeGaussSum (V + Vᵀ) = seifertModThreeGaussSum (W + Wᵀ) := by
  rw [show V + Vᵀ = (P * (W + Wᵀ) * Pᵀ).submatrix e e by
      rw [h]; ext a b; simp [Matrix.add_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        Matrix.mul_apply, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc],
    seifertModThreeGaussSum_submatrix, seifertModThreeGaussSum_congr _ P hP]

private theorem modThreeEvalWord_congr_submatrix_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (V : Matrix ι ι ℤ) (W : Matrix κ κ ℤ) (e : κ ≃ ι) (P : Matrix κ κ ℤ)
    (hP : IsUnit P.det) (h : P * V.submatrix e e * Pᵀ = W) :
    seifertModThreeGaussSum (V + Vᵀ) = seifertModThreeGaussSum (W + Wᵀ) := by
  rw [← seifertModThreeGaussSum_submatrix (V + Vᵀ) e]
  change seifertModThreeGaussSum (V.submatrix e e + (V.submatrix e e)ᵀ) = _
  rw [← seifertModThreeGaussSum_congr _ P hP,
    show P * (V.submatrix e e + (V.submatrix e e)ᵀ) * Pᵀ = W + Wᵀ by
      rw [← h]; simp [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]]

private theorem modThreeEvalWord_artinStep {n : ℕ} {w w' : BraidWord (n + 1)}
    (h : BraidWord.ArtinStep w w') : modThreeEvalWord w = modThreeEvalWord w' := by
  have hun := unusedLevelCount_eq_of_iff (w := w) (w' := w') fun _ ↦ by
    cases h <;> simp only [List.mem_append, List.mem_cons] <;> grind only
  obtain ⟨ι, P, hP, hmat⟩ := BraidWord.exists_seifertMatrix_of_artinStep h
  have hcard : w'.seifertLoops.card = w.seifertLoops.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr ι
  simp only [modThreeEvalWord, hun, hcard,
    modThreeEvalWord_submatrix_congr w'.seifertMatrix w.seifertMatrix ι P hP hmat]

private theorem modThreeEvalWord_insert {n : ℕ} (u v : BraidWord (n + 1)) (i : Fin (n + 1 - 1))
    (ε : ℤˣ) : modThreeEvalWord (u ++ (i, ε) :: (i, -ε) :: v) = modThreeEvalWord (u ++ v) := by
  by_cases h : ∃ x ∈ u ++ v, x.1 = i
  -- Step 1: Level `i` already occurs in `u ++ v`; reduce to row/column enlargement.
  · have hun := unusedLevelCount_eq_of_iff (w := u ++ (i, ε) :: (i, -ε) :: v) (w' := u ++ v)
      fun _ ↦ by obtain ⟨_, hy, _⟩ := h; simp only [List.mem_append, List.mem_cons] at hy ⊢; grind
    have hcard : (u ++ (i, ε) :: (i, -ε) :: v).seifertLoops.card =
        (u ++ v).seifertLoops.card + 2 := by
      simpa only [Fintype.card_coe] using BraidWord.card_seifertLoops_insert u v i ε h
    have hgs : seifertModThreeGaussSum ((u ++ (i, ε) :: (i, -ε) :: v).seifertMatrix +
          (u ++ (i, ε) :: (i, -ε) :: v).seifertMatrixᵀ) =
        3 * seifertModThreeGaussSum ((u ++ v).seifertMatrix + (u ++ v).seifertMatrixᵀ) := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · obtain ⟨ι, P, _, hP, hPV⟩ := BraidWord.exists_seifertMatrix_insert_congr_enlargeRow u v i h
        rw [modThreeEvalWord_congr_submatrix_left _ _ ι P hP hPV,
          seifertModThreeGaussSum_enlargeRow_add_transpose]
      · obtain ⟨ι, P, _, hP, hPV⟩ :=
          BraidWord.exists_seifertMatrix_insert_congr_enlargeColumn u v i h
        rw [show -(-1 : ℤˣ) = 1 by decide, modThreeEvalWord_congr_submatrix_left _ _ ι P hP hPV,
          seifertModThreeGaussSum_enlargeColumn_add_transpose]
    rw [modThreeEvalWord, modThreeEvalWord, hun, hcard, hgs, show (unusedLevelCount (u ++ v) : ℤ) -
        ((u ++ v).seifertLoops.card + 2 : ℕ) = ((unusedLevelCount (u ++ v) : ℤ) -
        ((u ++ v).seifertLoops.card : ℤ)) + (-2) by push_cast; ring, modThreeEval_mul_three]
  -- Step 2: Level `i` is absent from `u ++ v`; split off an isolated `1 × 1` zero block.
  · have hun : unusedLevelCount (u ++ v) = unusedLevelCount (u ++ (i, ε) :: (i, -ε) :: v) + 1 :=
      unusedLevelCount_insert_single (u ++ v) (u ++ (i, ε) :: (i, -ε) :: v) i h
        ⟨(i, ε), by simp, rfl⟩ fun _ _ ↦ by simp only [List.mem_append, List.mem_cons]; grind
    obtain ⟨ι, hι⟩ := BraidWord.exists_seifertMatrix_insert_eq_fromBlocks u v i ε h
    have hcard : (u ++ (i, ε) :: (i, -ε) :: v).seifertLoops.card =
        (u ++ v).seifertLoops.card + 1 := by
      simpa only [Fintype.card_sum, Fintype.card_unit, Fintype.card_coe] using
        (Fintype.card_congr ι).symm
    have hadd : ((u ++ (i, ε) :: (i, -ε) :: v).seifertMatrix +
        (u ++ (i, ε) :: (i, -ε) :: v).seifertMatrixᵀ).submatrix ι ι =
        Matrix.fromBlocks ((u ++ v).seifertMatrix + (u ++ v).seifertMatrixᵀ) 0 0 0 := by
      change (u ++ (i, ε) :: (i, -ε) :: v).seifertMatrix.submatrix ι ι +
        ((u ++ (i, ε) :: (i, -ε) :: v).seifertMatrix.submatrix ι ι)ᵀ = _
      rw [hι]; ext (a | _) (b | _) <;> simp
    have hgs : seifertModThreeGaussSum ((u ++ (i, ε) :: (i, -ε) :: v).seifertMatrix +
          (u ++ (i, ε) :: (i, -ε) :: v).seifertMatrixᵀ) =
        3 * seifertModThreeGaussSum ((u ++ v).seifertMatrix + (u ++ v).seifertMatrixᵀ) := by
      rw [← seifertModThreeGaussSum_submatrix _ ι, hadd, seifertModThreeGaussSum_fromBlocks_zero,
        seifertModThreeGaussSum_zero_unit, mul_comm]
    rw [modThreeEvalWord, modThreeEvalWord, hcard, hgs, show (unusedLevelCount
        (u ++ (i, ε) :: (i, -ε) :: v) : ℤ) - ((u ++ v).seifertLoops.card + 1 : ℕ) =
        ((unusedLevelCount (u ++ v) : ℤ) - ((u ++ v).seifertLoops.card : ℤ)) + (-2) by omega,
      modThreeEval_mul_three]

private theorem modThreeEvalWord_freeCancelStep {n : ℕ} {w w' : BraidWord (n + 1)}
    (h : BraidWord.FreeCancelStep w w') : modThreeEvalWord w = modThreeEvalWord w' := by
  cases h <;> rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append]
  · exact (modThreeEvalWord_insert _ _ _ _).symm
  · exact modThreeEvalWord_insert _ _ _ _

private theorem modThreeEvalWord_eq_of_toBraid_eq {n : ℕ} {w w' : BraidWord (n + 1)}
    (h : w.toBraid = w'.toBraid) : modThreeEvalWord w = modThreeEvalWord w' :=
  (BraidWord.toBraid_eq_iff_wordEquiv.mp h).induction modThreeEvalWord_artinStep
    modThreeEvalWord_freeCancelStep (fun _ ↦ rfl) (fun _ ih ↦ ih.symm) fun _ _ h₁ h₂ ↦ h₁.trans h₂

private theorem modThreeEvalWord_append_singleton {n : ℕ} (x : Fin (n + 1 - 1) × ℤˣ)
    (v : BraidWord (n + 1)) : modThreeEvalWord (v ++ [x]) = modThreeEvalWord (x :: v) := by
  have hun := unusedLevelCount_eq_of_iff (w := v ++ [x]) (w' := x :: v) fun _ ↦ by simp [or_comm]
  obtain ⟨ι, P, hP, hmat⟩ := BraidWord.exists_seifertMatrix_append_singleton x v
  have hcard : (v ++ [x]).seifertLoops.card = (BraidWord.seifertLoops (n := n + 1) (x :: v)).card :=
    by simpa only [Fintype.card_coe] using Fintype.card_congr ι
  simp only [modThreeEvalWord, hun, hcard, modThreeEvalWord_submatrix_congr (v ++ [x]).seifertMatrix
    (BraidWord.seifertMatrix (n := n + 1) (x :: v)) ι P hP hmat]

private theorem modThreeEvalWord_rotate {n : ℕ} (w : BraidWord (n + 1)) (k : ℕ) :
    modThreeEvalWord (w.rotate k) = modThreeEvalWord w :=
  List.apply_rotate_of_append_singleton modThreeEvalWord modThreeEvalWord_append_singleton w k

private theorem modThreeEvalWord_stabilize {n : ℕ} (w : BraidWord (n + 1)) (ε : ℤˣ) :
    modThreeEvalWord (w.stabilize ε) = modThreeEvalWord w := by
  have hun : unusedLevelCount (w.stabilize ε) = unusedLevelCount w := by
    let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
    rw [unusedLevelCount, unusedLevelCount, ← Finset.card_map emb]; congr 1; ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk, BraidWord.stabilize_def, List.mem_append, List.mem_singleton,
      BraidWord.strandIncl_def, List.mem_map]
    constructor
    · intro hi
      have hne : i ≠ Fin.last n := fun hlast ↦ hi ⟨(Fin.last n, ε), Or.inr rfl, hlast.symm⟩
      refine ⟨⟨i.1, Fin.val_lt_last hne⟩, fun ⟨x, hx, hx1⟩ ↦ hi ⟨(x.1.castSucc, x.2),
        Or.inl ⟨x, hx, rfl⟩, Fin.ext (by simp [hx1])⟩, Fin.ext rfl⟩
    · rintro ⟨j, hj, rfl⟩ ⟨x, (⟨y, hy, rfl⟩ | rfl), hx1⟩
      · exact hj ⟨y, hy, Fin.castSucc_injective _ hx1⟩
      · exact Fin.castSucc_ne_last j hx1.symm
  obtain ⟨ι, hmat⟩ := BraidWord.exists_seifertMatrix_stabilize w ε
  have hcard : (w.stabilize ε).seifertLoops.card = w.seifertLoops.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr ι
  simp only [modThreeEvalWord, hun, hcard, modThreeEvalWord_submatrix_congr
    (w.stabilize ε).seifertMatrix w.seifertMatrix ι 1 (by simp [Matrix.det_one])
      (by simpa using hmat)]

private theorem modThreeEvalWord_strandIncl {n : ℕ} (w : BraidWord (n + 1)) :
    modThreeEvalWord w.strandIncl = (-Real.sqrt 3 : ℂ) * modThreeEvalWord w := by
  have hlev (k : ℕ) : w.strandIncl.levelAt k = w.levelAt k := by
    rw [BraidWord.levelAt_def, BraidWord.levelAt_def, BraidWord.strandIncl_def,
      List.getElem?_map]; cases w[k]? <;> rfl
  have hsgn (k : ℕ) : w.strandIncl.signAt k = w.signAt k := by
    rw [BraidWord.signAt_def, BraidWord.signAt_def, BraidWord.strandIncl_def,
      List.getElem?_map]; cases w[k]? <;> rfl
  let ι : w.strandIncl.seifertLoops ≃ w.seifertLoops := Equiv.subtypeEquivRight fun p ↦ by
    simp only [BraidWord.mem_seifertLoops, BraidWord.isSeifertLoop_iff,
      BraidWord.length_strandIncl, hlev]
  have hmat : w.strandIncl.seifertMatrix = w.seifertMatrix.submatrix ι ι := by
    ext a b; simp only [Matrix.submatrix_apply, BraidWord.seifertMatrix_apply, hlev, hsgn, ι,
      Equiv.subtypeEquivRight_apply_coe, Subtype.ext_iff]
  have hcard : w.strandIncl.seifertLoops.card = w.seifertLoops.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr ι
  have hun : unusedLevelCount w.strandIncl = unusedLevelCount w + 1 := by
    let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
    rw [unusedLevelCount, unusedLevelCount, ← Finset.card_map emb]
    rw [← Finset.card_insert_of_notMem (show Fin.last n ∉
        (Finset.univ.filter fun j : Fin n ↦ ¬∃ x ∈ w, x.1 = j).map emb by
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, not_exists, not_and]
        exact fun j _ ↦ Fin.castSucc_ne_last j)]
    congr 1; ext i
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      emb, Function.Embedding.coeFn_mk, BraidWord.strandIncl_def, List.mem_map]
    constructor
    · intro hi; by_cases hlast : i = Fin.last n
      · exact Or.inl hlast
      · exact Or.inr ⟨⟨i.1, Fin.val_lt_last hlast⟩, fun ⟨x, hx, hx1⟩ ↦
          hi ⟨_, ⟨x, hx, rfl⟩, Fin.ext (by simp [hx1])⟩, Fin.ext rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩) ⟨_, ⟨x, hx, rfl⟩, hx1⟩
      · exact Fin.castSucc_ne_last _ hx1
      · exact hj ⟨x, hx, Fin.castSucc_injective _ hx1⟩
  simp only [modThreeEvalWord, hun, hcard, modThreeEvalWord_submatrix_congr
    w.strandIncl.seifertMatrix w.seifertMatrix ι 1 (by simp [Matrix.det_one]) (by simpa using hmat),
    show ((unusedLevelCount w + 1 : ℕ) : ℤ) - (w.seifertLoops.card : ℤ) =
      1 + ((unusedLevelCount w : ℤ) - (w.seifertLoops.card : ℤ)) by push_cast; ring,
    zpow_add₀ neg_sqrt_three_ne_zero, zpow_one, mul_assoc]

/-! #### Skein Calculation for Appended Letters -/

private theorem isSeifertLoop_append_singleton_cases {n : ℕ} {v : BraidWord (n + 1)}
    {i : Fin (n + 1 - 1)} {t : ℕ} (ht : t < v.length) (htl : v.levelAt t = some (i : ℕ))
    (htg : ∀ k, t < k → v.levelAt k ≠ some (i : ℕ)) {ε : ℤˣ} {c : ℕ × ℕ}
    (hc : (v ++ [(i, ε)]).IsSeifertLoop c) : c.2 < v.length ∨ c = (t, v.length) := by
  obtain ⟨h12, h2, hl, hb⟩ := (BraidWord.isSeifertLoop_iff _).1 hc
  simp only [List.length_append, List.length_singleton] at h2
  rcases Nat.lt_or_ge c.2 v.length with h | h
  · exact Or.inl h
  · right; have h2' : c.2 = v.length := by omega
    have h1 : c.1 < v.length := h2' ▸ h12
    rw [h2', BraidWord.levelAt_append_singleton_length,
      BraidWord.levelAt_append_singleton_of_lt v _ h1] at hl
    exact Prod.ext (le_antisymm (not_lt.1 fun hlt ↦ htg _ hlt hl.symm)
      (not_lt.1 fun hlt ↦ hb t (h2' ▸ ht) hlt (by
        rw [BraidWord.levelAt_append_singleton_of_lt v _ ht,
          BraidWord.levelAt_append_singleton_of_lt v _ h1, htl, ← hl]))) h2'

private def appendSingletonLoopsEquiv {n : ℕ} {v : BraidWord (n + 1)} {i : Fin (n + 1 - 1)}
    {t : ℕ} (ht : t < v.length) (htl : v.levelAt t = some (i : ℕ))
    (htg : ∀ k, t < k → v.levelAt k ≠ some (i : ℕ)) (ε : ℤˣ) :
    v.seifertLoops ⊕ Unit ≃ (v ++ [(i, ε)]).seifertLoops where
  toFun
    | .inl c => have hc := (BraidWord.mem_seifertLoops _).1 c.2
      ⟨c.1, (BraidWord.mem_seifertLoops _).2
        ((BraidWord.isSeifertLoop_append_singleton_iff v _ hc.snd_lt_length).2 hc)⟩
    | .inr () => ⟨(t, v.length), (BraidWord.mem_seifertLoops _).2 <|
        (BraidWord.isSeifertLoop_iff _).2 ⟨ht, by simp, by simp only
          [BraidWord.levelAt_append_singleton_length,
            BraidWord.levelAt_append_singleton_of_lt v _ ht, htl], fun k hk hk' ↦ by
          simp only at hk hk'
          rw [BraidWord.levelAt_append_singleton_of_lt v _ hk,
            BraidWord.levelAt_append_singleton_of_lt v _ ht, htl]; exact htg k hk'⟩⟩
  invFun d := if hd : d.1.2 < v.length then .inl ⟨d.1, (BraidWord.mem_seifertLoops _).2
      ((BraidWord.isSeifertLoop_append_singleton_iff v _ hd).1
        ((BraidWord.mem_seifertLoops _).1 d.2))⟩ else .inr ()
  left_inv | .inl c => by simp [((BraidWord.mem_seifertLoops _).1 c.2).snd_lt_length]
           | .inr () => by simp
  right_inv d := by
    by_cases hd : d.1.2 < v.length
    · simp only [hd, ↓reduceDIte, Subtype.coe_eta]
    · simp only [hd, ↓reduceDIte]
      exact Subtype.ext ((isSeifertLoop_append_singleton_cases ht htl htg
        ((BraidWord.mem_seifertLoops _).1 d.2)).resolve_left hd).symm

private theorem seifertMatrix_append_singleton_inl {n : ℕ} {v : BraidWord (n + 1)}
    {i : Fin (n + 1 - 1)} {t : ℕ} (ht : t < v.length) (htl : v.levelAt t = some (i : ℕ))
    (htg : ∀ k, t < k → v.levelAt k ≠ some (i : ℕ)) (ε : ℤˣ) (c d : v.seifertLoops) :
    (v ++ [(i, ε)]).seifertMatrix (appendSingletonLoopsEquiv ht htl htg ε (.inl c))
        (appendSingletonLoopsEquiv ht htl htg ε (.inl d)) = v.seifertMatrix c d := by
  have hc := (BraidWord.mem_seifertLoops _).1 c.2; have hd := (BraidWord.mem_seifertLoops _).1 d.2
  simp only [BraidWord.seifertMatrix_apply, Subtype.ext_iff, appendSingletonLoopsEquiv,
    Equiv.coe_fn_mk, BraidWord.levelAt_append_singleton_of_lt v _ hc.fst_lt_length,
    BraidWord.levelAt_append_singleton_of_lt v _ hd.fst_lt_length,
    BraidWord.signAt_append_singleton_of_lt v _ hc.fst_lt_length,
    BraidWord.signAt_append_singleton_of_lt v _ hc.snd_lt_length]

private theorem seifertMatrix_append_singleton_one_eq_neg_one_add {n : ℕ} {v : BraidWord (n + 1)}
    {i : Fin (n + 1 - 1)} {t : ℕ} (ht : t < v.length) (htl : v.levelAt t = some (i : ℕ))
    (htg : ∀ k, t < k → v.levelAt k ≠ some (i : ℕ)) :
    (v ++ [(i, 1)]).seifertMatrix.submatrix
        (appendSingletonLoopsEquiv ht htl htg 1) (appendSingletonLoopsEquiv ht htl htg 1) =
      (v ++ [(i, -1)]).seifertMatrix.submatrix (appendSingletonLoopsEquiv ht htl htg (-1))
          (appendSingletonLoopsEquiv ht htl htg (-1)) +
        Matrix.diagonal (Pi.single (Sum.inr ()) (-1)) := by
  ext x y; rcases x with c | ⟨⟩ <;> rcases y with d | ⟨⟩
  · rw [Matrix.add_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
      seifertMatrix_append_singleton_inl, seifertMatrix_append_singleton_inl, Matrix.diagonal_apply]
    split_ifs with hcd <;> simp_all
  · have hc := (BraidWord.mem_seifertLoops _).1 c.2
    simp [Matrix.submatrix_apply, appendSingletonLoopsEquiv, BraidWord.seifertMatrix_apply,
      show c.1 ≠ (t, v.length) from fun h ↦ hc.snd_lt_length.ne (congrArg Prod.snd h),
      BraidWord.levelAt_append_singleton_of_lt v _ hc.fst_lt_length, hc.fst_lt_length.ne.symm,
      BraidWord.levelAt_append_singleton_of_lt v _ ht,
      BraidWord.signAt_append_singleton_of_lt v _ hc.snd_lt_length]
  · have hd := (BraidWord.mem_seifertLoops _).1 d.2
    simp [Matrix.submatrix_apply, appendSingletonLoopsEquiv, BraidWord.seifertMatrix_apply,
      show (t, v.length) ≠ d.1 from fun h ↦ hd.snd_lt_length.ne (congrArg Prod.snd h).symm,
      BraidWord.levelAt_append_singleton_of_lt v _ hd.fst_lt_length, hd.fst_lt_length.ne.symm,
      BraidWord.levelAt_append_singleton_of_lt v _ ht,
      BraidWord.signAt_append_singleton_of_lt v _ ht]
  · simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply, ite_true,
      Pi.single_eq_same, appendSingletonLoopsEquiv, Equiv.coe_fn_mk,
      BraidWord.seifertMatrix_apply_self, BraidWord.signAt_append_singleton_of_lt v _ ht,
      BraidWord.signAt_append_singleton_length, Units.val_one, Units.val_neg]
    rcases BraidWord.signAt_eq_one_or_eq_neg_one v ht with hs | hs <;> simp [hs]

private theorem gaussSum_add_diagonal_single_combination {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (S₀ : Matrix ι₀ ι₀ ℤ) (Sminus : Matrix (ι₀ ⊕ Unit) (ι₀ ⊕ Unit) ℤ)
    (hblock : ∀ c d : ι₀, Sminus (.inl c) (.inl d) = S₀ c d) :
    ((unitZeta12⁻¹ ^ 2 : ℂˣ) : ℂ) *
        seifertModThreeGaussSum (Sminus + Matrix.diagonal (Pi.single (.inr ()) (-2))) -
      ((unitZeta12 ^ 2 : ℂˣ) : ℂ) * seifertModThreeGaussSum Sminus =
    (-Complex.I * Real.sqrt 3) * seifertModThreeGaussSum S₀ := by
  set Splus := Sminus + Matrix.diagonal (Pi.single (.inr ()) (-2))
  let φ : (ι₀ → ZMod 3) × ZMod 3 ≃ (ι₀ ⊕ Unit → ZMod 3) :=
    { toFun := fun p ↦ Sum.elim p.1 fun _ ↦ p.2
      invFun := fun x ↦ (fun c ↦ x (.inl c), x (.inr ()))
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun x ↦ by ext (c | ⟨⟩) <;> rfl }
  rw [seifertModThreeGaussSum_eq_quad, seifertModThreeGaussSum_eq_quad,
    seifertModThreeGaussSum_eq_quad]
  simp_rw [← Equiv.sum_comp φ, Fintype.sum_prod_type]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  have hq (b : ZMod 3) :
      quadModThree Splus (φ (x₀, b)) = quadModThree Sminus (φ (x₀, b)) + b * (-2 : ZMod 3) * b := by
    simp only [quadModThree, Splus, Matrix.add_apply, Matrix.diagonal_apply, Int.cast_add, mul_add,
      add_mul, Finset.sum_add_distrib]
    congr 1; simp_rw [Fintype.sum_sum_type, Fintype.sum_unique]; simp [φ]
  rw [sum_zmod3 (fun b : ZMod 3 ↦ zeta3 ^ (quadModThree Splus (φ (x₀, b))).val),
    sum_zmod3 (fun b : ZMod 3 ↦ zeta3 ^ (quadModThree Sminus (φ (x₀, b))).val), hq 0, hq 1, hq 2,
    zero_mul, zero_mul, add_zero, show quadModThree Sminus (φ (x₀, 0)) = quadModThree S₀ x₀ by
      simp only [φ, Equiv.coe_fn_mk, quadModThree, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hblock],
    show (1 : ZMod 3) * (-2) * 1 = 1 by decide, show (2 : ZMod 3) * (-2) * 2 = 1 by decide,
    zeta3_pow_val_add, zeta3_pow_val_add, show (1 : ZMod 3).val = 1 by decide, pow_one]
  linear_combination (zeta3 ^ (quadModThree Sminus (φ (x₀, 1))).val +
      zeta3 ^ (quadModThree Sminus (φ (x₀, 2))).val) * unitZeta12_inv_sq_mul_zeta3_sub_sq +
    zeta3 ^ (quadModThree S₀ x₀).val * unitZeta12_inv_sq_sub_sq

private theorem modThreeEvalWord_skein_of_exists {n : ℕ} (v : BraidWord (n + 1))
    (i : Fin (n + 1 - 1)) (hi : ∃ x ∈ v, x.1 = i) :
    ((unitZeta12⁻¹ ^ 2 : ℂˣ) : ℂ) * modThreeEvalWord (v ++ [(i, 1)]) -
      ((unitZeta12 ^ 2 : ℂˣ) : ℂ) * modThreeEvalWord (v ++ [(i, -1)]) =
    Complex.I * modThreeEvalWord v := by
  -- Step 1: Identify unused level counts and Seifert loop embeddings at the last occurrence of `i`.
  have hun (ε : ℤˣ) := unusedLevelCount_eq_of_iff (w := v ++ [(i, ε)]) (w' := v) fun _ ↦ by
    obtain ⟨_, hy, _⟩ := hi; simp only [List.mem_append, List.mem_singleton]; grind
  obtain ⟨t, ht, htl, htg⟩ := BraidWord.exists_last_levelAt v
    (let ⟨x, hx, hxi⟩ := hi; ⟨x, hx, congrArg Fin.val hxi⟩)
  let e₁ := appendSingletonLoopsEquiv ht htl htg 1
  let em1 := appendSingletonLoopsEquiv ht htl htg (-1)
  have hcard (ε : ℤˣ) : (v ++ [(i, ε)]).seifertLoops.card = v.seifertLoops.card + 1 := by
    simpa only [Fintype.card_sum, Fintype.card_unit, Fintype.card_coe] using
      (Fintype.card_congr (appendSingletonLoopsEquiv ht htl htg ε)).symm
  -- Step 2: Compare the symmetrized Seifert matrices of `v ++ [(i, ±1)]` via a diagonal update.
  set S₀ := v.seifertMatrix + v.seifertMatrixᵀ
  set Vm := (v ++ [(i, -1)]).seifertMatrix.submatrix em1 em1
  set Sminus := Vm + Vmᵀ
  have hSminus : seifertModThreeGaussSum ((v ++ [(i, -1)]).seifertMatrix +
      (v ++ [(i, -1)]).seifertMatrixᵀ) = seifertModThreeGaussSum Sminus := by
    rw [← seifertModThreeGaussSum_submatrix _ em1]; rfl
  have hSplus : seifertModThreeGaussSum ((v ++ [(i, 1)]).seifertMatrix +
      (v ++ [(i, 1)]).seifertMatrixᵀ) =
      seifertModThreeGaussSum (Sminus + Matrix.diagonal (Pi.single (.inr ()) (-2))) := by
    have h1 : ((v ++ [(i, 1)]).seifertMatrix + (v ++ [(i, 1)]).seifertMatrixᵀ).submatrix e₁ e₁ =
        (v ++ [(i, 1)]).seifertMatrix.submatrix e₁ e₁ +
          ((v ++ [(i, 1)]).seifertMatrix.submatrix e₁ e₁)ᵀ := rfl
    rw [← seifertModThreeGaussSum_submatrix _ e₁, h1,
      seifertMatrix_append_singleton_one_eq_neg_one_add ht htl htg, Matrix.transpose_add,
      add_add_add_comm, Matrix.diagonal_transpose]
    congr 2; ext a b; by_cases hab : a = b
    · subst hab; by_cases ha : a = Sum.inr () <;> simp [ha]
    · simp [hab]
  -- Step 3: Combine the mod-3 Gauss-sum skein identity with the common `(-√3)` exponent shift.
  have hgs := gaussSum_add_diagonal_single_combination S₀ Sminus fun c d ↦ by
    simp only [Sminus, S₀, Vm, em1, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, seifertMatrix_append_singleton_inl]
  have hexp (ε : ℤˣ) : (unusedLevelCount (v ++ [(i, ε)]) : ℤ) -
      ((v ++ [(i, ε)]).seifertLoops.card : ℤ) =
      ((unusedLevelCount v : ℤ) - (v.seifertLoops.card : ℤ)) + (-1) := by
    rw [hun, hcard]; push_cast; ring
  simp only [modThreeEvalWord, hexp, zpow_add₀ neg_sqrt_three_ne_zero, hSplus, hSminus]
  linear_combination (-Real.sqrt 3 : ℂ) ^ ((unusedLevelCount v : ℤ) -
        (v.seifertLoops.card : ℤ)) * (-Real.sqrt 3 : ℂ) ^ (-1 : ℤ) * hgs +
      (-Real.sqrt 3 : ℂ) ^ ((unusedLevelCount v : ℤ) - (v.seifertLoops.card : ℤ)) *
        seifertModThreeGaussSum S₀ * neg_sqrt_three_zpow_neg_one_mul_factor

private theorem modThreeEvalWord_append_singleton_of_not_exists {n : ℕ} (v : BraidWord (n + 1))
    (i : Fin (n + 1 - 1)) (ε : ℤˣ) (hi : ¬∃ x ∈ v, x.1 = i) :
    modThreeEvalWord (v ++ [(i, ε)]) = (-Real.sqrt 3 : ℂ) ^ (-1 : ℤ) * modThreeEvalWord v := by
  have hno (p : ℕ × ℕ) : (v ++ [(i, ε)]).IsSeifertLoop p ↔ v.IsSeifertLoop p := by
    by_cases hp : p.2 < v.length
    · exact BraidWord.isSeifertLoop_append_singleton_iff v _ hp
    · refine iff_of_false (fun hloop ↦ ?_) (fun hloop ↦ hp hloop.snd_lt_length)
      have hlen := hloop.snd_lt_length
      simp only [List.length_append, List.length_singleton] at hlen
      have hp2 : p.2 = v.length := by omega
      have hp1 : p.1 < v.length := hp2 ▸ hloop.fst_lt_snd
      have hl := (BraidWord.isSeifertLoop_iff _).1 hloop |>.2.2.1
      rw [hp2, BraidWord.levelAt_append_singleton_length, BraidWord.levelAt_append_singleton_of_lt
        v _ hp1, BraidWord.levelAt_of_lt v hp1, Option.some_inj] at hl
      exact hi ⟨v[p.1], List.getElem_mem hp1, Fin.ext hl.symm⟩
  let ι : (v ++ [(i, ε)]).seifertLoops ≃ v.seifertLoops :=
    Equiv.subtypeEquivRight fun p ↦ by simp only [BraidWord.mem_seifertLoops, hno p]
  have hmat : (v ++ [(i, ε)]).seifertMatrix = v.seifertMatrix.submatrix ι ι := by
    ext a b; have ha := (hno a.1).mp ((BraidWord.mem_seifertLoops _).1 a.2)
    have hb := (hno b.1).mp ((BraidWord.mem_seifertLoops _).1 b.2)
    simp only [Matrix.submatrix_apply, BraidWord.seifertMatrix_apply, ι,
      Equiv.subtypeEquivRight_apply_coe, Subtype.ext_iff,
      BraidWord.levelAt_append_singleton_of_lt v _ ha.fst_lt_length,
      BraidWord.levelAt_append_singleton_of_lt v _ hb.fst_lt_length,
      BraidWord.signAt_append_singleton_of_lt v _ ha.fst_lt_length,
      BraidWord.signAt_append_singleton_of_lt v _ ha.snd_lt_length]
  have hexp : (unusedLevelCount (v ++ [(i, ε)]) : ℤ) -
      ((v ++ [(i, ε)]).seifertLoops.card : ℤ) =
      (-1 : ℤ) + ((unusedLevelCount v : ℤ) - (v.seifertLoops.card : ℤ)) := by
    have hun := unusedLevelCount_insert_single v (v ++ [(i, ε)]) i hi ⟨(i, ε), by simp, rfl⟩
      fun _ _ ↦ by simp only [List.mem_append, List.mem_singleton]; grind
    have hcard : (v ++ [(i, ε)]).seifertLoops.card = v.seifertLoops.card := by
      simpa only [Fintype.card_coe] using Fintype.card_congr ι
    omega
  rw [modThreeEvalWord, modThreeEvalWord, hexp, modThreeEvalWord_submatrix_congr
    (v ++ [(i, ε)]).seifertMatrix v.seifertMatrix ι 1 (by simp [Matrix.det_one])
    (by simpa using hmat), zpow_add₀ neg_sqrt_three_ne_zero, mul_assoc]

private theorem modThreeEvalWord_skein {n : ℕ} (v : BraidWord (n + 1)) (i : Fin (n + 1 - 1)) :
    ((unitZeta12⁻¹ ^ 2 : ℂˣ) : ℂ) * modThreeEvalWord (v ++ [(i, 1)]) -
      ((unitZeta12 ^ 2 : ℂˣ) : ℂ) * modThreeEvalWord (v ++ [(i, -1)]) =
    Complex.I * modThreeEvalWord v := by
  by_cases hi : ∃ x ∈ v, x.1 = i
  · exact modThreeEvalWord_skein_of_exists v i hi
  · rw [modThreeEvalWord_append_singleton_of_not_exists v i 1 hi,
      modThreeEvalWord_append_singleton_of_not_exists v i (-1) hi]
    linear_combination (-Real.sqrt 3 : ℂ) ^ (-1 : ℤ) * modThreeEvalWord v *
        unitZeta12_inv_sq_sub_sq + modThreeEvalWord v * neg_sqrt_three_zpow_neg_one_mul_factor

private noncomputable def modThreeEval (β : MarkovBraid) : ℂ :=
  MarkovBraid.liftWord modThreeEvalWord β

private theorem modThreeEval_eq_of_toBraid_eq {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) :
    modThreeEval β = modThreeEvalWord w :=
  MarkovBraid.liftWord_eq_of_toBraid_eq modThreeEvalWord modThreeEvalWord_eq_of_toBraid_eq hw

private theorem modThreeEval_eq_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    modThreeEval β = modThreeEval γ :=
  MarkovEquiv.liftWord_eq modThreeEvalWord modThreeEvalWord_eq_of_toBraid_eq
    modThreeEvalWord_rotate modThreeEvalWord_stabilize h

/-- Exact Lickorish--Millett Gauss-sum evaluation of `braidJones β` at `unitZeta12 = exp (π i / 6)`
in terms of any braid word `w` representing `β.braid`. -/
theorem eval₂_unitZeta12_braidJones_eq_gaussSum {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) :
    eval₂ (Int.castRingHom ℂ) unitZeta12 (braidJones β) =
      (-Real.sqrt 3 : ℂ) ^
        (((Finset.univ.filter fun i : Fin β.predStrands ↦ ¬∃ x ∈ w, x.1 = i).card : ℤ) -
          (w.seifertLoops.card : ℤ)) *
        seifertModThreeGaussSum (w.seifertMatrix + w.seifertMatrixᵀ) := by
  -- Step 1: Identify both invariants globally via skein uniqueness on `MarkovBraid`.
  have heq : (fun γ ↦ eval₂ (Int.castRingHom ℂ) unitZeta12 (braidJones γ)) = modThreeEval :=
    MarkovBraid.eq_of_skein (M := ℂ) (unitZeta12⁻¹ ^ 2) Complex.I (-Real.sqrt 3 : ℂ)
      (F := fun γ ↦ eval₂ (Int.castRingHom ℂ) unitZeta12 (braidJones γ)) (G := modThreeEval)
      (fun _ _ h ↦ congrArg _ (braidJones_eq_of_markovEquiv h))
      (fun _ _ h ↦ modThreeEval_eq_of_markovEquiv h)
      (fun _ c i ↦ by
        have h := eval₂_braidJones_skein (R := ℂ) unitZeta12 c i
        rw [val_unitZeta12_sub_inv] at h; simpa only [smul_eq_mul] using h)
      (fun n c i ↦ by
        obtain ⟨v, rfl⟩ := BraidWord.toBraid_surjective c; let i' : Fin (n + 1 - 1) := i
        have hp : BraidWord.toBraid (n := n + 1) ((i', 1) :: v) =
            BraidGroup.sigma (n := n + 1) i * v.toBraid := by rw [BraidWord.toBraid_cons]; simp [i']
        have hm : BraidWord.toBraid (n := n + 1) ((i', -1) :: v) =
            (BraidGroup.sigma (n := n + 1) i)⁻¹ * v.toBraid := by
          rw [BraidWord.toBraid_cons]; simp [i']
        rw [modThreeEval_eq_of_toBraid_eq hp, modThreeEval_eq_of_toBraid_eq hm,
          modThreeEval_eq_of_toBraid_eq (β := ⟨n, v.toBraid⟩) rfl,
          ← modThreeEvalWord_append_singleton (i', 1) v,
          ← modThreeEvalWord_append_singleton (i', -1) v]
        simpa only [smul_eq_mul, congrArg Units.val (by group : (unitZeta12⁻¹ ^ 2)⁻¹ =
          unitZeta12 ^ 2)] using modThreeEvalWord_skein v i')
      (fun _ b ↦ by
        rw [braidJones_strandIncl, map_mul, map_neg, map_add, eval₂_T, eval₂_T, zpow_one,
          zpow_neg_one, val_unitZeta12_add_inv]; simp [smul_eq_mul])
      (fun _ b ↦ by
        obtain ⟨v, rfl⟩ := BraidWord.toBraid_surjective b
        rw [modThreeEval_eq_of_toBraid_eq (β := ⟨_ + 1, _⟩) (BraidWord.toBraid_strandIncl v),
          modThreeEval_eq_of_toBraid_eq (β := ⟨_, v.toBraid⟩) rfl, modThreeEvalWord_strandIncl,
          smul_eq_mul])
      (by
        have hcard : (BraidWord.seifertLoops (n := 1) []).card = 0 := by
          simpa using Fintype.card_eq_zero (α := (BraidWord.seifertLoops (n := 1) []))
        rw [braidJones_one_zero, map_one,
          modThreeEval_eq_of_toBraid_eq (w := ([] : BraidWord 1)) BraidWord.toBraid_nil,
          modThreeEvalWord, show unusedLevelCount ([] : BraidWord 1) = 0 by simp [unusedLevelCount],
          hcard, seifertModThreeGaussSum_of_isEmpty]; simp)
  -- Step 2: Evaluate `modThreeEval β` on the chosen representative word `w`.
  exact (congrFun heq β).trans (modThreeEval_eq_of_toBraid_eq hw)

/-- Simplified Gauss-sum evaluation at `unitZeta12` when every Artin level appears in `w`. -/
theorem eval₂_unitZeta12_braidJones_eq_gaussSum_of_forall {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid)
    (hall : ∀ i : Fin β.predStrands, ∃ x ∈ w, x.1 = i) :
    eval₂ (Int.castRingHom ℂ) unitZeta12 (braidJones β) =
      (-Real.sqrt 3 : ℂ) ^ (-(w.seifertLoops.card : ℤ)) *
        seifertModThreeGaussSum (w.seifertMatrix + w.seifertMatrixᵀ) := by
  have hun : (Finset.univ.filter fun i : Fin β.predStrands ↦ ¬∃ x ∈ w, x.1 = i).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ hno ↦ hno (hall i))
  have h := eval₂_unitZeta12_braidJones_eq_gaussSum hw; rwa [hun, Nat.cast_zero, zero_sub] at h

/-! ### Section 4: First Mod-3 Homology Rank and Headline Evaluation Theorem -/

/-- First mod-3 homology rank of the double branched cover computed from a braid word `w`. -/
noncomputable def wordFirstHomologyModThreeRank {n : ℕ} (w : BraidWord (n + 1)) : ℕ :=
  unusedLevelCount w + Module.finrank (ZMod 3) (LinearMap.ker
    ((w.seifertMatrix + w.seifertMatrixᵀ).map (Int.castRingHom (ZMod 3))).mulVecLin)

/-- Expanded formula for `wordFirstHomologyModThreeRank`. -/
theorem wordFirstHomologyModThreeRank_eq {n : ℕ} (w : BraidWord (n + 1)) :
    wordFirstHomologyModThreeRank w =
      (Finset.univ.filter fun i : Fin n ↦ ¬∃ x ∈ w, x.1 = i).card + Module.finrank (ZMod 3)
        (LinearMap.ker ((w.seifertMatrix + w.seifertMatrixᵀ).map
          (Int.castRingHom (ZMod 3))).mulVecLin) := by
  unfold wordFirstHomologyModThreeRank unusedLevelCount; rfl

/-- When all Artin generator levels appear in `w`, `wordFirstHomologyModThreeRank w` equals
the mod-`3` nullity of `w.seifertMatrix + w.seifertMatrixᵀ`. -/
theorem wordFirstHomologyModThreeRank_eq_of_forall {n : ℕ} (w : BraidWord (n + 1))
    (hw : ∀ i : Fin n, ∃ x ∈ w, x.1 = i) :
    wordFirstHomologyModThreeRank w = Module.finrank (ZMod 3) (LinearMap.ker
      ((w.seifertMatrix + w.seifertMatrixᵀ).map (Int.castRingHom (ZMod 3))).mulVecLin) := by
  rw [wordFirstHomologyModThreeRank_eq, Finset.card_eq_zero.mpr
    (Finset.filter_eq_empty_iff.mpr fun i _ hno ↦ hno (hw i)), zero_add]

/-- Squared modulus `‖V_{w}(unitZeta12)‖ ^ 2 = 3 ^ wordFirstHomologyModThreeRank w`. -/
theorem norm_eval₂_unitZeta12_braidJones_sq_eq_wordRank {n : ℕ} (w : BraidWord (n + 1)) :
    ‖eval₂ (Int.castRingHom ℂ) unitZeta12 (braidJones ⟨n, w.toBraid⟩)‖ ^ 2 =
      (3 : ℝ) ^ wordFirstHomologyModThreeRank w := by
  rw [eval₂_unitZeta12_braidJones_eq_gaussSum (β := ⟨n, w.toBraid⟩) rfl, norm_mul, mul_pow,
    norm_zpow, norm_neg, Complex.norm_of_nonneg (Real.sqrt_nonneg 3)]
  let d : ℤ := ((Finset.univ.filter fun i : Fin n ↦ ¬∃ x ∈ w, x.1 = i).card : ℤ) -
    (w.seifertLoops.card : ℤ)
  have hpow3 : (Real.sqrt 3 ^ d) ^ 2 = (3 : ℝ) ^ d := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, real_sqrt3_sq]
  have hsym : (w.seifertMatrix + w.seifertMatrixᵀ)ᵀ = w.seifertMatrix + w.seifertMatrixᵀ := by
    ext a b; simp [Matrix.add_apply, Matrix.transpose_apply]; ring
  change ((Real.sqrt 3 ^ d) ^ 2) * _ = _
  rw [hpow3, seifertModThreeGaussSum_norm_sq _ hsym, Fintype.card_coe, ← zpow_natCast (3 : ℝ),
    ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), ← zpow_natCast (3 : ℝ)]
  congr 1; rw [wordFirstHomologyModThreeRank_eq]; dsimp only [d]; push_cast; ring

/-- `wordFirstHomologyModThreeRank` depends only on the braid represented by `w`. -/
theorem wordFirstHomologyModThreeRank_eq_of_toBraid_eq {n : ℕ} {w w' : BraidWord (n + 1)}
    (h : w.toBraid = w'.toBraid) :
    wordFirstHomologyModThreeRank w = wordFirstHomologyModThreeRank w' := by
  apply (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3)).injective; dsimp only
  rw [← norm_eval₂_unitZeta12_braidJones_sq_eq_wordRank w,
    ← norm_eval₂_unitZeta12_braidJones_sq_eq_wordRank w', h]

/-- First mod-3 homology rank of the double branched cover of a Markov braid closure. -/
noncomputable def braidFirstHomologyModThreeRank (β : MarkovBraid) : ℕ :=
  MarkovBraid.liftWord wordFirstHomologyModThreeRank β

/-- Defining lift formula for `braidFirstHomologyModThreeRank`. -/
theorem braidFirstHomologyModThreeRank_def (β : MarkovBraid) :
    braidFirstHomologyModThreeRank β = MarkovBraid.liftWord wordFirstHomologyModThreeRank β := by
  unfold braidFirstHomologyModThreeRank; rfl

/-- `braidFirstHomologyModThreeRank β` equals `wordFirstHomologyModThreeRank w` for any
representative braid word `w`. -/
theorem braidFirstHomologyModThreeRank_eq_of_toBraid_eq {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) :
    braidFirstHomologyModThreeRank β = wordFirstHomologyModThreeRank w :=
  MarkovBraid.liftWord_eq_of_toBraid_eq wordFirstHomologyModThreeRank
    wordFirstHomologyModThreeRank_eq_of_toBraid_eq hw

/-- Evaluation of `braidFirstHomologyModThreeRank` on `⟨n, w.toBraid⟩`. -/
@[simp]
theorem braidFirstHomologyModThreeRank_mk {n : ℕ} (w : BraidWord (n + 1)) :
    braidFirstHomologyModThreeRank ⟨n, w.toBraid⟩ = wordFirstHomologyModThreeRank w :=
  braidFirstHomologyModThreeRank_eq_of_toBraid_eq rfl

/-- When all Artin generator levels appear in a representative `w` of `β`,
`braidFirstHomologyModThreeRank β` equals the mod-`3` nullity of
`w.seifertMatrix + w.seifertMatrixᵀ`. -/
theorem braidFirstHomologyModThreeRank_eq_finrank_of_forall {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid)
    (hall : ∀ i : Fin β.predStrands, ∃ x ∈ w, x.1 = i) :
    braidFirstHomologyModThreeRank β = Module.finrank (ZMod 3) (LinearMap.ker
      ((w.seifertMatrix + w.seifertMatrixᵀ).map (Int.castRingHom (ZMod 3))).mulVecLin) :=
  (braidFirstHomologyModThreeRank_eq_of_toBraid_eq hw).trans
    (wordFirstHomologyModThreeRank_eq_of_forall w hall)

/-- `braidFirstHomologyModThreeRank` is invariant under Markov equivalence. -/
theorem braidFirstHomologyModThreeRank_eq_of_markovEquiv {β γ : MarkovBraid}
    (h : MarkovEquiv β γ) :
    braidFirstHomologyModThreeRank β = braidFirstHomologyModThreeRank γ := by
  obtain ⟨w, hw⟩ := BraidWord.toBraid_surjective β.braid
  obtain ⟨w', hw'⟩ := BraidWord.toBraid_surjective γ.braid
  apply (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3)).injective; dsimp only
  rw [braidFirstHomologyModThreeRank_eq_of_toBraid_eq hw,
    braidFirstHomologyModThreeRank_eq_of_toBraid_eq hw', ←
    norm_eval₂_unitZeta12_braidJones_sq_eq_wordRank w, ←
    norm_eval₂_unitZeta12_braidJones_sq_eq_wordRank w']
  rcases β with ⟨_, _⟩; rcases γ with ⟨_, _⟩; dsimp only at hw hw'
  rw [hw, hw', braidJones_eq_of_markovEquiv h]

/-- Squared modulus identity `‖V_β(unitZeta12)‖ ^ 2 = 3 ^ braidFirstHomologyModThreeRank β`. -/
theorem norm_eval₂_unitZeta12_braidJones_sq (β : MarkovBraid) :
    ‖eval₂ (Int.castRingHom ℂ) unitZeta12 (braidJones β)‖ ^ 2 =
      (3 : ℝ) ^ braidFirstHomologyModThreeRank β := by
  obtain ⟨w, hw⟩ := BraidWord.toBraid_surjective β.braid
  rw [braidFirstHomologyModThreeRank_eq_of_toBraid_eq hw, ←
    norm_eval₂_unitZeta12_braidJones_sq_eq_wordRank w]
  rcases β with ⟨_, _⟩; dsimp only at hw; rw [hw]

/-- Modulus identity `‖V_β(unitZeta12)‖ = (√3) ^ braidFirstHomologyModThreeRank β`. -/
theorem norm_eval₂_unitZeta12_braidJones (β : MarkovBraid) :
    ‖eval₂ (Int.castRingHom ℂ) unitZeta12 (braidJones β)‖ =
      Real.sqrt 3 ^ braidFirstHomologyModThreeRank β := by
  have hsq := norm_eval₂_unitZeta12_braidJones_sq β
  rw [← real_sqrt3_sq, ← pow_mul, mul_comm 2, pow_mul] at hsq
  have := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 3) _)] at this

/-- **Lickorish--Millett evaluation at `exp (pi * I / 6)` and first mod-3 homology rank**:
for every closed Markov braid `β`, `|V_β(unitZeta12)| = (sqrt 3) ^ rk` and
`|V_β(unitZeta12)|^2 = 3 ^ rk`, where `rk = braidFirstHomologyModThreeRank β` is the first
`ℤ/3ℤ`-homology rank of the double branched cover of `S^3` branched along `β`. -/
theorem jonesEval_cubeSixthRoot_firstHomologyRank (β : MarkovBraid) :
    ‖eval₂ (Int.castRingHom ℂ) unitZeta12 (braidJones β)‖ =
      Real.sqrt 3 ^ braidFirstHomologyModThreeRank β ∧
    ‖eval₂ (Int.castRingHom ℂ) unitZeta12 (braidJones β)‖ ^ 2 =
      (3 : ℝ) ^ braidFirstHomologyModThreeRank β ∧
    (∀ w : BraidWord (β.predStrands + 1), w.toBraid = β.braid →
      eval₂ (Int.castRingHom ℂ) unitZeta12 (braidJones β) =
        (-Real.sqrt 3 : ℂ) ^
          (((Finset.univ.filter fun i : Fin β.predStrands ↦ ¬∃ x ∈ w, x.1 = i).card : ℤ) -
            (w.seifertLoops.card : ℤ)) *
          seifertModThreeGaussSum (w.seifertMatrix + w.seifertMatrixᵀ)) :=
  ⟨norm_eval₂_unitZeta12_braidJones β, norm_eval₂_unitZeta12_braidJones_sq β,
    fun _ hw ↦ eval₂_unitZeta12_braidJones_eq_gaussSum hw⟩

/-! ### Section 5: Concrete Examples -/

private theorem val_unitZeta12_pow_six : ((unitZeta12 ^ 6 : ℂˣ) : ℂ) = -1 := by
  have h3 : ((unitZeta12 ^ 3 : ℂˣ) : ℂ) = Complex.I := by
    rw [Units.val_pow_eq_pow_val, val_unitZeta12_exp, ← Complex.exp_nat_mul, show (3 : ℕ) *
        (Real.pi * Complex.I / 6) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  rw [Units.val_pow_eq_pow_val, show (6 : ℕ) = 3 * 2 by rfl, pow_mul, ← Units.val_pow_eq_pow_val,
    h3, Complex.I_sq]

private theorem rank_eq_of_norm_sq {β : MarkovBraid} {k : ℕ}
    (h : ‖eval₂ (Int.castRingHom ℂ) unitZeta12 (braidJones β)‖ ^ 2 = (3 : ℝ) ^ k) :
    braidFirstHomologyModThreeRank β = k := by
  apply (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3)).injective
  dsimp only; rw [← norm_eval₂_unitZeta12_braidJones_sq β, h]

private theorem eval₂_unitZeta12_trefoil : eval₂ (Int.castRingHom ℂ) unitZeta12
    (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩) = Complex.I * Real.sqrt 3 := by
  rw [braidJones_trefoil, map_sub, map_add, eval₂_T, eval₂_T, eval₂_T, zpow_ofNat, zpow_ofNat,
    zpow_ofNat, show (unitZeta12 ^ 8 : ℂˣ) = unitZeta12 ^ 6 * unitZeta12 ^ 2 by group,
    Units.val_mul, val_unitZeta12_pow_six, val_unitZeta12_sq]; ring

/-- The right-handed trefoil `⟨1, σ₀³⟩` has first mod-3 homology rank `1` and `|V(ζ₁₂)| = √3`. -/
theorem braidFirstHomologyModThreeRank_trefoil :
    braidFirstHomologyModThreeRank ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩ = 1 :=
  rank_eq_of_norm_sq (by rw [eval₂_unitZeta12_trefoil, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_of_nonneg (Real.sqrt_nonneg 3), real_sqrt3_sq, pow_one])

/-- Modulus `‖V(ζ₁₂)‖ = √3` for the right-handed trefoil `⟨1, σ₀³⟩`. -/
theorem norm_eval₂_unitZeta12_braidJones_trefoil : ‖eval₂ (Int.castRingHom ℂ) unitZeta12
    (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩)‖ = Real.sqrt 3 := by
  rw [norm_eval₂_unitZeta12_braidJones, braidFirstHomologyModThreeRank_trefoil, pow_one]

private theorem eval₂_unitZeta12_hopfLink : eval₂ (Int.castRingHom ℂ) unitZeta12
    (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 2⟩) = -Complex.I := by
  have h5 : ((unitZeta12 ^ (5 : ℤ) : ℂˣ) : ℂ) = -((unitZeta12⁻¹ : ℂˣ) : ℂ) := by
    apply mul_left_cancel₀ unitZeta12.ne_zero
    rw [mul_neg, Units.mul_inv, ← Units.val_mul, zpow_ofNat,
      show unitZeta12 * unitZeta12 ^ 5 = unitZeta12 ^ 6 by group, val_unitZeta12_pow_six]
  rw [braidJones_hopfLink, map_neg, map_add, eval₂_T, eval₂_T, zpow_one, h5,
    val_unitZeta12, val_unitZeta12_inv]; ring

/-- The positive Hopf link `⟨1, σ₀²⟩` has first mod-3 homology rank `0` and `|V(ζ₁₂)| = 1`. -/
theorem braidFirstHomologyModThreeRank_hopfLink :
    braidFirstHomologyModThreeRank ⟨1, BraidGroup.sigma (n := 2) 0 ^ 2⟩ = 0 :=
  rank_eq_of_norm_sq
    (by rw [eval₂_unitZeta12_hopfLink, norm_neg, Complex.norm_I, one_pow, pow_zero])

/-- Modulus `‖V(ζ₁₂)‖ = 1` for the positive Hopf link `⟨1, σ₀²⟩`. -/
theorem norm_eval₂_unitZeta12_braidJones_hopfLink : ‖eval₂ (Int.castRingHom ℂ) unitZeta12
    (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 2⟩)‖ = 1 := by
  rw [norm_eval₂_unitZeta12_braidJones, braidFirstHomologyModThreeRank_hopfLink, pow_zero]

/-- The two-component unlink `⟨1, 1⟩` has first mod-3 homology rank `1` and `|V(ζ₁₂)| = √3`. -/
theorem braidFirstHomologyModThreeRank_unlink_two :
    braidFirstHomologyModThreeRank ⟨1, (1 : BraidGroup 2)⟩ = 1 := by
  have h10 : braidJones ⟨1, (1 : BraidGroup 2)⟩ = -(T 1 + T (-1)) := by
    simpa using braidJones_strandIncl (1 : BraidGroup 1)
  exact rank_eq_of_norm_sq (by rw [h10, map_neg, map_add, eval₂_T, eval₂_T, zpow_one, zpow_neg_one,
    val_unitZeta12_add_inv, norm_neg, Complex.norm_of_nonneg (Real.sqrt_nonneg 3),
    real_sqrt3_sq, pow_one])

/-- Modulus `‖V(ζ₁₂)‖ = √3` for the two-component unlink `⟨1, 1⟩`. -/
theorem norm_eval₂_unitZeta12_braidJones_unlink_two :
    ‖eval₂ (Int.castRingHom ℂ) unitZeta12 (braidJones ⟨1, (1 : BraidGroup 2)⟩)‖ = Real.sqrt 3 := by
  rw [norm_eval₂_unitZeta12_braidJones, braidFirstHomologyModThreeRank_unlink_two, pow_one]

private theorem eval₂_unitZeta12_sigma_pow_succ (k : ℕ) :
    eval₂ (Int.castRingHom ℂ) unitZeta12 (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ (k + 2)⟩) =
      ((unitZeta12 ^ 2 : ℂˣ) : ℂ) * (((unitZeta12 ^ 2 : ℂˣ) : ℂ) *
          eval₂ (Int.castRingHom ℂ) unitZeta12 (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ k⟩) +
        Complex.I * eval₂ (Int.castRingHom ℂ) unitZeta12
          (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ (k + 1)⟩)) := by
  let s : BraidGroup 2 := BraidGroup.sigma 0
  have hsk := eval₂_braidJones_skein unitZeta12 (s ^ (k + 1)) 0
  rw [show s * s ^ (k + 1) = s ^ (k + 2) by group, show s⁻¹ * s ^ (k + 1) = s ^ k by group,
    val_unitZeta12_sub_inv, congrArg Units.val (by group : (unitZeta12⁻¹ ^ 2)⁻¹ = unitZeta12 ^ 2)]
    at hsk
  have hcancel : ((unitZeta12 ^ 2 : ℂˣ) : ℂ) * ((unitZeta12⁻¹ ^ 2 : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, show (unitZeta12 ^ 2 * unitZeta12⁻¹ ^ 2 : ℂˣ) = 1 by group, Units.val_one]
  linear_combination congrArg (((unitZeta12 ^ 2 : ℂˣ) : ℂ) * ·) hsk -
    eval₂ (Int.castRingHom ℂ) unitZeta12 (braidJones ⟨1, s ^ (k + 2)⟩) * hcancel

private theorem eval₂_unitZeta12_sigma_pow_four : eval₂ (Int.castRingHom ℂ) unitZeta12
    (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 4⟩) = -Complex.I := by
  rw [eval₂_unitZeta12_sigma_pow_succ 2, eval₂_unitZeta12_hopfLink, eval₂_unitZeta12_trefoil,
    val_unitZeta12_sq]
  linear_combination (Complex.I ^ 3 / 4) * complex_sqrt3_sq + (3 * Complex.I / 4) * Complex.I_sq

private theorem eval₂_unitZeta12_sigma_pow_five : eval₂ (Int.castRingHom ℂ) unitZeta12
    (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 5⟩) = -1 := by
  rw [eval₂_unitZeta12_sigma_pow_succ 3, eval₂_unitZeta12_trefoil,
    eval₂_unitZeta12_sigma_pow_four, val_unitZeta12_sq]
  linear_combination ((Complex.I ^ 3 * Real.sqrt 3 + 2 * Complex.I ^ 2) / 4) * complex_sqrt3_sq +
    ((Complex.I * Real.sqrt 3 + 4) / 4) * Complex.I_sq

/-- The `(2, 5)` torus knot `⟨1, σ₀⁵⟩` has first mod-3 homology rank `0` and `|V(ζ₁₂)| = 1`. -/
theorem braidFirstHomologyModThreeRank_torusTwoFive :
    braidFirstHomologyModThreeRank ⟨1, BraidGroup.sigma (n := 2) 0 ^ 5⟩ = 0 :=
  rank_eq_of_norm_sq
    (by rw [eval₂_unitZeta12_sigma_pow_five, norm_neg, norm_one, one_pow, pow_zero])

/-- Modulus `‖V(ζ₁₂)‖ = 1` for the `(2, 5)` torus knot `⟨1, σ₀⁵⟩`. -/
theorem norm_eval₂_unitZeta12_braidJones_torusTwoFive : ‖eval₂ (Int.castRingHom ℂ) unitZeta12
    (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 5⟩)‖ = 1 := by
  rw [norm_eval₂_unitZeta12_braidJones, braidFirstHomologyModThreeRank_torusTwoFive, pow_zero]

/-- The `(2, 6)` torus link `⟨1, σ₀⁶⟩` has first mod-3 homology rank `1` and `|V(ζ₁₂)| = √3`. -/
theorem braidFirstHomologyModThreeRank_torusTwoSix :
    braidFirstHomologyModThreeRank ⟨1, BraidGroup.sigma (n := 2) 0 ^ 6⟩ = 1 := by
  have h6 : eval₂ (Int.castRingHom ℂ) unitZeta12
      (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 6⟩) = Real.sqrt 3 := by
    rw [eval₂_unitZeta12_sigma_pow_succ 4, eval₂_unitZeta12_sigma_pow_four,
      eval₂_unitZeta12_sigma_pow_five, val_unitZeta12_sq]
    linear_combination -(Complex.I ^ 3 / 4) * complex_sqrt3_sq -
      ((3 * Complex.I + 4 * Real.sqrt 3) / 4) * Complex.I_sq
  exact rank_eq_of_norm_sq
    (by rw [h6, Complex.norm_of_nonneg (Real.sqrt_nonneg 3), real_sqrt3_sq, pow_one])

/-- Modulus `‖V(ζ₁₂)‖ = √3` for the `(2, 6)` torus link `⟨1, σ₀⁶⟩`. -/
theorem norm_eval₂_unitZeta12_braidJones_torusTwoSix : ‖eval₂ (Int.castRingHom ℂ) unitZeta12
    (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 6⟩)‖ = Real.sqrt 3 := by
  rw [norm_eval₂_unitZeta12_braidJones, braidFirstHomologyModThreeRank_torusTwoSix, pow_one]

end PaperLib.KnotTheory.JonesPolynomial
