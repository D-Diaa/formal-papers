/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Analytic Bias, Character Orthogonality, and Quadratic Forms over Finite Fields

Over an arbitrary finite field `F` of cardinality `q = Fintype.card F` and prime characteristic
`p = ringChar F`, this module develops the Fourier-analytic bias and equidistribution theory for
multivariate polynomials `P : MvPolynomial σ F` with respect to nontrivial complex additive
characters `ψ : AddChar F ℂ`, proved unconditionally under standard Lean axioms:

1. **Additive character orthogonality and finite-field vector duality**:
   orthogonality sums `sum_addChar_mul_eq_ite`, `expect_addChar_mul_eq_ite`,
   `indicator_eq_expect_addChar`, `expect_addChar_dotProduct_eq_ite`, and the additive
   isomorphism `dualAddCharEquiv : (σ → F) ≃+ AddChar (σ → F) ℂ`.
2. **Analytic bias, analytic rank, and equidistribution equivalence**:
   `polyBias ψ P`, `polyAnalyticRank ψ P`, `fiberProb P u`, `tupleFiberProb R v`,
   exact Fourier expansion `fiberProb_sub_inv_card_eq_sum_polyBias`, Plancherel identity
   `sum_norm_polyBias_sq_eq_card_mul_sum_fiberProb_sq`, and the quantitative equivalence between
   small bias on nonzero scalar multiples and uniform value equidistribution.
3. **Exact evaluation for bilinear forms and quadratic polynomials**:
   exact rank formula `polyBias_bilinearMvPoly_eq` (`q ^ (-A.rank)`) for bilinear forms across
   all characteristics, the symmetric polar matrix `quadPolarMatrix P`, and the exact evaluation
   `norm_polyBias_sq_of_totalDegree_le_two` (yielding `q ^ (-rank B_P / 2)` or `0` in every
   characteristic, including `p = 2`, and `q ^ (-rank B_P / 2)` unconditionally for homogeneous
   degree-`2` polynomials when `ringChar F ≠ 2`).

## Main definitions

* `PaperLib.Combinatorics.PolynomialRank.polyBias`: normalized character average
  `𝔼 x : σ → F, ψ (MvPolynomial.eval x P)`.
* `PaperLib.Combinatorics.PolynomialRank.polyAnalyticRank`: analytic rank
  `-Real.logb (Fintype.card F) ‖polyBias ψ P‖` (returning `0` at `polyBias ψ P = 0` via
  `Real.logb_zero`).
* `PaperLib.Combinatorics.PolynomialRank.fiberProb`,
  `PaperLib.Combinatorics.PolynomialRank.tupleFiberProb`: uniform fiber probabilities for single
  polynomials and finite tuples of polynomials.
* `PaperLib.Combinatorics.PolynomialRank.bilinearMvPoly`,
  `PaperLib.Combinatorics.PolynomialRank.quadPolarMatrix`: bilinear polynomial attached to a
  matrix and symmetric polar matrix of a quadratic polynomial.
* `PaperLib.Combinatorics.PolynomialRank.dualAddCharEquiv`: canonical isomorphism
  `(σ → F) ≃+ AddChar (σ → F) ℂ`.

## Main results

* `PaperLib.Combinatorics.PolynomialRank.sum_addChar_mul_eq_ite`,
  `PaperLib.Combinatorics.PolynomialRank.expect_addChar_mul_eq_ite`,
  `PaperLib.Combinatorics.PolynomialRank.indicator_eq_expect_addChar`,
  `PaperLib.Combinatorics.PolynomialRank.expect_addChar_dotProduct_eq_ite`.
* `PaperLib.Combinatorics.PolynomialRank.fiberProb_sub_inv_card_eq_sum_polyBias`,
  `PaperLib.Combinatorics.PolynomialRank.abs_fiberProb_sub_inv_card_le`,
  `PaperLib.Combinatorics.PolynomialRank.norm_polyBias_le_sum_abs_fiberProb_sub`,
  `PaperLib.Combinatorics.PolynomialRank.sum_norm_polyBias_sq_eq_card_mul_sum_fiberProb_sq`,
  `PaperLib.Combinatorics.PolynomialRank.tupleFiberProb_sub_inv_pow_le`.
* `PaperLib.Combinatorics.PolynomialRank.polyBias_bilinearMvPoly_eq`,
  `PaperLib.Combinatorics.PolynomialRank.norm_polyBias_bilinearMvPoly_eq`,
  `PaperLib.Combinatorics.PolynomialRank.norm_polyBias_sq_of_totalDegree_le_two`,
  `PaperLib.Combinatorics.PolynomialRank.norm_polyBias_of_totalDegree_le_two_ne_zero`,
  `PaperLib.Combinatorics.PolynomialRank.norm_polyBias_homogeneous_two_of_char_ne_two`.

## References

* B. Green and T. Tao, *The distribution of polynomials over finite fields, with applications to
  the Gowers norms*, Contributions to Discrete Mathematics 4(2) (2009), 1–36,
  doi:10.11575/cdm.v4i2.62086.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, Ch. 5–6,
  doi:10.1017/CBO9780511525926.
-/

public section

open MvPolynomial Finset
open scoped BigOperators Matrix

namespace PaperLib.Combinatorics.PolynomialRank

/-! ### 1. Character Orthogonality and Vector Duality on Finite Fields -/

section CharacterOrthogonality

private lemma ringChar_pos_of_field {F : Type*} [Field F] [Finite F] : 0 < ringChar F :=
  (CharP.char_is_prime F (ringChar F)).pos

private lemma addChar_conj_eq_neg {G : Type*} [AddGroup G] [Finite G]
    (ψ : AddChar G ℂ) (x : G) :
    starRingEnd ℂ (ψ x) = ψ (-x) := by
  have hunit : ψ x * starRingEnd ℂ (ψ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply, one_pow,
      Complex.ofReal_one]
  rw [AddChar.map_neg_eq_inv]
  exact eq_inv_of_mul_eq_one_right hunit

/-- For a nontrivial additive character `ψ : AddChar F ℂ` on a finite field `F` and any `a : F`,
`∑ x : F, ψ (a * x)` equals `|F|` if `a = 0` and `0` otherwise. -/
theorem sum_addChar_mul_eq_ite {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a : F) [Decidable (a = 0)] :
    (∑ x : F, ψ (a * x)) = if a = 0 then (Fintype.card F : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp
  · simp only [ha, ite_false]
    have hbij : Function.Bijective (fun x : F ↦ a * x) :=
      (Equiv.mulLeft₀ a ha).bijective
    rw [Fintype.sum_bijective (fun x : F ↦ a * x) hbij _ (fun y ↦ ψ y) (fun _ ↦ rfl)]
    have h0 : (∑ y : F, ψ y) = ∑ y : F, ψ y * star ((1 : AddChar F ℂ) y) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp
    rw [h0, AddChar.sum_mul_star_eq_ite ringChar_pos_of_field ψ 1]
    simp [hψ]

/-- Expectation form of `sum_addChar_mul_eq_ite`:
`𝔼 x : F, ψ (a * x)` equals `1` if `a = 0` and `0` otherwise. -/
theorem expect_addChar_mul_eq_ite {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a : F) [Decidable (a = 0)] :
    (𝔼 x : F, ψ (a * x)) = if a = 0 then (1 : ℂ) else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, sum_addChar_mul_eq_ite hψ]
  have hne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  split_ifs <;> simp [hne]

/-- Character-orthogonality indicator formula on a finite field `F`:
`if y = u then (1 : ℂ) else 0 = 𝔼 s : F, ψ (s * (y - u))`. -/
theorem indicator_eq_expect_addChar {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (y u : F) [Decidable (y = u)] :
    (if y = u then (1 : ℂ) else 0) = 𝔼 s : F, ψ (s * (y - u)) := by
  classical
  have h : (𝔼 s : F, ψ (s * (y - u))) = 𝔼 s : F, ψ ((y - u) * s) :=
    Finset.expect_congr rfl fun s _ ↦ by rw [mul_comm]
  rw [h, expect_addChar_mul_eq_ite hψ (y - u)]
  by_cases hyu : y = u
  · simp [hyu]
  · simp [hyu, sub_eq_zero]

private lemma addChar_map_sum {ι G : Type*} [AddCommMonoid G] (ψ : AddChar G ℂ)
    (s : Finset ι) (f : ι → G) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

private lemma expect_pi_prod {σ F : Type*} [Fintype σ] [DecidableEq σ] [Fintype F]
    (g : σ → F → ℂ) :
    (𝔼 x : σ → F, ∏ i : σ, g i (x i)) = ∏ i : σ, 𝔼 t : F, g i t := by
  simp_rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, ← Fintype.prod_sum (fun i t ↦ g i t)]
  push_cast
  rw [inv_pow]

/-- Expectation orthogonality of dot-product characters on `σ → F`:
`𝔼 x : σ → F, ψ (ξ ⬝ᵥ x)` equals `1` if `ξ = 0` and `0` otherwise. -/
theorem expect_addChar_dotProduct_eq_ite {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (ξ : σ → F) [Decidable (ξ = 0)] :
    (𝔼 x : σ → F, ψ (ξ ⬝ᵥ x)) = if ξ = 0 then (1 : ℂ) else 0 := by
  classical
  have hprod : ∀ x : σ → F, ψ (ξ ⬝ᵥ x) = ∏ i : σ, ψ (ξ i * x i) := fun x ↦ by
    simp only [dotProduct]
    exact addChar_map_sum ψ Finset.univ (fun i ↦ ξ i * x i)
  simp_rw [hprod]
  rw [expect_pi_prod (fun i t ↦ ψ (ξ i * t))]
  by_cases hξ : ξ = 0
  · subst hξ
    simp
  · simp only [hξ, ite_false]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : σ, ξ i₀ ≠ 0 := Function.ne_iff.mp hξ
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [expect_addChar_mul_eq_ite hψ]
    simp [hi₀]

/-- Additive homomorphism sending `ξ : σ → F` to the additive character
`x ↦ ψ (ξ ⬝ᵥ x)` on `σ → F`. -/
@[expose]
noncomputable def dotAddCharHom {σ F : Type*} [Fintype σ] [Field F]
    (ψ : AddChar F ℂ) : (σ → F) →+ AddChar (σ → F) ℂ where
  toFun ξ := ψ.compAddMonoidHom
    { toFun := fun x ↦ ξ ⬝ᵥ x
      map_zero' := by simp [dotProduct]
      map_add' := fun x y ↦ by simp [dotProduct, mul_add, Finset.sum_add_distrib] }
  map_zero' := by
    ext x
    simp [dotProduct]
  map_add' ξ₁ ξ₂ := by
    ext x
    simp [dotProduct, add_mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

/-- Application formula for `dotAddCharHom`. -/
@[simp, grind =]
theorem dotAddCharHom_apply {σ F : Type*} [Fintype σ] [Field F]
    (ψ : AddChar F ℂ) (ξ x : σ → F) :
    dotAddCharHom ψ ξ x = ψ (ξ ⬝ᵥ x) := rfl

private lemma card_addChar_le_card {G : Type*} [AddCommGroup G] [Fintype G] :
    Fintype.card (AddChar G ℂ) ≤ Fintype.card G := by
  classical
  have hli : LinearIndependent ℂ (fun χ : AddChar G ℂ ↦ (χ : G → ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc χ₀
    have h0 : ∑ x : G, (∑ χ : AddChar G ℂ, c χ • (χ : G → ℂ)) x * star (χ₀ x) = 0 := by
      rw [hc]
      simp
    have heval : ∑ χ : AddChar G ℂ, c χ * ∑ x : G, χ x * star (χ₀ x) = 0 := by
      have h1 : (∑ x : G, (∑ χ : AddChar G ℂ, c χ • (χ : G → ℂ)) x * star (χ₀ x)) =
          ∑ χ : AddChar G ℂ, c χ * ∑ x : G, χ x * star (χ₀ x) := by
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      exact h1.symm.trans h0
    have hdiag : ∀ χ : AddChar G ℂ,
        (∑ x : G, χ x * star (χ₀ x)) = if χ = χ₀ then (Fintype.card G : ℂ) else 0 := fun χ ↦ by
      have horth := AddChar.sum_mul_inv_eq_ite χ χ₀
      have hcongr : (∑ x : G, χ x * star (χ₀ x)) = ∑ a : G, χ a * χ₀⁻¹ a := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Complex.star_def, addChar_conj_eq_neg, AddChar.inv_apply]
      exact hcongr.trans horth
    simp_rw [hdiag, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at heval
    have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact (mul_eq_zero.mp heval).resolve_right hG
  have hcard := hli.fintype_card_le_finrank
  simp only [Module.finrank_fintype_fun_eq_card] at hcard
  exact hcard

private lemma dotAddCharHom_bijective {σ F : Type*} [Fintype σ]
    [Field F] [Finite F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    Function.Bijective (dotAddCharHom ψ (σ := σ)) := by
  let := Fintype.ofFinite F
  classical
  have hinj : Function.Injective (dotAddCharHom ψ (σ := σ)) := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    by_contra hne
    have h1 : (𝔼 x : σ → F, dotAddCharHom ψ ξ x) = 1 := by simp [hξ]
    have h0 : (𝔼 x : σ → F, dotAddCharHom ψ ξ x) = 0 := by
      simpa [dotAddCharHom_apply, hne] using expect_addChar_dotProduct_eq_ite hψ ξ
    exact one_ne_zero (h1.symm.trans h0)
  have hsurj : Function.Surjective (dotAddCharHom ψ (σ := σ)) := by
    have himg : Finset.image (dotAddCharHom ψ (σ := σ)) Finset.univ = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.card_univ]
        exact card_addChar_le_card)
    intro χ
    have hmem : χ ∈ Finset.image (dotAddCharHom ψ (σ := σ)) Finset.univ := himg ▸ Finset.mem_univ χ
    obtain ⟨ξ, _, hξ⟩ := Finset.mem_image.mp hmem
    exact ⟨ξ, hξ⟩
  exact ⟨hinj, hsurj⟩

/-- Canonical Pontryagin dual isomorphism `(σ → F) ≃+ AddChar (σ → F) ℂ` induced by a nontrivial
additive character `ψ : AddChar F ℂ`. -/
noncomputable def dualAddCharEquiv {σ F : Type*} [Fintype σ]
    [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) : (σ → F) ≃+ AddChar (σ → F) ℂ :=
  AddEquiv.ofBijective (dotAddCharHom ψ) (dotAddCharHom_bijective hψ)

/-- Application formula for `dualAddCharEquiv`. -/
@[simp, grind =]
theorem dualAddCharEquiv_apply {σ F : Type*} [Fintype σ]
    [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (ξ x : σ → F) :
    dualAddCharEquiv hψ ξ x = ψ (ξ ⬝ᵥ x) := by
  rw [dualAddCharEquiv, AddEquiv.ofBijective_apply, dotAddCharHom_apply]

end CharacterOrthogonality

/-! ### 2. Polynomial Analytic Bias, Analytic Rank, and Equidistribution -/

section AnalyticBias

variable {σ F : Type*} [Fintype σ] [DecidableEq σ] [Field F] [Fintype F]

/-- Normalized complex analytic bias `𝔼 x : σ → F, ψ (eval x P)` of a multivariate polynomial `P`
over a finite field `F` with respect to an additive character `ψ : AddChar F ℂ`. -/
@[expose]
noncomputable def polyBias (ψ : AddChar F ℂ) (P : MvPolynomial σ F) : ℂ :=
  𝔼 x : σ → F, ψ (MvPolynomial.eval x P)

/-- Definitional unfolding of `polyBias`. -/
theorem polyBias_def (ψ : AddChar F ℂ) (P : MvPolynomial σ F) :
    polyBias ψ P = 𝔼 x : σ → F, ψ (MvPolynomial.eval x P) := rfl

/-- The zero polynomial has analytic bias `1`. -/
@[simp, grind =]
theorem polyBias_zero (ψ : AddChar F ℂ) :
    polyBias ψ (0 : MvPolynomial σ F) = 1 := by
  simp [polyBias_def]

/-- Every constant polynomial `C c` has analytic bias `ψ c`. -/
@[simp, grind =]
theorem polyBias_C (ψ : AddChar F ℂ) (c : F) :
    polyBias ψ (C c : MvPolynomial σ F) = ψ c := by
  simp [polyBias_def]

/-- Negating a polynomial conjugates its analytic bias. -/
@[simp, grind =]
theorem polyBias_neg (ψ : AddChar F ℂ) (P : MvPolynomial σ F) :
    polyBias ψ (-P) = star (polyBias ψ P) := by
  rw [polyBias_def, polyBias_def, Complex.star_def, map_expect]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [map_neg, addChar_conj_eq_neg]

/-- Every analytic bias has complex norm at most `1`. -/
theorem norm_polyBias_le_one (ψ : AddChar F ℂ) (P : MvPolynomial σ F) :
    ‖polyBias ψ P‖ ≤ 1 := by
  rw [polyBias_def, Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  have hle : ‖∑ x : σ → F, ψ (MvPolynomial.eval x P)‖ ≤
      ∑ x : σ → F, ‖ψ (MvPolynomial.eval x P)‖ := norm_sum_le _ _
  have h1 : (∑ x : σ → F, ‖ψ (MvPolynomial.eval x P)‖) =
      ((Finset.univ : Finset (σ → F)).card : ℝ) := by
    simp [AddChar.norm_apply]
  rw [h1] at hle
  exact div_le_one_of_le₀ hle (Nat.cast_nonneg _)

/-- If `P` and `Q` agree pointwise on `σ → F`, their analytic biases coincide. -/
theorem polyBias_eq_of_eqOn (ψ : AddChar F ℂ) {P Q : MvPolynomial σ F}
    (hPQ : ∀ x : σ → F, MvPolynomial.eval x P = MvPolynomial.eval x Q) :
    polyBias ψ P = polyBias ψ Q := by
  simp only [polyBias_def]
  exact Finset.expect_congr rfl fun x _ ↦ by rw [hPQ x]

/-- Translating coordinates via `x ↦ x + a` (`aeval (fun i ↦ X i + C (a i)) P`) preserves
`polyBias`. -/
theorem polyBias_taylor (ψ : AddChar F ℂ) (a : σ → F) (P : MvPolynomial σ F) :
    polyBias ψ (MvPolynomial.aeval (fun i ↦ X i + C (a i)) P) = polyBias ψ P := by
  simp only [polyBias_def]
  have hbij : Function.Bijective (fun x : σ → F ↦ x + a) :=
    Equiv.bijective (Equiv.addRight a)
  have heval : ∀ x : σ → F,
      MvPolynomial.eval x (MvPolynomial.aeval (fun i ↦ X i + C (a i)) P) =
        MvPolynomial.eval (x + a) P := fun x ↦ by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X, map_add, eval_X, eval_C, Pi.add_apply]
  simp_rw [heval]
  exact Fintype.expect_bijective (fun x ↦ x + a) hbij _ _ (fun _ ↦ rfl)

/-- Analytic rank `-Real.logb (Fintype.card F) ‖polyBias ψ P‖` of a multivariate polynomial `P`
(totalized to `0` at `polyBias ψ P = 0` via `Real.logb_zero`). -/
@[expose]
noncomputable def polyAnalyticRank (ψ : AddChar F ℂ) (P : MvPolynomial σ F) : ℝ :=
  -Real.logb (Fintype.card F) ‖polyBias ψ P‖

/-- Definitional unfolding of `polyAnalyticRank`. -/
theorem polyAnalyticRank_def (ψ : AddChar F ℂ) (P : MvPolynomial σ F) :
    polyAnalyticRank ψ P = -Real.logb (Fintype.card F) ‖polyBias ψ P‖ := rfl

/-- Analytic rank of any polynomial with nonzero bias is nonnegative. -/
theorem polyAnalyticRank_nonneg (ψ : AddChar F ℂ) {P : MvPolynomial σ F}
    (hP : polyBias ψ P ≠ 0) :
    0 ≤ polyAnalyticRank ψ P := by
  rw [polyAnalyticRank_def, neg_nonneg]
  have hq : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  exact Real.logb_nonpos hq (norm_pos_iff.mpr hP).le (norm_polyBias_le_one ψ P)

/-- When `polyBias ψ P ≠ 0`, `‖polyBias ψ P‖ = q ^ (-polyAnalyticRank ψ P)`. -/
theorem rpow_neg_polyAnalyticRank (ψ : AddChar F ℂ) {P : MvPolynomial σ F}
    (hP : polyBias ψ P ≠ 0) :
    (Fintype.card F : ℝ) ^ (-polyAnalyticRank ψ P) = ‖polyBias ψ P‖ := by
  rw [polyAnalyticRank_def, neg_neg]
  have hq : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  exact Real.rpow_logb (zero_lt_one.trans hq) hq.ne' (norm_pos_iff.mpr hP)

/-- A bias lower bound `0 < δ ≤ ‖polyBias ψ P‖` upper-bounds `polyAnalyticRank ψ P` by
`-Real.logb (Fintype.card F) δ`. -/
theorem polyAnalyticRank_le_of_le_norm_polyBias (ψ : AddChar F ℂ) {P : MvPolynomial σ F}
    {δ : ℝ} (hδ : 0 < δ) (hbias : δ ≤ ‖polyBias ψ P‖) :
    polyAnalyticRank ψ P ≤ -Real.logb (Fintype.card F) δ := by
  rw [polyAnalyticRank_def, neg_le_neg_iff]
  have hq : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  exact Real.logb_le_logb_of_le hq hδ hbias

section FiberProb

variable [DecidableEq F]

/-- Uniform fiber probability `ℙ_{x : σ → F} [eval x P = u]`. -/
@[expose]
noncomputable def fiberProb (P : MvPolynomial σ F) (u : F) : ℝ :=
  𝔼 x : σ → F, if MvPolynomial.eval x P = u then (1 : ℝ) else 0

/-- Definitional unfolding of `fiberProb`. -/
theorem fiberProb_def (P : MvPolynomial σ F) (u : F) :
    fiberProb P u = 𝔼 x : σ → F, if MvPolynomial.eval x P = u then (1 : ℝ) else 0 := rfl

/-- Uniform fiber probability `ℙ_{x : σ → F} [∀ i, eval x (R i) = v i]` for a tuple of
polynomials `R : Fin k → MvPolynomial σ F`. -/
@[expose]
noncomputable def tupleFiberProb {k : ℕ} (R : Fin k → MvPolynomial σ F) (v : Fin k → F) : ℝ :=
  𝔼 x : σ → F, if ∀ i : Fin k, MvPolynomial.eval x (R i) = v i then (1 : ℝ) else 0

/-- Definitional unfolding of `tupleFiberProb`. -/
theorem tupleFiberProb_def {k : ℕ} (R : Fin k → MvPolynomial σ F) (v : Fin k → F) :
    tupleFiberProb R v =
      𝔼 x : σ → F, if ∀ i : Fin k, MvPolynomial.eval x (R i) = v i then (1 : ℝ) else 0 := rfl

omit [Fintype σ] [DecidableEq σ] in
private lemma tuple_indicator_eq_expect_addChar {k : ℕ} {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (R : Fin k → MvPolynomial σ F) (v : Fin k → F) (x : σ → F) :
    (if ∀ i : Fin k, MvPolynomial.eval x (R i) = v i then (1 : ℂ) else 0) =
      𝔼 a : Fin k → F, ψ (-(a ⬝ᵥ v)) * ψ (MvPolynomial.eval x (∑ i, C (a i) * R i)) := by
  classical
  have hprod :
      (if ∀ i : Fin k, MvPolynomial.eval x (R i) = v i then (1 : ℂ) else 0) =
        ∏ i : Fin k, (if MvPolynomial.eval x (R i) = v i then (1 : ℂ) else 0) := by
    by_cases h : ∀ i : Fin k, MvPolynomial.eval x (R i) = v i
    · simp [h]
    · simp only [h, ite_false]
      push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
  rw [hprod]
  simp_rw [indicator_eq_expect_addChar hψ]
  rw [← expect_pi_prod (fun i s ↦ ψ (s * (MvPolynomial.eval x (R i) - v i)))]
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  have hsum :
      (∑ i : Fin k, a i * (MvPolynomial.eval x (R i) - v i)) =
        -(a ⬝ᵥ v) + MvPolynomial.eval x (∑ i, C (a i) * R i) := by
    simp only [dotProduct, map_sum, map_mul, eval_C, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [← addChar_map_sum ψ Finset.univ (fun i ↦ a i * (MvPolynomial.eval x (R i) - v i)),
    hsum, AddChar.map_add_eq_mul]

/-- Exact Fourier expansion of fiber probabilities in terms of `polyBias`. -/
theorem fiberProb_sub_inv_card_eq_sum_polyBias {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (P : MvPolynomial σ F) (u : F) :
    ((fiberProb P u - (Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) =
      (Fintype.card F : ℂ)⁻¹ *
        ∑ s ∈ Finset.univ.erase (0 : F), ψ (-s * u) * polyBias ψ (C s * P) := by
  classical
  have h1 : ∀ x : σ → F,
      (if MvPolynomial.eval x P = u then (1 : ℂ) else 0) =
        𝔼 s : F, ψ (-s * u) * ψ (MvPolynomial.eval x (C s * P)) := fun x ↦ by
    rw [indicator_eq_expect_addChar hψ]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    have hmul : s * (MvPolynomial.eval x P - u) = -s * u + MvPolynomial.eval x (C s * P) := by
      simp only [map_mul, eval_C]; ring
    rw [hmul, AddChar.map_add_eq_mul]
  have hfib : (fiberProb P u : ℂ) =
      𝔼 s : F, ψ (-s * u) * polyBias ψ (C s * P) := by
    rw [fiberProb_def]
    push_cast
    simp_rw [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, h1]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    rw [polyBias_def, Finset.mul_expect]
  rw [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_natCast, hfib,
    Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
  have hzero : ψ (-0 * u) * polyBias ψ (C (0 : F) * P) = 1 := by
    simp
  rw [hzero, mul_add, mul_one, add_sub_cancel_left]

/-- Uniform equidistribution bound for a single polynomial from small bias at all nonzero
scalar multiples. -/
theorem abs_fiberProb_sub_inv_card_le {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {P : MvPolynomial σ F} {ε : ℝ}
    (hbias : ∀ s : F, s ≠ 0 → ‖polyBias ψ (C s * P)‖ ≤ ε) (u : F) :
    |fiberProb P u - (Fintype.card F : ℝ)⁻¹| ≤ (1 - (Fintype.card F : ℝ)⁻¹) * ε := by
  have hnorm : |fiberProb P u - (Fintype.card F : ℝ)⁻¹| =
      ‖((fiberProb P u - (Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, fiberProb_sub_inv_card_eq_sum_polyBias hψ]
  have hq0 : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  calc
    ‖(Fintype.card F : ℂ)⁻¹ *
        ∑ s ∈ Finset.univ.erase (0 : F), ψ (-s * u) * polyBias ψ (C s * P)‖
        = (Fintype.card F : ℝ)⁻¹ *
          ‖∑ s ∈ Finset.univ.erase (0 : F), ψ (-s * u) * polyBias ψ (C s * P)‖ := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ (Fintype.card F : ℝ)⁻¹ *
          ∑ s ∈ Finset.univ.erase (0 : F), ‖ψ (-s * u) * polyBias ψ (C s * P)‖ := by
          gcongr; exact norm_sum_le _ _
    _ ≤ (Fintype.card F : ℝ)⁻¹ * ∑ _s ∈ Finset.univ.erase (0 : F), ε := by
          gcongr with s hs
          rw [norm_mul, AddChar.norm_apply, one_mul]
          exact hbias s (Finset.ne_of_mem_erase hs)
    _ = (1 - (Fintype.card F : ℝ)⁻¹) * ε := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
            Finset.card_univ, nsmul_eq_mul]
          have hqne : (Fintype.card F : ℝ) ≠ 0 := hq0.ne'
          rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
          field_simp [hqne]

/-- Converse bound: small fiber deviation implies small analytic bias at every nonzero frequency. -/
theorem norm_polyBias_le_sum_abs_fiberProb_sub {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (P : MvPolynomial σ F) {s : F} (hs : s ≠ 0) :
    ‖polyBias ψ (C s * P)‖ ≤ ∑ u : F, |fiberProb P u - (Fintype.card F : ℝ)⁻¹| := by
  classical
  have hsum_psi : (∑ u : F, ψ (s * u)) = 0 := by
    simpa [hs] using sum_addChar_mul_eq_ite hψ s
  have hdecomp : polyBias ψ (C s * P) =
      ∑ u : F, ((fiberProb P u - (Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) * ψ (s * u) := by
    have h1 : polyBias ψ (C s * P) = ∑ u : F, (fiberProb P u : ℂ) * ψ (s * u) := by
      rw [polyBias_def, Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul]
      have hgroup : (∑ x : σ → F, ψ (MvPolynomial.eval x (C s * P))) =
          ∑ u : F, ∑ x : σ → F with MvPolynomial.eval x P = u, ψ (s * u) := by
        have hev : (∑ x : σ → F, ψ (MvPolynomial.eval x (C s * P))) =
            ∑ x : σ → F, ψ (s * MvPolynomial.eval x P) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [map_mul, eval_C]
        rw [hev, ← Finset.sum_fiberwise_of_maps_to (g := fun x : σ → F ↦ MvPolynomial.eval x P)
          (fun _ _ ↦ Finset.mem_univ _) (fun x ↦ ψ (s * MvPolynomial.eval x P))]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.mp hx).2]
      rw [hgroup, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul, fiberProb_def, Finset.expect_eq_sum_div_card,
        Finset.card_univ, div_eq_inv_mul]
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      push_cast
      ring
    rw [h1]
    simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_psi,
      mul_zero, sub_zero]
  rw [hdecomp]
  calc
    ‖∑ u : F, ((fiberProb P u - (Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) * ψ (s * u)‖
        ≤ ∑ u : F, ‖((fiberProb P u - (Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) * ψ (s * u)‖ :=
          norm_sum_le _ _
    _ = ∑ u : F, |fiberProb P u - (Fintype.card F : ℝ)⁻¹| := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Exact Plancherel identity relating the sum of squared nonzero biases of `P` to the `L^2`
equidistribution discrepancy of `fiberProb P`. -/
theorem sum_norm_polyBias_sq_eq_card_mul_sum_fiberProb_sq {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (P : MvPolynomial σ F) :
    (∑ s ∈ Finset.univ.erase (0 : F), ‖polyBias ψ (C s * P)‖ ^ 2) =
      (Fintype.card F : ℝ) * ∑ u : F, (fiberProb P u - (Fintype.card F : ℝ)⁻¹) ^ 2 := by
  classical
  have horth : ∀ u v : F,
      (∑ s : F, ψ (s * u) * starRingEnd ℂ (ψ (s * v))) =
        if u = v then (Fintype.card F : ℂ) else 0 := fun u v ↦ by
    have hmul : ∀ s : F, ψ (s * u) * starRingEnd ℂ (ψ (s * v)) = ψ ((u - v) * s) := fun s ↦ by
      rw [addChar_conj_eq_neg, ← AddChar.map_add_eq_mul]
      congr 1; ring
    simp_rw [hmul, sum_addChar_mul_eq_ite hψ (u - v), sub_eq_zero]
  have h1 : ∀ s : F, s ≠ 0 →
      polyBias ψ (C s * P) =
        ∑ u : F, ((fiberProb P u - (Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) * ψ (s * u) := by
    intro s hs
    have hsum_psi : (∑ u : F, ψ (s * u)) = 0 := by
      simpa [hs] using sum_addChar_mul_eq_ite hψ s
    have hfib_sum : polyBias ψ (C s * P) = ∑ u : F, (fiberProb P u : ℂ) * ψ (s * u) := by
      rw [polyBias_def, Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul]
      have hgroup : (∑ x : σ → F, ψ (MvPolynomial.eval x (C s * P))) =
          ∑ u : F, ∑ x : σ → F with MvPolynomial.eval x P = u, ψ (s * u) := by
        have hev : (∑ x : σ → F, ψ (MvPolynomial.eval x (C s * P))) =
            ∑ x : σ → F, ψ (s * MvPolynomial.eval x P) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [map_mul, eval_C]
        rw [hev, ← Finset.sum_fiberwise_of_maps_to (g := fun x : σ → F ↦ MvPolynomial.eval x P)
          (fun _ _ ↦ Finset.mem_univ _) (fun x ↦ ψ (s * MvPolynomial.eval x P))]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.mp hx).2]
      rw [hgroup, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul, fiberProb_def, Finset.expect_eq_sum_div_card,
        Finset.card_univ, div_eq_inv_mul]
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      push_cast; ring
    rw [hfib_sum]
    simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_psi,
      mul_zero, sub_zero]
  have hsum_fib : ∑ u : F, (fiberProb P u - (Fintype.card F : ℝ)⁻¹) = 0 := by
    have htot : (∑ u : F, fiberProb P u) = 1 := by
      simp_rw [fiberProb_def]
      rw [← Finset.expect_sum_comm]
      have hpt : ∀ x : σ → F,
          (∑ u : F, if MvPolynomial.eval x P = u then (1 : ℝ) else 0) = 1 := fun x ↦ by
        simp
      simp_rw [hpt]
      simp
    rw [Finset.sum_sub_distrib, htot, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hqne : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hqne]
  have hcomplex :
      ((∑ s ∈ Finset.univ.erase (0 : F), ‖polyBias ψ (C s * P)‖ ^ 2 : ℝ) : ℂ) =
        ((Fintype.card F : ℝ) * ∑ u : F, (fiberProb P u - (Fintype.card F : ℝ)⁻¹) ^ 2 : ℂ) := by
    let w : F → ℝ := fun u ↦ fiberProb P u - (Fintype.card F : ℝ)⁻¹
    have hsq : ∀ s ∈ Finset.univ.erase (0 : F),
        (‖polyBias ψ (C s * P)‖ : ℂ) ^ 2 =
          (∑ u : F, (w u : ℂ) * ψ (s * u)) * starRingEnd ℂ (∑ v : F, (w v : ℂ) * ψ (s * v)) := by
      intro s hs
      rw [← Complex.ofReal_pow, ← h1 s (Finset.ne_of_mem_erase hs), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    push_cast
    rw [Finset.sum_congr rfl hsq]
    have hzero_term :
        (∑ u : F, (w u : ℂ) * ψ (0 * u)) * starRingEnd ℂ (∑ v : F, (w v : ℂ) * ψ (0 * v)) = 0 := by
      have hw : (∑ u : F, (w u : ℂ)) = 0 := by exact_mod_cast hsum_fib
      simp [hw]
    have hadd : (∑ s ∈ Finset.univ.erase (0 : F),
          (∑ u : F, (w u : ℂ) * ψ (s * u)) * starRingEnd ℂ (∑ v : F, (w v : ℂ) * ψ (s * v))) =
        ∑ s : F,
          (∑ u : F, (w u : ℂ) * ψ (s * u)) * starRingEnd ℂ (∑ v : F, (w v : ℂ) * ψ (s * v)) := by
      have h0 := Finset.add_sum_erase Finset.univ
        (fun s ↦ (∑ u : F, (w u : ℂ) * ψ (s * u)) *
          starRingEnd ℂ (∑ v : F, (w v : ℂ) * ψ (s * v)))
        (Finset.mem_univ (0 : F))
      rw [hzero_term, zero_add] at h0
      exact h0
    rw [hadd]
    simp_rw [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∑ v : F, ∑ s : F,
        (w u : ℂ) * ψ (s * u) * ((w v : ℂ) * starRingEnd ℂ (ψ (s * v))) =
        (Fintype.card F : ℂ) * (w u : ℂ) ^ 2 := by
      have hre : ∀ v : F,
          (∑ s : F, (w u : ℂ) * ψ (s * u) * ((w v : ℂ) * starRingEnd ℂ (ψ (s * v)))) =
            (w u : ℂ) * (w v : ℂ) * ∑ s : F, ψ (s * u) * starRingEnd ℂ (ψ (s * v)) := fun v ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
      simp_rw [hre, horth]
      simp [sq, mul_comm]
    rw [hinner]
    dsimp only [w]; push_cast; ring
  exact_mod_cast hcomplex

/-- Multidimensional tuple equidistribution bound from small analytic bias on all nontrivial
linear combinations of `R : Fin k → MvPolynomial σ F`. -/
theorem tupleFiberProb_sub_inv_pow_le {k : ℕ} {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {R : Fin k → MvPolynomial σ F} {ε : ℝ}
    (hbias : ∀ a : Fin k → F, a ≠ 0 → ‖polyBias ψ (∑ i, C (a i) * R i)‖ ≤ ε)
    (v : Fin k → F) :
    |tupleFiberProb R v - ((Fintype.card F : ℝ) ^ k)⁻¹| ≤
      (1 - ((Fintype.card F : ℝ) ^ k)⁻¹) * ε := by
  classical
  have hfib : (tupleFiberProb R v : ℂ) =
      𝔼 a : Fin k → F, ψ (-(a ⬝ᵥ v)) * polyBias ψ (∑ i, C (a i) * R i) := by
    rw [tupleFiberProb_def]
    push_cast
    simp_rw [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
      tuple_indicator_eq_expect_addChar hψ]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun a _ ↦ ?_
    rw [polyBias_def, Finset.mul_expect]
  have hdiff : ((tupleFiberProb R v - ((Fintype.card F : ℝ) ^ k)⁻¹ : ℝ) : ℂ) =
      ((Fintype.card F : ℂ) ^ k)⁻¹ *
        ∑ a ∈ Finset.univ.erase (0 : Fin k → F),
          ψ (-(a ⬝ᵥ v)) * polyBias ψ (∑ i, C (a i) * R i) := by
    rw [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
      hfib, Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k → F))]
    have hzero : ψ (-(0 ⬝ᵥ v)) * polyBias ψ (∑ i, C ((0 : Fin k → F) i) * R i) = 1 := by
      simp
    rw [hzero, mul_add, mul_one, add_sub_cancel_left]
  have hnorm : |tupleFiberProb R v - ((Fintype.card F : ℝ) ^ k)⁻¹| =
      ‖((tupleFiberProb R v - ((Fintype.card F : ℝ) ^ k)⁻¹ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, hdiff]
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) k
  calc
    ‖((Fintype.card F : ℂ) ^ k)⁻¹ *
        ∑ a ∈ Finset.univ.erase (0 : Fin k → F),
          ψ (-(a ⬝ᵥ v)) * polyBias ψ (∑ i, C (a i) * R i)‖
        = ((Fintype.card F : ℝ) ^ k)⁻¹ *
          ‖∑ a ∈ Finset.univ.erase (0 : Fin k → F),
            ψ (-(a ⬝ᵥ v)) * polyBias ψ (∑ i, C (a i) * R i)‖ := by
          rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    _ ≤ ((Fintype.card F : ℝ) ^ k)⁻¹ *
          ∑ a ∈ Finset.univ.erase (0 : Fin k → F),
            ‖ψ (-(a ⬝ᵥ v)) * polyBias ψ (∑ i, C (a i) * R i)‖ := by
          gcongr; exact norm_sum_le _ _
    _ ≤ ((Fintype.card F : ℝ) ^ k)⁻¹ * ∑ _a ∈ Finset.univ.erase (0 : Fin k → F), ε := by
          gcongr with a ha
          rw [norm_mul, AddChar.norm_apply, one_mul]
          exact hbias a (Finset.ne_of_mem_erase ha)
    _ = (1 - ((Fintype.card F : ℝ) ^ k)⁻¹) * ε := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin k → F)),
            Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          have hqne : ((Fintype.card F : ℝ) ^ k) ≠ 0 := hq0.ne'
          have hpos1 : 1 ≤ Fintype.card F ^ k := Nat.one_le_pow k _ Fintype.card_pos
          rw [Nat.cast_sub hpos1, Nat.cast_one]
          field_simp [hqne]
          push_cast
          ring

end FiberProb

end AnalyticBias

/-! ### 3. Exact Bias Evaluation for Bilinear Forms and Quadratic Polynomials -/

section BilinearAndQuadratic

/-- Multivariate polynomial representing the bilinear form `(x, y) ↦ x ⬝ᵥ A *ᵥ y` on
`Fin m ⊕ Fin n`. -/
@[expose]
noncomputable def bilinearMvPoly {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin n) R) : MvPolynomial (Fin m ⊕ Fin n) R :=
  ∑ i : Fin m, ∑ j : Fin n, C (A i j) * X (Sum.inl i) * X (Sum.inr j)

/-- Definitional unfolding of `bilinearMvPoly`. -/
theorem bilinearMvPoly_def {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin n) R) :
    bilinearMvPoly A = ∑ i : Fin m, ∑ j : Fin n, C (A i j) * X (Sum.inl i) * X (Sum.inr j) := rfl

/-- Evaluation of `bilinearMvPoly A` on `(x, y) : Fin m ⊕ Fin n → R` equals `x ⬝ᵥ A *ᵥ y`. -/
@[simp]
theorem eval_bilinearMvPoly {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin n) R) (z : Fin m ⊕ Fin n → R) :
    MvPolynomial.eval z (bilinearMvPoly A) =
      (fun i ↦ z (Sum.inl i)) ⬝ᵥ A *ᵥ (fun j ↦ z (Sum.inr j)) := by
  simp only [bilinearMvPoly_def, map_sum, map_mul, eval_C, eval_X, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact analytic bias of a bilinear form `x ⬝ᵥ A *ᵥ y` over an arbitrary finite field `F`
(all characteristics): `polyBias ψ (bilinearMvPoly A) = (Fintype.card F : ℂ) ^ (-A.rank)`. -/
theorem polyBias_bilinearMvPoly_eq {m n : ℕ} {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (A : Matrix (Fin m) (Fin n) F) :
    polyBias ψ (bilinearMvPoly A) = ((Fintype.card F : ℂ) ^ A.rank)⁻¹ := by
  classical
  let heqv : (Fin m ⊕ Fin n → F) ≃ (Fin m → F) × (Fin n → F) :=
    Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) F
  rw [polyBias_def]
  simp_rw [eval_bilinearMvPoly]
  rw [Fintype.expect_equiv heqv _ (fun p : (Fin m → F) × (Fin n → F) ↦ ψ (p.1 ⬝ᵥ A *ᵥ p.2))
    (fun x ↦ by dsimp only [heqv]; rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  have hinner : ∀ y : Fin n → F,
      (𝔼 x : Fin m → F, ψ (x ⬝ᵥ A *ᵥ y)) = if A *ᵥ y = 0 then (1 : ℂ) else 0 := fun y ↦ by
    have hcomm : ∀ x : Fin m → F, ψ (x ⬝ᵥ A *ᵥ y) = ψ ((A *ᵥ y) ⬝ᵥ x) := fun x ↦ by
      rw [dotProduct_comm]
    simp_rw [hcomm]
    exact expect_addChar_dotProduct_eq_ite hψ (A *ᵥ y)
  simp_rw [hinner]
  have hker :
      (𝔼 y : Fin n → F, if A *ᵥ y = 0 then (1 : ℂ) else 0) =
        ((Fintype.card (LinearMap.ker A.mulVecLin) : ℂ)) /
          (Fintype.card (Fin n → F) : ℂ) := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    have hcard_ker :
        #(Finset.univ.filter fun y : Fin n → F ↦ A *ᵥ y = 0) =
          Fintype.card (LinearMap.ker A.mulVecLin) := by
      rw [Fintype.card_subtype]
      congr 1
      ext y
      simp [LinearMap.mem_ker]
    rw [hcard_ker]
  rw [hker]
  have hfinrank : Module.finrank F (LinearMap.ker A.mulVecLin) + A.rank = n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, Module.finrank_fin_fun] at hrn
    omega
  have hcard_ker_pow :
      Fintype.card (LinearMap.ker A.mulVecLin) = Fintype.card F ^ (n - A.rank) := by
    have hdim : Module.finrank F (LinearMap.ker A.mulVecLin) = n - A.rank := by omega
    rw [Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker A.mulVecLin), hdim]
  have hcard_dom : Fintype.card (Fin n → F) = Fintype.card F ^ n := by
    simp
  have hr_le : A.rank ≤ n := by omega
  rw [hcard_ker_pow, hcard_dom]
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  have hpow : (Fintype.card F : ℂ) ^ n =
      (Fintype.card F : ℂ) ^ (n - A.rank) * (Fintype.card F : ℂ) ^ A.rank := by
    rw [← pow_add, Nat.sub_add_cancel hr_le]
  rw [hpow]
  field_simp [hq, pow_ne_zero _ hq]

/-- Complex norm of the analytic bias of a bilinear form `x ⬝ᵥ A *ᵥ y` equals `|F| ^ (-A.rank)`. -/
theorem norm_polyBias_bilinearMvPoly_eq {m n : ℕ} {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (A : Matrix (Fin m) (Fin n) F) :
    ‖polyBias ψ (bilinearMvPoly A)‖ = ((Fintype.card F : ℝ) ^ A.rank)⁻¹ := by
  rw [polyBias_bilinearMvPoly_eq hψ A, norm_inv, norm_pow, Complex.norm_natCast]

/-- Symmetric polar matrix `B_P` attached to a multivariate polynomial `P : MvPolynomial σ R`:
`(B_P)_{i, i} = 2 * coeff (single i 2) P` and `(B_P)_{i, j} = coeff (single i 1 + single j 1) P`
for `i ≠ j`. -/
@[expose]
noncomputable def quadPolarMatrix {σ R : Type*} [DecidableEq σ] [CommRing R]
    (P : MvPolynomial σ R) : Matrix σ σ R :=
  Matrix.of fun i j ↦
    if i = j then 2 * P.coeff (Finsupp.single i 2)
    else P.coeff (Finsupp.single i 1 + Finsupp.single j 1)

/-- Definitional unfolding of `quadPolarMatrix`. -/
theorem quadPolarMatrix_def {σ R : Type*} [DecidableEq σ] [CommRing R]
    (P : MvPolynomial σ R) :
    quadPolarMatrix P = Matrix.of fun i j ↦
      if i = j then 2 * P.coeff (Finsupp.single i 2)
      else P.coeff (Finsupp.single i 1 + Finsupp.single j 1) := rfl

/-- Entry formula for `quadPolarMatrix`. -/
@[simp, grind =]
theorem quadPolarMatrix_apply {σ R : Type*} [DecidableEq σ] [CommRing R]
    (P : MvPolynomial σ R) (i j : σ) :
    quadPolarMatrix P i j =
      if i = j then 2 * P.coeff (Finsupp.single i 2)
      else P.coeff (Finsupp.single i 1 + Finsupp.single j 1) := rfl

/-- The polar matrix `quadPolarMatrix P` is always symmetric. -/
theorem quadPolarMatrix_isSymm {σ R : Type*} [DecidableEq σ] [CommRing R]
    (P : MvPolynomial σ R) : (quadPolarMatrix P).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, quadPolarMatrix_apply]
  split_ifs with h1 h2 h2
  · simp [h1]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [add_comm]

private lemma quadPolarMatrix_add {σ R : Type*} [DecidableEq σ] [CommRing R]
    (P Q : MvPolynomial σ R) :
    quadPolarMatrix (P + Q) = quadPolarMatrix P + quadPolarMatrix Q := by
  ext i j
  simp only [quadPolarMatrix_apply, Matrix.add_apply, AddMonoidAlgebra.coeff_add,
    Finsupp.coe_add, Pi.add_apply]
  split_ifs <;> ring

private lemma quadPolarMatrix_smul {σ R : Type*} [DecidableEq σ] [CommRing R]
    (c : R) (P : MvPolynomial σ R) :
    quadPolarMatrix (c • P) = c • quadPolarMatrix P := by
  ext i j
  simp only [quadPolarMatrix_apply, Matrix.smul_apply, coeff_smul, smul_eq_mul]
  split_ifs <;> ring

private lemma sum_finsupp_single_one_add_single_one {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] (x y : σ → R) (u v : σ) (huv : u ≠ v) :
    (∑ i : σ, ∑ j : σ,
      x i * (if i = j then 2 * (if Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single i 2
        then (1 : R) else 0)
      else if Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single i 1 + Finsupp.single j 1
        then 1 else 0) * y j) = x u * y v + x v * y u := by
  have hoff : ∀ i j : σ, i ≠ j →
      (Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single i 1 + Finsupp.single j 1 ↔
        (i = u ∧ j = v) ∨ (i = v ∧ j = u)) := fun i j hij ↦ by
    constructor
    · intro h
      have hu := congrArg (fun f : σ →₀ ℕ ↦ f u) h
      have hv := congrArg (fun f : σ →₀ ℕ ↦ f v) h
      simp only [Finsupp.add_apply, Finsupp.single_apply] at hu hv
      by_cases hiu : u = i <;> by_cases hju : u = j
      · exact absurd (hiu.symm.trans hju) hij
      · subst hiu
        left; refine ⟨rfl, ?_⟩
        by_contra hjv
        split_ifs at hu hv
      · subst hju
        right; refine ⟨?_, rfl⟩
        by_contra hiv
        split_ifs at hu hv
      · split_ifs at hu hv <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact add_comm _ _
  have hterm : ∀ i j : σ,
      x i * (if i = j then 2 * (if Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single i 2
        then (1 : R) else 0)
      else if Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single i 1 + Finsupp.single j 1
        then 1 else 0) * y j =
      (if i = u ∧ j = v then x u * y v else 0) +
      (if i = v ∧ j = u then x v * y u else 0) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      have hdiag : Finsupp.single u 1 + Finsupp.single v 1 ≠ Finsupp.single i 2 := by
        intro h
        have hu := congrArg (fun f : σ →₀ ℕ ↦ f u) h
        have hv := congrArg (fun f : σ →₀ ℕ ↦ f v) h
        simp only [Finsupp.add_apply, Finsupp.single_apply] at hu hv
        split_ifs at hu hv <;> simp_all
      have h1 : ¬ (i = u ∧ i = v) := fun ⟨h1, h2⟩ ↦ huv (h1.symm.trans h2)
      have h2 : ¬ (i = v ∧ i = u) := fun ⟨h1, h2⟩ ↦ huv (h2.symm.trans h1)
      simp [hdiag, h1, h2]
    · have hiff := hoff i j hij
      by_cases hA : i = u ∧ j = v
      · rcases hA with ⟨rfl, rfl⟩
        simp [hij]
      · by_cases hB : i = v ∧ j = u
        · rcases hB with ⟨rfl, rfl⟩
          have hEq : Finsupp.single j 1 + Finsupp.single i 1 =
              Finsupp.single i 1 + Finsupp.single j 1 := add_comm _ _
          simp [hij, hEq]
        · have hNe :
              Finsupp.single u 1 + Finsupp.single v 1 ≠ Finsupp.single i 1 + Finsupp.single j 1 :=
            fun h ↦ (hiff.mp h).elim hA hB
          simp [hij, hA, hB, hNe]
  simp_rw [hterm, Finset.sum_add_distrib]
  have s1 : (∑ i : σ, ∑ j : σ, if i = u ∧ j = v then x u * y v else 0) = x u * y v := by
    rw [Finset.sum_eq_single u _ (by simp)]
    · rw [Finset.sum_eq_single v _ (by simp)]
      · simp
      · intro j _ hj; simp [hj]
    · intro i _ hi; simp [hi]
  have s2 : (∑ i : σ, ∑ j : σ, if i = v ∧ j = u then x v * y u else 0) = x v * y u := by
    rw [Finset.sum_eq_single v _ (by simp)]
    · rw [Finset.sum_eq_single u _ (by simp)]
      · simp
      · intro j _ hj; simp [hj]
    · intro i _ hi; simp [hi]
  rw [s1, s2]

private lemma eval_polar_monomial {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    {m : σ →₀ ℕ} (hm : m.degree ≤ 2) (c : R) (x y : σ → R) :
    MvPolynomial.eval (x + y) (monomial m c) - MvPolynomial.eval x (monomial m c) -
        MvPolynomial.eval y (monomial m c) + MvPolynomial.eval 0 (monomial m c) =
      x ⬝ᵥ quadPolarMatrix (monomial m c) *ᵥ y := by
  have hm_cases : m.degree = 0 ∨ m.degree = 1 ∨ m.degree = 2 := by omega
  rcases hm_cases with h0 | h1 | h2
  · have hm0 : m = 0 :=
      Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero ((Finsupp.le_degree i m).trans_eq h0)
    subst hm0
    have hmat : quadPolarMatrix (monomial (0 : σ →₀ ℕ) c) = 0 := by
      ext i j
      simp only [quadPolarMatrix_apply, coeff_monomial, Matrix.zero_apply]
      have h1 : (0 : σ →₀ ℕ) ≠ Finsupp.single i 2 := by
        intro h; have := congrArg Finsupp.degree h; simp at this
      have h2 : (0 : σ →₀ ℕ) ≠ Finsupp.single i 1 + Finsupp.single j 1 := by
        intro h; have := congrArg Finsupp.degree h; simp [map_add] at this
      by_cases hij : i = j
      · subst hij; simp [h1]
      · simp [hij, h2]
    rw [hmat]
    simp [dotProduct, Matrix.mulVec]
  · obtain ⟨u, hu⟩ : ∃ u : σ, m = Finsupp.single u 1 := by
      have hsupp : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hm0 ↦ by
        rw [hm0, map_zero] at h1; omega
      obtain ⟨u, hu⟩ := hsupp
      have hmu : 1 ≤ m u := Nat.succ_le_of_lt (Finsupp.mem_support_iff.mp hu |>.bot_lt)
      have hle : m u ≤ m.degree := Finsupp.le_degree u m
      have hmu1 : m u = 1 := by omega
      refine ⟨u, Finsupp.ext fun v ↦ ?_⟩
      by_cases hvu : v = u
      · subst hvu; simp [hmu1]
      · have huv : u ≠ v := fun h ↦ hvu h.symm
        have hv0 : m v = 0 := by
          have hsum : m u + m v ≤ m.degree := by
            rw [Finsupp.degree_eq_sum]
            exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
              (Finset.mem_univ v) huv
          omega
        simp [huv, hv0]
    subst hu
    have hmat : quadPolarMatrix (monomial (Finsupp.single u 1) c) = 0 := by
      ext i j
      simp only [quadPolarMatrix_apply, coeff_monomial, Matrix.zero_apply]
      have h1' : Finsupp.single u 1 ≠ Finsupp.single i 2 := by
        intro h; have := congrArg Finsupp.degree h; simp at this
      have h2' : Finsupp.single u 1 ≠ Finsupp.single i 1 + Finsupp.single j 1 := by
        intro h; have := congrArg Finsupp.degree h; simp [map_add] at this
      by_cases hij : i = j
      · subst hij; simp [h1']
      · simp [hij, h2']
    rw [hmat]
    simp only [eval_monomial, Finsupp.prod_single_index, pow_zero, pow_one,
      Pi.add_apply, Pi.zero_apply, Matrix.zero_mulVec, dotProduct_zero]
    ring
  · have hcases : (∃ u : σ, m = Finsupp.single u 2) ∨
        (∃ u v : σ, u ≠ v ∧ m = Finsupp.single u 1 + Finsupp.single v 1) := by
      by_cases htwo : ∃ u : σ, 2 ≤ m u
      · obtain ⟨u, hu⟩ := htwo
        have hmu2 : m u = 2 := le_antisymm ((Finsupp.le_degree u m).trans_eq h2) hu
        left; refine ⟨u, Finsupp.ext fun v ↦ ?_⟩
        by_cases hvu : v = u
        · subst hvu; simp [hmu2]
        · have huv : u ≠ v := fun h ↦ hvu h.symm
          have hv0 : m v = 0 := by
            have hsum : m u + m v ≤ m.degree := by
              rw [Finsupp.degree_eq_sum]
              exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
                (Finset.mem_univ v) huv
            omega
          simp [huv, hv0]
      · push Not at htwo
        have hle1 : ∀ u : σ, m u ≤ 1 := fun u ↦ Nat.lt_succ_iff.mp (htwo u)
        have hsupp : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hm0 ↦ by
          rw [hm0, map_zero] at h2; omega
        obtain ⟨u, hu⟩ := hsupp
        have hmu : m u = 1 := le_antisymm (hle1 u) (Nat.succ_le_of_lt
          (Finsupp.mem_support_iff.mp hu |>.bot_lt))
        have hrem : (m - Finsupp.single u 1).degree = 1 := by
          have hm_add : m = Finsupp.single u 1 + (m - Finsupp.single u 1) := by
            ext w; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with hwu
            · subst hwu; omega
            · omega
          have hd := congrArg Finsupp.degree hm_add
          rw [h2, map_add, Finsupp.degree_single] at hd
          omega
        have hsupp2 : (m - Finsupp.single u 1).support.Nonempty :=
          Finsupp.support_nonempty_iff.mpr fun h0 ↦ by rw [h0, map_zero] at hrem; omega
        obtain ⟨v, hv⟩ := hsupp2
        have hvu : v ≠ u := by
          intro h; subst h
          have hsub0 : (m - Finsupp.single v 1 : σ →₀ ℕ) v = 0 := by
            rw [Finsupp.tsub_apply, Finsupp.single_apply]
            simp [hmu]
          exact (Finsupp.mem_support_iff.mp hv) hsub0
        have huv : u ≠ v := fun h ↦ hvu h.symm
        have hmv : m v = 1 := le_antisymm (hle1 v) (by
          have hpos : 0 < (m - Finsupp.single u 1 : σ →₀ ℕ) v :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          rw [Finsupp.tsub_apply, Finsupp.single_apply] at hpos
          simp only [huv, ite_false] at hpos
          omega)
        right; refine ⟨u, v, huv, Finsupp.ext fun w ↦ ?_⟩
        by_cases hwu : w = u
        · subst hwu; simp [hmu, hvu]
        · by_cases hwv : w = v
          · subst hwv; simp [hmv, huv]
          · have hmw0 : m w = 0 := by
              have huw : u ≠ w := fun h ↦ hwu h.symm
              have hvw : v ≠ w := fun h ↦ hwv h.symm
              have hsum : m u + m v + m w ≤ m.degree := by
                rw [Finsupp.degree_eq_sum]
                have h3 : ∑ z ∈ ({u, v, w} : Finset σ), m z ≤ ∑ z : σ, m z :=
                  Finset.sum_le_sum_of_subset (fun _ _ ↦ Finset.mem_univ _)
                have hc : ∑ z ∈ ({u, v, w} : Finset σ), m z = m u + m v + m w := by
                  rw [Finset.sum_insert (by simp [huv, huw]),
                    Finset.sum_insert (by simp [hvw]), Finset.sum_singleton]
                  ring
                omega
              omega
            simp [hmw0, hwu, hwv]
    rcases hcases with ⟨u, rfl⟩ | ⟨u, v, huv, rfl⟩
    · have hmat : x ⬝ᵥ quadPolarMatrix (monomial (Finsupp.single u 2) c) *ᵥ y =
          2 * c * x u * y u := by
        simp only [dotProduct, Matrix.mulVec, quadPolarMatrix_apply, coeff_monomial]
        have heq : ∀ i j : σ,
            (if i = j then 2 * (if Finsupp.single u 2 = Finsupp.single i 2 then c else 0)
            else if Finsupp.single u 2 = Finsupp.single i 1 + Finsupp.single j 1 then c else 0) =
              if i = u ∧ j = u then 2 * c else 0 := fun i j ↦ by
          by_cases hij : i = j
          · subst hij
            by_cases hiu : i = u
            · subst hiu; simp
            · have hne : Finsupp.single u 2 ≠ Finsupp.single i 2 := by
                intro h
                have h' := congrArg (fun f : σ →₀ ℕ ↦ f i) h
                simp [Ne.symm hiu] at h'
              simp [hiu, hne]
          · have hne : Finsupp.single u 2 ≠ Finsupp.single i 1 + Finsupp.single j 1 := by
              intro h
              have hi := congrArg (fun f : σ →₀ ℕ ↦ f i) h
              have hji : j ≠ i := fun he ↦ hij he.symm
              simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, hji, ite_false,
                add_zero] at hi
              by_cases hiu : u = i
              · subst hiu; simp at hi
              · simp only [hiu, ite_false] at hi
                omega
            have hnot : ¬ (i = u ∧ j = u) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
            simp [hij, hne, hnot]
        simp_rw [Finset.mul_sum]
        have hsum : (∑ i : σ, ∑ j : σ,
              x i * (quadPolarMatrix (monomial (Finsupp.single u 2) c) i j) * y j) =
            ∑ i : σ, ∑ j : σ, (if i = u ∧ j = u then 2 * c * x u * y u else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [quadPolarMatrix_apply]
          simp only [coeff_monomial]
          rw [heq i j]
          split_ifs with h
          · rw [h.1, h.2]; ring
          · simp
        calc
          (∑ i : σ, ∑ j : σ, x i *
              ((if i = j then 2 * (if Finsupp.single u 2 = Finsupp.single i 2 then c else 0)
              else if Finsupp.single u 2 = Finsupp.single i 1 + Finsupp.single j 1
                then c else 0) * y j))
              = ∑ i : σ, ∑ j : σ, x i * (quadPolarMatrix (monomial (Finsupp.single u 2) c) i j) *
                  y j := by
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                rw [quadPolarMatrix_apply]
                simp only [coeff_monomial, mul_assoc]
          _ = ∑ i : σ, ∑ j : σ, (if i = u ∧ j = u then 2 * c * x u * y u else 0) := hsum
          _ = 2 * c * x u * y u := by
            rw [Finset.sum_eq_single u _ (by simp)]
            · rw [Finset.sum_eq_single u _ (by simp)]
              · simp
              · intro j _ hj; simp [hj]
            · intro i _ hi; simp [hi]
      rw [hmat]
      have hev : ∀ z : σ → R,
          MvPolynomial.eval z (monomial (Finsupp.single u 2) c) = c * z u ^ 2 := fun z ↦ by
        rw [eval_monomial, Finsupp.prod_single_index (by simp)]
      simp only [hev, Pi.add_apply, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero]
      ring
    · have hmat : x ⬝ᵥ quadPolarMatrix (monomial (Finsupp.single u 1 + Finsupp.single v 1) c) *ᵥ y =
          c * (x u * y v + x v * y u) := by
        have hsc : monomial (Finsupp.single u 1 + Finsupp.single v 1) c =
            c • monomial (Finsupp.single u 1 + Finsupp.single v 1) (1 : R) := by
          rw [smul_monomial, smul_eq_mul, mul_one]
        rw [hsc, quadPolarMatrix_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        congr 1
        simp only [dotProduct, Matrix.mulVec, quadPolarMatrix_apply, coeff_monomial, Finset.mul_sum]
        have hrew : (∑ i : σ, ∑ j : σ, x i * ((if i = j then 2 *
              (if Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single i 2 then (1 : R) else 0)
            else if
                Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single i 1 + Finsupp.single j 1
              then 1 else 0) * y j)) =
            ∑ i : σ, ∑ j : σ, x i * (if i = j then 2 *
              (if Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single i 2 then (1 : R) else 0)
            else if
                Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single i 1 + Finsupp.single j 1
              then 1 else 0) * y j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
        rw [hrew]
        exact sum_finsupp_single_one_add_single_one x y u v huv
      rw [hmat]
      have hev : ∀ z : σ → R,
          MvPolynomial.eval z (monomial (Finsupp.single u 1 + Finsupp.single v 1) c) =
            c * z u * z v := fun z ↦ by
        rw [eval_monomial, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [mul_assoc]
      simp only [hev, Pi.add_apply, Pi.zero_apply, mul_zero]
      ring

/-- Polarization identity for any quadratic polynomial `P` (`P.totalDegree ≤ 2`):
`eval (x + y) P - eval x P - eval y P + eval 0 P = x ⬝ᵥ quadPolarMatrix P *ᵥ y`. -/
theorem eval_polar_eq_dotProduct_quadPolarMatrix {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] {P : MvPolynomial σ R} (hP : P.totalDegree ≤ 2) (x y : σ → R) :
    MvPolynomial.eval (x + y) P - MvPolynomial.eval x P - MvPolynomial.eval y P +
        MvPolynomial.eval 0 P =
      x ⬝ᵥ quadPolarMatrix P *ᵥ y := by
  have hsum : P = ∑ m ∈ P.support, monomial m (P.coeff m) := P.as_sum
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  have hq : quadPolarMatrix (∑ m ∈ P.support, monomial m (P.coeff m)) =
      ∑ m ∈ P.support, quadPolarMatrix (monomial m (P.coeff m)) := by
    induction P.support using Finset.induction with
    | empty =>
      ext i j; simp [quadPolarMatrix_apply]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, quadPolarMatrix_add, ih]
  rw [hq]
  simp only [map_sum, Matrix.sum_mulVec, dotProduct_sum]
  have hsub :
      (∑ m ∈ P.support, MvPolynomial.eval (x + y) (monomial m (P.coeff m)) -
        ∑ m ∈ P.support, MvPolynomial.eval x (monomial m (P.coeff m)) -
        ∑ m ∈ P.support, MvPolynomial.eval y (monomial m (P.coeff m)) +
        ∑ m ∈ P.support, MvPolynomial.eval 0 (monomial m (P.coeff m))) =
      ∑ m ∈ P.support,
        (MvPolynomial.eval (x + y) (monomial m (P.coeff m)) -
          MvPolynomial.eval x (monomial m (P.coeff m)) -
          MvPolynomial.eval y (monomial m (P.coeff m)) +
          MvPolynomial.eval 0 (monomial m (P.coeff m))) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsub]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  exact eval_polar_monomial ((MvPolynomial.le_totalDegree hm).trans hP) (P.coeff m) x y

/-- Exact squared bias evaluation for any quadratic polynomial `P` (`P.totalDegree ≤ 2`) over
an arbitrary finite field `F` (all characteristics, including `char 2`):
`‖polyBias ψ P‖ ^ 2` equals `(|F| ^ (quadPolarMatrix P).rank)⁻¹` if `y ↦ ψ (eval y P - eval 0 P)`
is trivial on `ker (quadPolarMatrix P).mulVecLin`, and `0` otherwise. -/
theorem norm_polyBias_sq_of_totalDegree_le_two {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {P : MvPolynomial σ F} (hP : P.totalDegree ≤ 2) :
    ((∀ y ∈ LinearMap.ker (quadPolarMatrix P).mulVecLin,
        ψ (MvPolynomial.eval y P - MvPolynomial.eval 0 P) = 1) →
      ‖polyBias ψ P‖ ^ 2 = ((Fintype.card F : ℝ) ^ (quadPolarMatrix P).rank)⁻¹) ∧
    ((∃ y ∈ LinearMap.ker (quadPolarMatrix P).mulVecLin,
        ψ (MvPolynomial.eval y P - MvPolynomial.eval 0 P) ≠ 1) →
      ‖polyBias ψ P‖ ^ 2 = 0) := by
  classical
  let K := LinearMap.ker (quadPolarMatrix P).mulVecLin
  have hsq : ((‖polyBias ψ P‖ ^ 2 : ℝ) : ℂ) =
      𝔼 y : σ → F, ψ (MvPolynomial.eval y P - MvPolynomial.eval 0 P) *
        if y ∈ K then (1 : ℂ) else 0 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, polyBias_def]
    have hconj : starRingEnd ℂ (𝔼 z : σ → F, ψ (MvPolynomial.eval z P)) =
        𝔼 z : σ → F, ψ (-MvPolynomial.eval z P) := by
      rw [map_expect]
      refine Finset.expect_congr rfl fun z _ ↦ ?_
      have hunit : ψ (MvPolynomial.eval z P) * starRingEnd ℂ (ψ (MvPolynomial.eval z P)) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply, one_pow,
          Complex.ofReal_one]
      rw [AddChar.map_neg_eq_inv]
      exact eq_inv_of_mul_eq_one_right hunit
    rw [hconj, Finset.expect_mul]
    simp_rw [Finset.mul_expect]
    have hre : (𝔼 x : σ → F, 𝔼 z : σ → F,
        ψ (MvPolynomial.eval x P) * ψ (-MvPolynomial.eval z P)) =
        𝔼 y : σ → F, 𝔼 z : σ → F,
          ψ (MvPolynomial.eval (z + y) P - MvPolynomial.eval z P) := by
      rw [Finset.expect_comm]
      conv_rhs => rw [Finset.expect_comm]
      refine Finset.expect_congr rfl fun z _ ↦ ?_
      have hbij : Function.Bijective (fun y : σ → F ↦ z + y) :=
        Equiv.bijective (Equiv.addLeft z)
      exact (Fintype.expect_bijective (fun y : σ → F ↦ z + y) hbij
        (fun y ↦ ψ (MvPolynomial.eval (z + y) P - MvPolynomial.eval z P))
        (fun x ↦ ψ (MvPolynomial.eval x P) * ψ (-MvPolynomial.eval z P))
        (fun y ↦ by rw [← AddChar.map_add_eq_mul, sub_eq_add_neg])).symm
    rw [hre]
    refine Finset.expect_congr rfl fun y _ ↦ ?_
    have hpol : ∀ z : σ → F,
        MvPolynomial.eval (z + y) P - MvPolynomial.eval z P =
          (MvPolynomial.eval y P - MvPolynomial.eval 0 P) + z ⬝ᵥ quadPolarMatrix P *ᵥ y :=
      fun z ↦ by
        have := eval_polar_eq_dotProduct_quadPolarMatrix hP z y
        linear_combination this
    simp_rw [hpol, AddChar.map_add_eq_mul, ← Finset.mul_expect]
    have hchar : (𝔼 z : σ → F, ψ (z ⬝ᵥ quadPolarMatrix P *ᵥ y)) =
        if y ∈ K then (1 : ℂ) else 0 := by
      have hdot : ∀ z : σ → F,
          ψ (z ⬝ᵥ quadPolarMatrix P *ᵥ y) = ψ ((quadPolarMatrix P *ᵥ y) ⬝ᵥ z) := fun z ↦ by
        rw [dotProduct_comm]
      simp_rw [hdot]
      rw [expect_addChar_dotProduct_eq_ite hψ (quadPolarMatrix P *ᵥ y)]
      by_cases hy : quadPolarMatrix P *ᵥ y = 0
      · simp [K, LinearMap.mem_ker, hy]
      · simp [K, LinearMap.mem_ker, hy]
    rw [hchar]
  let χK : AddChar K ℂ :=
    { toFun := fun y ↦ ψ (MvPolynomial.eval y.1 P - MvPolynomial.eval 0 P)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun y₁ y₂ ↦ by
        have hy₁ : quadPolarMatrix P *ᵥ y₁.1 = 0 := y₁.2
        have hpol := eval_polar_eq_dotProduct_quadPolarMatrix hP y₁.1 y₂.1
        have h0 : y₁.1 ⬝ᵥ quadPolarMatrix P *ᵥ y₂.1 = 0 := by
          have hsym := (quadPolarMatrix_isSymm P).eq
          calc
            y₁.1 ⬝ᵥ quadPolarMatrix P *ᵥ y₂.1 = (quadPolarMatrix P *ᵥ y₁.1) ⬝ᵥ y₂.1 := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
            _ = 0 ⬝ᵥ y₂.1 := by rw [hy₁]
            _ = 0 := zero_dotProduct _
        rw [h0] at hpol
        have heq : MvPolynomial.eval (y₁.1 + y₂.1) P - MvPolynomial.eval 0 P =
            (MvPolynomial.eval y₁.1 P - MvPolynomial.eval 0 P) +
              (MvPolynomial.eval y₂.1 P - MvPolynomial.eval 0 P) := by
          linear_combination hpol
        change ψ (MvPolynomial.eval (y₁.1 + y₂.1) P - MvPolynomial.eval 0 P) =
            ψ (MvPolynomial.eval y₁.1 P - MvPolynomial.eval 0 P) *
              ψ (MvPolynomial.eval y₂.1 P - MvPolynomial.eval 0 P)
        rw [heq, AddChar.map_add_eq_mul] }
  have hsumK :
      (𝔼 y : σ → F, ψ (MvPolynomial.eval y P - MvPolynomial.eval 0 P) *
        if y ∈ K then (1 : ℂ) else 0) =
        ((Fintype.card (σ → F) : ℂ))⁻¹ * ∑ y : K, χK y := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul]
    congr 1
    simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_bij (fun y hy ↦ ⟨y, (Finset.mem_filter.mp hy).2⟩) ?_ ?_ ?_ ?_
    · intro y _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · rintro ⟨y, hy⟩ _; exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
    · intro y _; rfl
  rw [hsumK] at hsq
  have hsum_orth : (∑ y : K, χK y) =
      if χK = 1 then (Fintype.card K : ℂ) else 0 := by
    have horth := AddChar.sum_mul_inv_eq_ite χK 1
    simp only [one_apply, inv_one, mul_one] at horth
    exact horth
  have htriv : χK = 1 ↔ ∀ y ∈ K, ψ (MvPolynomial.eval y P - MvPolynomial.eval 0 P) = 1 := by
    constructor
    · intro h y hy
      exact congrArg (fun φ : AddChar K ℂ ↦ φ ⟨y, hy⟩) h
    · intro h
      ext ⟨y, hy⟩
      exact h y hy
  rw [hsum_orth] at hsq
  have hfinrank : Module.finrank F K + (quadPolarMatrix P).rank = Fintype.card σ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (quadPolarMatrix P).mulVecLin
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols,
      Module.finrank_fintype_fun_eq_card] at hrn
    dsimp only [K]
    omega
  have hcard_K : Fintype.card K = Fintype.card F ^ (Fintype.card σ - (quadPolarMatrix P).rank) := by
    have hdim : Module.finrank F K = Fintype.card σ - (quadPolarMatrix P).rank := by omega
    rw [Module.card_eq_pow_finrank (K := F) (V := K), hdim]
  have hcard_dom : Fintype.card (σ → F) = Fintype.card F ^ Fintype.card σ := by
    simp
  have hr_le : (quadPolarMatrix P).rank ≤ Fintype.card σ := by omega
  constructor
  · intro hcond
    have hχ : χK = 1 := htriv.mpr hcond
    apply Complex.ofReal_injective
    rw [hsq]
    simp only [hχ, ite_true, hcard_K, hcard_dom]
    push_cast
    have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hpow : (Fintype.card F : ℂ) ^ Fintype.card σ =
        (Fintype.card F : ℂ) ^ (Fintype.card σ - (quadPolarMatrix P).rank) *
          (Fintype.card F : ℂ) ^ (quadPolarMatrix P).rank := by
      rw [← pow_add, Nat.sub_add_cancel hr_le]
    rw [hpow]
    field_simp [hq, pow_ne_zero _ hq]
  · rintro ⟨y, hy, hne⟩
    have hχ : χK ≠ 1 := fun h ↦ hne (htriv.mp h y hy)
    apply Complex.ofReal_injective
    rw [hsq]
    simp [hχ]

/-- Whenever a quadratic polynomial `P` (`P.totalDegree ≤ 2`) has nonzero bias, its bias norm
equals `|F| ^ (-rank (quadPolarMatrix P) / 2)`. -/
theorem norm_polyBias_of_totalDegree_le_two_ne_zero {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [Field F] [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {P : MvPolynomial σ F} (hP : P.totalDegree ≤ 2) (hne : polyBias ψ P ≠ 0) :
    ‖polyBias ψ P‖ =
      (Fintype.card F : ℝ) ^ (-((quadPolarMatrix P).rank : ℝ) / 2) := by
  classical
  have hbranch := norm_polyBias_sq_of_totalDegree_le_two hψ hP
  have hpos : 0 < ‖polyBias ψ P‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  by_cases hcond : ∀ y ∈ LinearMap.ker (quadPolarMatrix P).mulVecLin,
      ψ (MvPolynomial.eval y P - MvPolynomial.eval 0 P) = 1
  · have hsq := hbranch.1 hcond
    have hq0 : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
    have hpow : ((Fintype.card F : ℝ) ^ (-((quadPolarMatrix P).rank : ℝ) / 2)) ^ 2 =
        ((Fintype.card F : ℝ) ^ (quadPolarMatrix P).rank)⁻¹ := by
      have hexp : (-((quadPolarMatrix P).rank : ℝ) / 2) * (2 : ℕ) =
          -((quadPolarMatrix P).rank : ℝ) := by norm_num
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0, hexp, Real.rpow_neg hq0, Real.rpow_natCast]
    rw [← hpow] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg hq0 _)).mp hsq
  · push Not at hcond
    have hsq := hbranch.2 hcond
    linarith

/-- In odd characteristic (`ringChar F ≠ 2`), every homogeneous degree-`2` polynomial `P` has
`‖polyBias ψ P‖ = |F| ^ (-rank (quadPolarMatrix P) / 2)` unconditionally. -/
theorem norm_polyBias_homogeneous_two_of_char_ne_two {σ F : Type*} [Fintype σ] [DecidableEq σ]
    [Field F] [Fintype F] (h2 : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {P : MvPolynomial σ F} (hP : P.IsHomogeneous 2) :
    ‖polyBias ψ P‖ =
      (Fintype.card F : ℝ) ^ (-((quadPolarMatrix P).rank : ℝ) / 2) := by
  classical
  have hdeg : P.totalDegree ≤ 2 := hP.totalDegree_le
  have hcond : ∀ y ∈ LinearMap.ker (quadPolarMatrix P).mulVecLin,
      ψ (MvPolynomial.eval y P - MvPolynomial.eval 0 P) = 1 := by
    intro y hy
    have hpol := eval_polar_eq_dotProduct_quadPolarMatrix hdeg y y
    have hsym : y + y = (2 : F) • y := (two_smul F y).symm
    have hev2 : MvPolynomial.eval ((2 : F) • y) P = (2 : F) ^ 2 * MvPolynomial.eval y P :=
      hP.eval_smul 2 y
    have hev0 : MvPolynomial.eval (0 : σ → F) P = 0 := by
      have := hP.eval_smul 0 y
      simpa using this
    have hy0 : quadPolarMatrix P *ᵥ y = 0 := hy
    rw [hsym, hev2, hev0, hy0, dotProduct_zero] at hpol
    have h2mul : (2 : F) * MvPolynomial.eval y P = 0 := by linear_combination hpol
    have h2F : (2 : F) ≠ 0 := by
      intro h
      have hchar : ringChar F ∣ 2 := by
        rw [← CharP.cast_eq_zero_iff F (ringChar F) 2]
        simpa using h
      have hp := CharP.char_is_prime F (ringChar F)
      have := (Nat.dvd_prime Nat.prime_two).mp hchar
      rcases this with h1 | h2'
      · exact hp.ne_one h1
      · exact h2 h2'
    have hev_y : MvPolynomial.eval y P = 0 := (mul_eq_zero.mp h2mul).resolve_left h2F
    rw [hev_y, hev0, sub_zero, AddChar.map_zero_eq_one]
  have hsq : ‖polyBias ψ P‖ ^ 2 = ((Fintype.card F : ℝ) ^ (quadPolarMatrix P).rank)⁻¹ :=
    (norm_polyBias_sq_of_totalDegree_le_two hψ hdeg).1 hcond
  have hq0 : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have hpow : ((Fintype.card F : ℝ) ^ (-((quadPolarMatrix P).rank : ℝ) / 2)) ^ 2 =
      ((Fintype.card F : ℝ) ^ (quadPolarMatrix P).rank)⁻¹ := by
    have hexp : (-((quadPolarMatrix P).rank : ℝ) / 2) * (2 : ℕ) =
        -((quadPolarMatrix P).rank : ℝ) := by norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0, hexp, Real.rpow_neg hq0, Real.rpow_natCast]
  rw [← hpow] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg hq0 _)).mp hsq

end BilinearAndQuadratic

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete bilinear-form witness on `ZMod 3`: for `A = 1 : Matrix (Fin 1) (Fin 1) (ZMod 3)`,
the bias of `X (inl 0) * X (inr 0)` with respect to `ZMod.stdAddChar` is `1 / 3`. -/
example :
    polyBias (ZMod.stdAddChar (N := 3))
      (bilinearMvPoly (1 : Matrix (Fin 1) (Fin 1) (ZMod 3))) = (3 : ℂ)⁻¹ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hne : (ZMod.stdAddChar (N := 3) : AddChar (ZMod 3) ℂ) ≠ 1 := by
    intro h
    have hstd := AddChar.FiniteField.stdAddChar_ne_one (ZMod 3)
    apply hstd
    ext x
    rw [AddChar.FiniteField.stdAddChar_zmod_apply, h]
  have h := polyBias_bilinearMvPoly_eq hne (1 : Matrix (Fin 1) (Fin 1) (ZMod 3))
  simpa using h

end Witnesses

end PaperLib.Combinatorics.PolynomialRank
