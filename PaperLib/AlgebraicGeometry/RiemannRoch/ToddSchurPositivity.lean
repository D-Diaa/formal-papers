/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import PaperLib.AlgebraicGeometry.RiemannRoch.ToddPolynomial
public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hirzebruch Todd Polynomials, Schur Positivity, and Miyaoka–Yau Inequalities

This module develops, under standard Lean axioms, the algebraic theory of weight-$4$ Schur
polynomials, signed Hirzebruch Todd polynomials and dimension-indexed Todd genera through
dimension $4$, formal Taylor inversion of the single-root Todd series modulo $x^5$, the truncated
Hirzebruch $\chi_y$-genus integrand factor, degree-$4$ cotangent and tangent algebraic
decompositions of $\mathrm{td}_4$, nonnegative-root elementary symmetric and Schur positivity
bounds via `AlgebraicTopology.chernClass`, the Miyaoka–Yau Chern number inequality, strict
positivity of the signed Todd genus in dimensions $1 \le n \le 4$ and of the tangent Todd
polynomial on fourfolds, and sharpness counterexamples.

## Main definitions

* `PaperLib.AlgebraicGeometry.schurPoly211`, `PaperLib.AlgebraicGeometry.schurPoly22`:
  weight-$4$ Schur polynomials $S_{(2,1,1)}(c_1, c_3, c_4) = c_1 c_3 - c_4$ and
  $S_{(2,2)}(c_1, c_2, c_3) = c_2^2 - c_1 c_3$.
* `PaperLib.AlgebraicGeometry.signedToddPoly1`, `PaperLib.AlgebraicGeometry.signedToddPoly2`,
  `PaperLib.AlgebraicGeometry.signedToddPoly3`, `PaperLib.AlgebraicGeometry.signedToddPoly4`:
  signed Hirzebruch Todd polynomials $\widetilde{\mathrm{td}}_n = (-1)^n \mathrm{td}_n$ in
  degrees $1 \le n \le 4$.
* `PaperLib.AlgebraicGeometry.toddGenus`, `PaperLib.AlgebraicGeometry.signedToddGenus`:
  dimension-indexed Todd and signed Todd genera agreeing with $\mathrm{td}_n$ and
  $(-1)^n \mathrm{td}_n$ for $0 \le n \le 4$ and vanishing for $n > 4$.
* `PaperLib.AlgebraicGeometry.toddFactorDegFour`,
  `PaperLib.AlgebraicGeometry.invToddFactorDegFour`,
  `PaperLib.AlgebraicGeometry.hirzebruchChiYFactorDegFour`: degree-$4$ Taylor truncations of
  $\frac{x}{1 - e^{-x}}$, $\frac{1 - e^{-x}}{x}$, and the Hirzebruch $\chi_y$-genus integrand
  factor.
* `PaperLib.AlgebraicGeometry.SatisfiesMiyaokaYauInequality`: the numerical Miyaoka–Yau Chern
  number inequality in dimension $n \ge 2$.

## Main results

* `PaperLib.AlgebraicGeometry.schurPoly22_add_schurPoly211`,
  `PaperLib.AlgebraicGeometry.sq_nonneg_of_schurPoly22_nonneg_of_schurPoly211_nonneg`: Pieri
  decomposition $S_{(2,2)} + S_{(2,1,1)} + c_4 = c_2^2$ and its ordered-ring consequence.
* `PaperLib.AlgebraicGeometry.invToddFactorDegFour_mul_toddFactorDegFour_eq`,
  `PaperLib.AlgebraicGeometry.hirzebruchChiYFactorDegFour_eq_mul_truncChernChar`: Taylor
  inversion modulo $x^5$ and identification with `truncChernChar 4 (-x)`.
* `PaperLib.AlgebraicGeometry.toddPoly4_eq_cotangent_decomp`,
  `PaperLib.AlgebraicGeometry.toddPoly4_eq_tangent_decomp`: cotangent and tangent algebraic
  decompositions of $\mathrm{td}_4$ (and their signed counterparts).
* `PaperLib.AlgebraicGeometry.chernClass_nonneg_of_nonneg`,
  `PaperLib.AlgebraicGeometry.chernClass_fin_four_two_le_pow`,
  `PaperLib.AlgebraicGeometry.chernClass_fin_four_three_le_pow`,
  `PaperLib.AlgebraicGeometry.chernClass_fin_four_four_le_pow`,
  `PaperLib.AlgebraicGeometry.schurPoly211_chernClass_fin_four_nonneg`,
  `PaperLib.AlgebraicGeometry.schurPoly22_chernClass_fin_four_nonneg`: elementary symmetric
  and weight-$4$ Schur positivity bounds for nonnegative formal Chern roots.
* `PaperLib.AlgebraicGeometry.signedToddPoly1_pos`,
  `PaperLib.AlgebraicGeometry.toddPoly2_ge_of_miyaokaYau`,
  `PaperLib.AlgebraicGeometry.signedToddPoly2_pos`,
  `PaperLib.AlgebraicGeometry.signedToddPoly3_ge_of_miyaokaYau`,
  `PaperLib.AlgebraicGeometry.signedToddPoly3_pos`,
  `PaperLib.AlgebraicGeometry.toddPoly4_ge_mul_of_miyaokaYau`,
  `PaperLib.AlgebraicGeometry.toddPoly4_ge_pow_of_miyaokaYau`,
  `PaperLib.AlgebraicGeometry.signedToddPoly4_pos`,
  `PaperLib.AlgebraicGeometry.signedToddGenus_pos_of_le_four`: strict positivity of the signed
  Todd genus in dimensions $1 \le n \le 4$ under Miyaoka–Yau and Schur nonnegativity.
* `PaperLib.AlgebraicGeometry.toddPoly4_ge_of_tangent_bounds`,
  `PaperLib.AlgebraicGeometry.toddPoly4_pos_of_tangent_bounds`: degree-$4$ tangent Todd
  positivity.
* `PaperLib.AlgebraicGeometry.exists_toddPoly4_neg_of_miyaokaYau_without_schur`,
  `PaperLib.AlgebraicGeometry.exists_signedToddPoly2_neg_without_miyaokaYau`: sharpness
  counterexamples for the Schur and Miyaoka–Yau hypotheses.

## References

* F. Hirzebruch, *Topological Methods in Algebraic Geometry*, Springer, 1966,
  `doi:10.1007/978-3-662-30697-0`.
* J. A. Todd, *The Arithmetical Invariants of Algebraic Loci*, Proc. London Math. Soc. (2)
  **43** (1938), 190–225, `doi:10.1112/plms/s2-43.3.190`.
* M. F. Atiyah and F. Hirzebruch, *Riemann–Roch theorems for differentiable manifolds*, Bull.
  Amer. Math. Soc. **65** (1959), 276–281, `doi:10.1090/s0002-9904-1959-10344-x`.
* Y. Miyaoka, *On the Chern numbers of surfaces of general type*, Invent. Math. **42** (1977),
  225–237, `doi:10.1007/bf01389789`.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press,
  1995, `doi:10.1093/oso/9780198534891.001.0001`.
-/

public section

open AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

section SchurPolynomials

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The weight-$4$ Schur polynomial $S_{(2,1,1)}(c_1, c_3, c_4) = c_1 c_3 - c_4$ in a commutative
ring $A$. -/
@[expose] def schurPoly211 (c₁ c₃ c₄ : A) : A := c₁ * c₃ - c₄

/-- The weight-$4$ Schur polynomial $S_{(2,2)}(c_1, c_2, c_3) = c_2^2 - c_1 c_3$ in a commutative
ring $A$. -/
@[expose] def schurPoly22 (c₁ c₂ c₃ : A) : A := c₂ ^ 2 - c₁ * c₃

/-- Definitional unfolding of `schurPoly211`. -/
theorem schurPoly211_def (c₁ c₃ c₄ : A) : schurPoly211 c₁ c₃ c₄ = c₁ * c₃ - c₄ := rfl

/-- Definitional unfolding of `schurPoly22`. -/
theorem schurPoly22_def (c₁ c₂ c₃ : A) :
    schurPoly22 c₁ c₂ c₃ = c₂ ^ 2 - c₁ * c₃ := rfl

/-- Vanishing of `schurPoly211` at `(0, 0, 0)`. -/
@[simp, grind =] theorem schurPoly211_zero : schurPoly211 (0 : A) 0 0 = 0 := by
  simp [schurPoly211_def]

/-- Vanishing of `schurPoly22` at `(0, 0, 0)`. -/
@[simp, grind =] theorem schurPoly22_zero : schurPoly22 (0 : A) 0 0 = 0 := by
  simp [schurPoly22_def]

/-- Functoriality of `schurPoly211` under ring homomorphisms. -/
@[simp, grind =] theorem map_schurPoly211 (f : A →+* B) (c₁ c₃ c₄ : A) :
    f (schurPoly211 c₁ c₃ c₄) = schurPoly211 (f c₁) (f c₃) (f c₄) := by simp [schurPoly211_def]

/-- Functoriality of `schurPoly22` under ring homomorphisms. -/
@[simp, grind =] theorem map_schurPoly22 (f : A →+* B) (c₁ c₂ c₃ : A) :
    f (schurPoly22 c₁ c₂ c₃) = schurPoly22 (f c₁) (f c₂) (f c₃) := by
  simp [schurPoly22_def]

/-- Dual-bundle sign invariance of $S_{(2,1,1)}$ under $(c_1, c_3, c_4) \mapsto (-c_1, -c_3, c_4)$.
-/
@[simp, grind =] theorem schurPoly211_neg_odd (c₁ c₃ c₄ : A) :
    schurPoly211 (-c₁) (-c₃) c₄ = schurPoly211 c₁ c₃ c₄ := by simp [schurPoly211_def]

/-- Dual-bundle sign invariance of $S_{(2,2)}$ under
$(c_1, c_2, c_3) \mapsto (-c_1, c_2, -c_3)$. -/
@[simp, grind =] theorem schurPoly22_neg_odd (c₁ c₂ c₃ : A) :
    schurPoly22 (-c₁) c₂ (-c₃) = schurPoly22 c₁ c₂ c₃ := by simp [schurPoly22_def]

/-- Pieri decomposition $S_{(2,2)}(c_1, c_2, c_3) + S_{(2,1,1)}(c_1, c_3, c_4) + c_4 = c_2^2$ in
any commutative ring $A$. -/
theorem schurPoly22_add_schurPoly211 (c₁ c₂ c₃ c₄ : A) :
    schurPoly22 c₁ c₂ c₃ + schurPoly211 c₁ c₃ c₄ + c₄ = c₂ ^ 2 := by
  rw [schurPoly22_def, schurPoly211_def]; ring

end SchurPolynomials

section OrderedSchurPolynomials

variable {A : Type*} [CommRing A] [PartialOrder A] [IsOrderedRing A]

/-- Nonnegativity of $S_{(2,1,1)}(c_1, c_3, c_4)$ is equivalent to $c_4 \le c_1 c_3$. -/
theorem schurPoly211_nonneg_iff {c₁ c₃ c₄ : A} :
    0 ≤ schurPoly211 c₁ c₃ c₄ ↔ c₄ ≤ c₁ * c₃ := by
  rw [schurPoly211_def, sub_nonneg]

/-- Nonnegativity of $S_{(2,2)}(c_1, c_2, c_3)$ is equivalent to $c_1 c_3 \le c_2^2$. -/
theorem schurPoly22_nonneg_iff {c₁ c₂ c₃ : A} :
    0 ≤ schurPoly22 c₁ c₂ c₃ ↔ c₁ * c₃ ≤ c₂ ^ 2 := by
  rw [schurPoly22_def, sub_nonneg]

/-- In any ordered commutative ring $A$, nonnegativity of $S_{(2,2)}(c_1, c_2, c_3)$,
$S_{(2,1,1)}(c_1, c_3, c_4)$, and $c_4$ implies $0 \le c_2^2$. -/
theorem sq_nonneg_of_schurPoly22_nonneg_of_schurPoly211_nonneg {c₁ c₂ c₃ c₄ : A}
    (h22 : 0 ≤ schurPoly22 c₁ c₂ c₃) (h211 : 0 ≤ schurPoly211 c₁ c₃ c₄) (hc₄ : 0 ≤ c₄) :
    0 ≤ c₂ ^ 2 := by
  rw [← schurPoly22_add_schurPoly211 c₁ c₂ c₃ c₄]
  exact add_nonneg (add_nonneg h22 h211) hc₄

end OrderedSchurPolynomials

section SignedToddAndTaylorSeries

variable {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

/-- The signed degree-$1$ Hirzebruch Todd polynomial
$\widetilde{\mathrm{td}}_1(c_1) = -\mathrm{td}_1(c_1)$. -/
@[expose] def signedToddPoly1 (c₁ : A) : A := -toddPoly1 c₁

/-- The signed degree-$2$ Hirzebruch Todd polynomial
$\widetilde{\mathrm{td}}_2(c_1, c_2) = \mathrm{td}_2(c_1, c_2)$. -/
@[expose] def signedToddPoly2 (c₁ c₂ : A) : A := toddPoly2 c₁ c₂

/-- The signed degree-$3$ Hirzebruch Todd polynomial
$\widetilde{\mathrm{td}}_3(c_1, c_2) = -\mathrm{td}_3(c_1, c_2)$. -/
@[expose] def signedToddPoly3 (c₁ c₂ : A) : A := -toddPoly3 c₁ c₂

/-- The signed degree-$4$ Hirzebruch Todd polynomial
$\widetilde{\mathrm{td}}_4(c_1, c_2, c_3, c_4) = \mathrm{td}_4(c_1, c_2, c_3, c_4)$. -/
@[expose] def signedToddPoly4 (c₁ c₂ c₃ c₄ : A) : A := toddPoly4 c₁ c₂ c₃ c₄

/-- Definitional unfolding of `signedToddPoly1`. -/
theorem signedToddPoly1_def (c₁ : A) : signedToddPoly1 c₁ = -toddPoly1 c₁ := rfl

/-- Definitional unfolding of `signedToddPoly2`. -/
theorem signedToddPoly2_def (c₁ c₂ : A) : signedToddPoly2 c₁ c₂ = toddPoly2 c₁ c₂ := rfl

/-- Definitional unfolding of `signedToddPoly3`. -/
theorem signedToddPoly3_def (c₁ c₂ : A) : signedToddPoly3 c₁ c₂ = -toddPoly3 c₁ c₂ := rfl

/-- Definitional unfolding of `signedToddPoly4`. -/
theorem signedToddPoly4_def (c₁ c₂ c₃ c₄ : A) :
    signedToddPoly4 c₁ c₂ c₃ c₄ = toddPoly4 c₁ c₂ c₃ c₄ := rfl

/-- Explicit rational-scaling form $\widetilde{\mathrm{td}}_1(c_1) = \frac{1}{2} (-c_1)$. -/
theorem signedToddPoly1_eq_smul_neg (c₁ : A) : signedToddPoly1 c₁ = (1 / 2 : ℚ) • (-c₁) := by
  rw [signedToddPoly1_def, toddPoly1_def, smul_neg]

/-- Explicit rational-scaling form
$\widetilde{\mathrm{td}}_2(c_1, c_2) = \frac{1}{12}(c_1^2 + c_2)$. -/
theorem signedToddPoly2_eq_smul (c₁ c₂ : A) :
    signedToddPoly2 c₁ c₂ = (1 / 12 : ℚ) • (c₁ ^ 2 + c₂) :=
  toddPoly2_def c₁ c₂

/-- Explicit rational-scaling form
$\widetilde{\mathrm{td}}_3(c_1, c_2) = \frac{1}{24}((-c_1) c_2)$. -/
theorem signedToddPoly3_eq_smul_neg (c₁ c₂ : A) :
    signedToddPoly3 c₁ c₂ = (1 / 24 : ℚ) • ((-c₁) * c₂) := by
  rw [signedToddPoly3_def, toddPoly3_def, neg_mul, smul_neg]

/-- Explicit rational-scaling form of $\widetilde{\mathrm{td}}_4(c_1, c_2, c_3, c_4)$. -/
theorem signedToddPoly4_eq_smul (c₁ c₂ c₃ c₄ : A) :
    signedToddPoly4 c₁ c₂ c₃ c₄ =
      (1 / 720 : ℚ) • (-c₁ ^ 4 + 4 • (c₁ ^ 2 * c₂) + 3 • c₂ ^ 2 + c₁ * c₃ - c₄) :=
  toddPoly4_def c₁ c₂ c₃ c₄

/-- Vanishing of `signedToddPoly1` at `0`. -/
@[simp, grind =] theorem signedToddPoly1_zero : signedToddPoly1 (0 : A) = 0 := by
  simp [signedToddPoly1_def]

/-- Vanishing of `signedToddPoly2` at `(0, 0)`. -/
@[simp, grind =] theorem signedToddPoly2_zero : signedToddPoly2 (0 : A) 0 = 0 := by
  simp [signedToddPoly2_def]

/-- Vanishing of `signedToddPoly3` when the first Chern class is `0`. -/
@[simp, grind =] theorem signedToddPoly3_zero_left (c₂ : A) : signedToddPoly3 (0 : A) c₂ = 0 := by
  simp [signedToddPoly3_def]

/-- Vanishing of `signedToddPoly3` when the second Chern class is `0`. -/
@[simp, grind =] theorem signedToddPoly3_zero_right (c₁ : A) : signedToddPoly3 c₁ (0 : A) = 0 := by
  simp [signedToddPoly3_def]

/-- Vanishing of `signedToddPoly4` at `(0, 0, 0, 0)`. -/
@[simp, grind =] theorem signedToddPoly4_zero : signedToddPoly4 (0 : A) 0 0 0 = 0 := by
  simp [signedToddPoly4_def]

/-- Functoriality of `signedToddPoly1` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_signedToddPoly1 (φ : A →ₐ[ℚ] B) (c₁ : A) :
    φ (signedToddPoly1 c₁) = signedToddPoly1 (φ c₁) := by simp [signedToddPoly1_def]

/-- Functoriality of `signedToddPoly2` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_signedToddPoly2 (φ : A →ₐ[ℚ] B) (c₁ c₂ : A) :
    φ (signedToddPoly2 c₁ c₂) = signedToddPoly2 (φ c₁) (φ c₂) := by simp [signedToddPoly2_def]

/-- Functoriality of `signedToddPoly3` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_signedToddPoly3 (φ : A →ₐ[ℚ] B) (c₁ c₂ : A) :
    φ (signedToddPoly3 c₁ c₂) = signedToddPoly3 (φ c₁) (φ c₂) := by simp [signedToddPoly3_def]

/-- Functoriality of `signedToddPoly4` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_signedToddPoly4 (φ : A →ₐ[ℚ] B) (c₁ c₂ c₃ c₄ : A) :
    φ (signedToddPoly4 c₁ c₂ c₃ c₄) = signedToddPoly4 (φ c₁) (φ c₂) (φ c₃) (φ c₄) := by
  simp [signedToddPoly4_def]

/-- Dual-bundle evaluation $\mathrm{td}_1(-c_1) = \widetilde{\mathrm{td}}_1(c_1)$. -/
theorem toddPoly1_neg (c₁ : A) : toddPoly1 (-c₁) = signedToddPoly1 c₁ := by
  rw [signedToddPoly1_eq_smul_neg, toddPoly1_def]

/-- Dual-bundle evaluation $\mathrm{td}_2(-c_1, c_2) = \widetilde{\mathrm{td}}_2(c_1, c_2)$. -/
theorem toddPoly2_neg_left (c₁ c₂ : A) : toddPoly2 (-c₁) c₂ = signedToddPoly2 c₁ c₂ := by
  rw [signedToddPoly2_def, toddPoly2_def, toddPoly2_def, neg_sq]

/-- Dual-bundle evaluation $\mathrm{td}_3(-c_1, c_2) = \widetilde{\mathrm{td}}_3(c_1, c_2)$. -/
theorem toddPoly3_neg_left (c₁ c₂ : A) : toddPoly3 (-c₁) c₂ = signedToddPoly3 c₁ c₂ := by
  rw [signedToddPoly3_eq_smul_neg, toddPoly3_def]

/-- Dual-bundle evaluation
$\mathrm{td}_4(-c_1, c_2, -c_3, c_4) = \widetilde{\mathrm{td}}_4(c_1, c_2, c_3, c_4)$. -/
theorem toddPoly4_neg_odd (c₁ c₂ c₃ c₄ : A) :
    toddPoly4 (-c₁) c₂ (-c₃) c₄ = signedToddPoly4 c₁ c₂ c₃ c₄ := by
  rw [signedToddPoly4_def, toddPoly4_def, toddPoly4_def]; congr 1; simp only [nsmul_eq_mul]; ring

/-- Unified dimension-indexed Hirzebruch Todd genus $\mathrm{Td}(n; c_1, c_2, c_3, c_4)$ agreeing
with `toddPoly0` through `toddPoly4` for $n \le 4$ and vanishing for $n > 4$. -/
@[expose] def toddGenus (n : ℕ) (c₁ c₂ c₃ c₄ : A) : A :=
  match n with
  | 0 => toddPoly0 A | 1 => toddPoly1 c₁ | 2 => toddPoly2 c₁ c₂
  | 3 => toddPoly3 c₁ c₂ | 4 => toddPoly4 c₁ c₂ c₃ c₄ | _ + 5 => 0

/-- Unified dimension-indexed signed Hirzebruch Todd genus
$\widetilde{\mathrm{Td}}(n; c_1, c_2, c_3, c_4) = (-1)^n \mathrm{Td}(n; c_1, c_2, c_3, c_4)$. -/
@[expose] def signedToddGenus (n : ℕ) (c₁ c₂ c₃ c₄ : A) : A :=
  ((-1 : ℚ) ^ n) • toddGenus n c₁ c₂ c₃ c₄

/-- Definitional unfolding of `toddGenus`. -/
theorem toddGenus_def (n : ℕ) (c₁ c₂ c₃ c₄ : A) :
    toddGenus n c₁ c₂ c₃ c₄ =
      match n with
      | 0 => toddPoly0 A | 1 => toddPoly1 c₁ | 2 => toddPoly2 c₁ c₂
      | 3 => toddPoly3 c₁ c₂ | 4 => toddPoly4 c₁ c₂ c₃ c₄ | _ + 5 => 0 := rfl

/-- Definitional unfolding of `signedToddGenus`. -/
theorem signedToddGenus_def (n : ℕ) (c₁ c₂ c₃ c₄ : A) :
    signedToddGenus n c₁ c₂ c₃ c₄ = ((-1 : ℚ) ^ n) • toddGenus n c₁ c₂ c₃ c₄ := rfl

/-- Evaluation of `toddGenus` in dimension $0$ equals `1`. -/
@[simp, grind =] theorem toddGenus_zero (c₁ c₂ c₃ c₄ : A) : toddGenus 0 c₁ c₂ c₃ c₄ = 1 := rfl

/-- Evaluation of `toddGenus` in dimension $1$ equals `toddPoly1 c₁`. -/
@[simp, grind =] theorem toddGenus_one (c₁ c₂ c₃ c₄ : A) :
    toddGenus 1 c₁ c₂ c₃ c₄ = toddPoly1 c₁ := rfl

/-- Evaluation of `toddGenus` in dimension $2$ equals `toddPoly2 c₁ c₂`. -/
@[simp, grind =] theorem toddGenus_two (c₁ c₂ c₃ c₄ : A) :
    toddGenus 2 c₁ c₂ c₃ c₄ = toddPoly2 c₁ c₂ := rfl

/-- Evaluation of `toddGenus` in dimension $3$ equals `toddPoly3 c₁ c₂`. -/
@[simp, grind =] theorem toddGenus_three (c₁ c₂ c₃ c₄ : A) :
    toddGenus 3 c₁ c₂ c₃ c₄ = toddPoly3 c₁ c₂ := rfl

/-- Evaluation of `toddGenus` in dimension $4$ equals `toddPoly4 c₁ c₂ c₃ c₄`. -/
@[simp, grind =] theorem toddGenus_four (c₁ c₂ c₃ c₄ : A) :
    toddGenus 4 c₁ c₂ c₃ c₄ = toddPoly4 c₁ c₂ c₃ c₄ := rfl

/-- Evaluation of `toddGenus` in dimensions `n + 5` equals `0`. -/
@[simp, grind =] theorem toddGenus_add_five (n : ℕ) (c₁ c₂ c₃ c₄ : A) :
    toddGenus (n + 5) c₁ c₂ c₃ c₄ = 0 := rfl

/-- The unified Todd genus vanishes in dimensions $n > 4$. -/
theorem toddGenus_eq_zero_of_four_lt {n : ℕ} (hn : 4 < n) (c₁ c₂ c₃ c₄ : A) :
    toddGenus n c₁ c₂ c₃ c₄ = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  exact toddGenus_add_five k c₁ c₂ c₃ c₄

/-- Evaluation of `signedToddGenus` in dimension $0$ equals `1`. -/
@[simp, grind =] theorem signedToddGenus_zero (c₁ c₂ c₃ c₄ : A) :
    signedToddGenus 0 c₁ c₂ c₃ c₄ = 1 := by simp [signedToddGenus_def]

/-- Evaluation of `signedToddGenus` in dimension $1$ equals `signedToddPoly1 c₁`. -/
@[simp, grind =] theorem signedToddGenus_one (c₁ c₂ c₃ c₄ : A) :
    signedToddGenus 1 c₁ c₂ c₃ c₄ = signedToddPoly1 c₁ := by
  simp [signedToddGenus_def, signedToddPoly1_def]

/-- Evaluation of `signedToddGenus` in dimension $2$ equals `signedToddPoly2 c₁ c₂`. -/
@[simp, grind =] theorem signedToddGenus_two (c₁ c₂ c₃ c₄ : A) :
    signedToddGenus 2 c₁ c₂ c₃ c₄ = signedToddPoly2 c₁ c₂ := by
  simp [signedToddGenus_def, signedToddPoly2_def]

/-- Evaluation of `signedToddGenus` in dimension $3$ equals `signedToddPoly3 c₁ c₂`. -/
@[simp, grind =] theorem signedToddGenus_three (c₁ c₂ c₃ c₄ : A) :
    signedToddGenus 3 c₁ c₂ c₃ c₄ = signedToddPoly3 c₁ c₂ := by
  rw [signedToddGenus_def, toddGenus_three, signedToddPoly3_def]; norm_num

/-- Evaluation of `signedToddGenus` in dimension $4$ equals `signedToddPoly4 c₁ c₂ c₃ c₄`. -/
@[simp, grind =] theorem signedToddGenus_four (c₁ c₂ c₃ c₄ : A) :
    signedToddGenus 4 c₁ c₂ c₃ c₄ = signedToddPoly4 c₁ c₂ c₃ c₄ := by
  rw [signedToddGenus_def, toddGenus_four, signedToddPoly4_def]; norm_num

/-- Evaluation of `signedToddGenus` in dimensions `n + 5` equals `0`. -/
@[simp, grind =] theorem signedToddGenus_add_five (n : ℕ) (c₁ c₂ c₃ c₄ : A) :
    signedToddGenus (n + 5) c₁ c₂ c₃ c₄ = 0 := by simp [signedToddGenus_def]

/-- The unified signed Todd genus vanishes in dimensions $n > 4$. -/
theorem signedToddGenus_eq_zero_of_four_lt {n : ℕ} (hn : 4 < n) (c₁ c₂ c₃ c₄ : A) :
    signedToddGenus n c₁ c₂ c₃ c₄ = 0 := by
  rw [signedToddGenus_def, toddGenus_eq_zero_of_four_lt hn, smul_zero]

/-- Functoriality of `toddGenus` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_toddGenus (φ : A →ₐ[ℚ] B) (n : ℕ) (c₁ c₂ c₃ c₄ : A) :
    φ (toddGenus n c₁ c₂ c₃ c₄) = toddGenus n (φ c₁) (φ c₂) (φ c₃) (φ c₄) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp

/-- Functoriality of `signedToddGenus` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_signedToddGenus (φ : A →ₐ[ℚ] B) (n : ℕ) (c₁ c₂ c₃ c₄ : A) :
    φ (signedToddGenus n c₁ c₂ c₃ c₄) = signedToddGenus n (φ c₁) (φ c₂) (φ c₃) (φ c₄) := by
  simp [signedToddGenus_def]

/-- Degree-$4$ Taylor polynomial
$\mathrm{td}_4(x) = 1 + \frac{1}{2} x + \frac{1}{12} x^2 - \frac{1}{720} x^4$ of the single-root
Todd series $\frac{x}{1 - e^{-x}}$ in a commutative $\mathbb{Q}$-algebra $A$. -/
@[expose] def toddFactorDegFour (x : A) : A :=
  1 + (1 / 2 : ℚ) • x + (1 / 12 : ℚ) • x ^ 2 - (1 / 720 : ℚ) • x ^ 4

/-- Degree-$4$ Taylor polynomial
$q_4(x) = 1 - \frac{1}{2} x + \frac{1}{6} x^2 - \frac{1}{24} x^3 + \frac{1}{120} x^4$ of
$\frac{1 - e^{-x}}{x}$ in a commutative $\mathbb{Q}$-algebra $A$. -/
@[expose] def invToddFactorDegFour (x : A) : A :=
  1 - (1 / 2 : ℚ) • x + (1 / 6 : ℚ) • x ^ 2 - (1 / 24 : ℚ) • x ^ 3 + (1 / 120 : ℚ) • x ^ 4

/-- Truncated Hirzebruch $\chi_y$-genus integrand factor
$\mathrm{td}_4(x)\bigl(1 + y \exp_{\le 4}(-x)\bigr)$ in a commutative $\mathbb{Q}$-algebra $A$. -/
@[expose] def hirzebruchChiYFactorDegFour (y x : A) : A :=
  toddFactorDegFour x *
    (1 + y * (1 - x + (1 / 2 : ℚ) • x ^ 2 - (1 / 6 : ℚ) • x ^ 3 + (1 / 24 : ℚ) • x ^ 4))

/-- Definitional unfolding of `toddFactorDegFour`. -/
theorem toddFactorDegFour_def (x : A) :
    toddFactorDegFour x =
      1 + (1 / 2 : ℚ) • x + (1 / 12 : ℚ) • x ^ 2 - (1 / 720 : ℚ) • x ^ 4 := rfl

/-- Definitional unfolding of `invToddFactorDegFour`. -/
theorem invToddFactorDegFour_def (x : A) :
    invToddFactorDegFour x =
      1 - (1 / 2 : ℚ) • x + (1 / 6 : ℚ) • x ^ 2 - (1 / 24 : ℚ) • x ^ 3 +
        (1 / 120 : ℚ) • x ^ 4 := rfl

/-- Definitional unfolding of `hirzebruchChiYFactorDegFour`. -/
theorem hirzebruchChiYFactorDegFour_def (y x : A) :
    hirzebruchChiYFactorDegFour y x =
      toddFactorDegFour x *
        (1 + y * (1 - x + (1 / 2 : ℚ) • x ^ 2 - (1 / 6 : ℚ) • x ^ 3 +
          (1 / 24 : ℚ) • x ^ 4)) := rfl

/-- Evaluation of `toddFactorDegFour` at `0` equals `1`. -/
@[simp, grind =] theorem toddFactorDegFour_zero : toddFactorDegFour (0 : A) = 1 := by
  simp [toddFactorDegFour_def]

/-- Evaluation of `invToddFactorDegFour` at `0` equals `1`. -/
@[simp, grind =] theorem invToddFactorDegFour_zero : invToddFactorDegFour (0 : A) = 1 := by
  simp [invToddFactorDegFour_def]

/-- At $y = 0$, the truncated Hirzebruch $\chi_y$-factor specializes to `toddFactorDegFour x`. -/
@[simp, grind =] theorem hirzebruchChiYFactorDegFour_zero (x : A) :
    hirzebruchChiYFactorDegFour 0 x = toddFactorDegFour x := by
  simp [hirzebruchChiYFactorDegFour_def]

/-- At $x = 0$, `hirzebruchChiYFactorDegFour y 0` evaluates to `1 + y`. -/
@[simp, grind =] theorem hirzebruchChiYFactorDegFour_zero_right (y : A) :
    hirzebruchChiYFactorDegFour y 0 = 1 + y := by simp [hirzebruchChiYFactorDegFour_def]

/-- Functoriality of `toddFactorDegFour` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_toddFactorDegFour (φ : A →ₐ[ℚ] B) (x : A) :
    φ (toddFactorDegFour x) = toddFactorDegFour (φ x) := by simp [toddFactorDegFour_def]

/-- Functoriality of `invToddFactorDegFour` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_invToddFactorDegFour (φ : A →ₐ[ℚ] B) (x : A) :
    φ (invToddFactorDegFour x) = invToddFactorDegFour (φ x) := by simp [invToddFactorDegFour_def]

/-- Functoriality of `hirzebruchChiYFactorDegFour` under `ℚ`-algebra homomorphisms. -/
@[simp, grind =] theorem map_hirzebruchChiYFactorDegFour (φ : A →ₐ[ℚ] B) (y x : A) :
    φ (hirzebruchChiYFactorDegFour y x) = hirzebruchChiYFactorDegFour (φ y) (φ x) := by
  simp [hirzebruchChiYFactorDegFour_def]

/-- Identification of the exponential factor inside `hirzebruchChiYFactorDegFour` with
`truncChernChar 4 (-x)`. -/
theorem hirzebruchChiYFactorDegFour_eq_mul_truncChernChar (y x : A) :
    hirzebruchChiYFactorDegFour y x = toddFactorDegFour x * (1 + y * truncChernChar 4 (-x)) := by
  rw [hirzebruchChiYFactorDegFour_def, truncChernChar_def]
  congr 2; congr 1
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial,
    Nat.mul_one, pow_zero, pow_one, Nat.cast_one, one_div]
  refine smul_right_injective A (show (24 : ℚ) ≠ 0 by norm_num) ?_
  simp only [smul_add, smul_sub, smul_smul]
  norm_num; simp only [Algebra.smul_def, map_ofNat]; ring

/-- Explicit Taylor series inversion modulo $x^5$ in any commutative $\mathbb{Q}$-algebra $A$:
$q_4(x) \cdot \mathrm{td}_4(x) = 1 + x^5 \bigl(\frac{1}{720} + \frac{1}{2160} x +
\frac{1}{17280} x^2 - \frac{1}{86400} x^3\bigr)$. -/
theorem invToddFactorDegFour_mul_toddFactorDegFour_eq (x : A) :
    invToddFactorDegFour x * toddFactorDegFour x =
      1 + x ^ 5 * ((1 / 720 : ℚ) • (1 : A) + (1 / 2160 : ℚ) • x +
        (1 / 17280 : ℚ) • x ^ 2 - (1 / 86400 : ℚ) • x ^ 3) := by
  refine smul_right_injective A (show (86400 : ℚ) ≠ 0 by norm_num) ?_
  have hmul : (86400 : ℚ) • (invToddFactorDegFour x * toddFactorDegFour x) =
      ((120 : ℚ) • invToddFactorDegFour x) * ((720 : ℚ) • toddFactorDegFour x) := by
    rw [smul_mul_smul_comm]; norm_num
  dsimp only
  rw [hmul, invToddFactorDegFour_def, toddFactorDegFour_def]
  simp only [smul_add, smul_sub, ← mul_smul_comm, smul_smul]
  norm_num; simp only [Algebra.smul_def, map_ofNat]; ring

end SignedToddAndTaylorSeries

section DegreeFourDecompositions

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Cotangent-bundle algebraic decomposition of $\mathrm{td}_4(c_1, c_2, c_3, c_4)$ in any
commutative $\mathbb{Q}$-algebra $A$:
$$\mathrm{td}_4(c_1, c_2, c_3, c_4) = \frac{1}{720}\Bigl(S_{(2,1,1)}(c_1, c_3, c_4) + 3 c_2^2 +
\frac{1}{2}(5 c_1^2 c_2 - 2 c_1^4) + \frac{3}{2}(c_1^2 c_2)\Bigr).$$ -/
theorem toddPoly4_eq_cotangent_decomp (c₁ c₂ c₃ c₄ : A) :
    toddPoly4 c₁ c₂ c₃ c₄ =
      (1 / 720 : ℚ) • (schurPoly211 c₁ c₃ c₄ + 3 * c₂ ^ 2 +
        (1 / 2 : ℚ) • (5 * c₁ ^ 2 * c₂ - 2 * c₁ ^ 4) + (3 / 2 : ℚ) • (c₁ ^ 2 * c₂)) := by
  rw [toddPoly4_def, schurPoly211_def]; congr 1
  refine smul_right_injective A (show (2 : ℚ) ≠ 0 by norm_num) ?_
  simp only [smul_add, smul_sub, smul_smul, ← Nat.cast_smul_eq_nsmul ℚ]
  norm_num; simp only [Algebra.smul_def, map_ofNat]; ring

/-- Cotangent-bundle algebraic decomposition of $\widetilde{\mathrm{td}}_4(c_1, c_2, c_3, c_4)$ in
any commutative $\mathbb{Q}$-algebra $A$. -/
theorem signedToddPoly4_eq_cotangent_decomp (c₁ c₂ c₃ c₄ : A) :
    signedToddPoly4 c₁ c₂ c₃ c₄ =
      (1 / 720 : ℚ) • (schurPoly211 c₁ c₃ c₄ + 3 * c₂ ^ 2 +
        (1 / 2 : ℚ) • (5 * c₁ ^ 2 * c₂ - 2 * c₁ ^ 4) + (3 / 2 : ℚ) • (c₁ ^ 2 * c₂)) := by
  rw [signedToddPoly4_def, toddPoly4_eq_cotangent_decomp]

/-- Tangent-bundle algebraic decomposition of $\mathrm{td}_4(c_1, c_2, c_3, c_4)$ in any
commutative $\mathbb{Q}$-algebra $A$:
$$\mathrm{td}_4(c_1, c_2, c_3, c_4) = \frac{1}{720}\Bigl(S_{(2,1,1)}(c_1, c_3, c_4) +
\frac{3}{4}(2 c_2 - c_1^2)^2 + \frac{7}{2} c_1^2 (2 c_2 - c_1^2) + \frac{7}{4} c_1^4\Bigr).$$ -/
theorem toddPoly4_eq_tangent_decomp (c₁ c₂ c₃ c₄ : A) :
    toddPoly4 c₁ c₂ c₃ c₄ =
      (1 / 720 : ℚ) • (schurPoly211 c₁ c₃ c₄ + (3 / 4 : ℚ) • (2 * c₂ - c₁ ^ 2) ^ 2 +
        (7 / 2 : ℚ) • (c₁ ^ 2 * (2 * c₂ - c₁ ^ 2)) + (7 / 4 : ℚ) • c₁ ^ 4) := by
  rw [toddPoly4_def, schurPoly211_def]; congr 1
  refine smul_right_injective A (show (4 : ℚ) ≠ 0 by norm_num) ?_
  simp only [smul_add, smul_sub, smul_smul, ← Nat.cast_smul_eq_nsmul ℚ]
  norm_num; simp only [Algebra.smul_def, map_ofNat]; ring

/-- Tangent-bundle algebraic decomposition of $\widetilde{\mathrm{td}}_4(c_1, c_2, c_3, c_4)$ in any
commutative $\mathbb{Q}$-algebra $A$. -/
theorem signedToddPoly4_eq_tangent_decomp (c₁ c₂ c₃ c₄ : A) :
    signedToddPoly4 c₁ c₂ c₃ c₄ =
      (1 / 720 : ℚ) • (schurPoly211 c₁ c₃ c₄ + (3 / 4 : ℚ) • (2 * c₂ - c₁ ^ 2) ^ 2 +
        (7 / 2 : ℚ) • (c₁ ^ 2 * (2 * c₂ - c₁ ^ 2)) + (7 / 4 : ℚ) • c₁ ^ 4) := by
  rw [signedToddPoly4_def, toddPoly4_eq_tangent_decomp]

end DegreeFourDecompositions

section ChernRootFormulas

open AlgebraicTopology

variable {A : Type*} [CommSemiring A]

private lemma totalChernPoly_fin_four (μ : Fin 4 → A) :
    totalChernPoly μ =
      1 + Polynomial.C (μ 0 + μ 1 + μ 2 + μ 3) * Polynomial.X +
        Polynomial.C (μ 0 * μ 1 + μ 0 * μ 2 + μ 0 * μ 3 +
          μ 1 * μ 2 + μ 1 * μ 3 + μ 2 * μ 3) * Polynomial.X ^ 2 +
        Polynomial.C (μ 0 * μ 1 * μ 2 + μ 0 * μ 1 * μ 3 +
          μ 0 * μ 2 * μ 3 + μ 1 * μ 2 * μ 3) * Polynomial.X ^ 3 +
        Polynomial.C (μ 0 * μ 1 * μ 2 * μ 3) * Polynomial.X ^ 4 := by
  rw [totalChernPoly_def, Fin.prod_univ_four]
  simp only [map_add, map_mul]
  ring

/-- Explicit $1$-st Chern class $c_1(\mu) = \mu_0 + \mu_1 + \mu_2 + \mu_3$ on $\mathrm{Fin}\,4$. -/
theorem chernClass_fin_four_one (μ : Fin 4 → A) :
    chernClass μ 1 = μ 0 + μ 1 + μ 2 + μ 3 := by
  rw [chernClass_def, totalChernPoly_fin_four]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_mul_X_pow]; simp

/-- Explicit $2$-nd Chern class $c_2(\mu) = \sum_{i < j} \mu_i \mu_j$ on $\mathrm{Fin}\,4$. -/
theorem chernClass_fin_four_two (μ : Fin 4 → A) :
    chernClass μ 2 =
      μ 0 * μ 1 + μ 0 * μ 2 + μ 0 * μ 3 + μ 1 * μ 2 + μ 1 * μ 3 + μ 2 * μ 3 := by
  rw [chernClass_def, totalChernPoly_fin_four]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_mul_X_pow]; simp

/-- Explicit $3$-rd Chern class $c_3(\mu) = \sum_{i < j < k} \mu_i \mu_j \mu_k$ on
$\mathrm{Fin}\,4$. -/
theorem chernClass_fin_four_three (μ : Fin 4 → A) :
    chernClass μ 3 =
      μ 0 * μ 1 * μ 2 + μ 0 * μ 1 * μ 3 + μ 0 * μ 2 * μ 3 + μ 1 * μ 2 * μ 3 := by
  rw [chernClass_def, totalChernPoly_fin_four]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_mul_X_pow]; simp

/-- Explicit $4$-th Chern class $c_4(\mu) = \mu_0 \mu_1 \mu_2 \mu_3$ on $\mathrm{Fin}\,4$. -/
theorem chernClass_fin_four_four (μ : Fin 4 → A) :
    chernClass μ 4 = μ 0 * μ 1 * μ 2 * μ 3 := by
  rw [chernClass_def, totalChernPoly_fin_four]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_mul_X_pow]; simp

end ChernRootFormulas

section ChernRootSchurBounds

open AlgebraicTopology

variable {A : Type*} [CommRing A] [PartialOrder A] [IsOrderedRing A]

/-- Nonnegativity of every Chern class $c_k(\mu) \ge 0$ for a finite family of nonnegative formal
roots $\mu : \iota \to A$ in an ordered commutative ring $A$. -/
theorem chernClass_nonneg_of_nonneg {ι : Type*} [Fintype ι] {μ : ι → A}
    (hμ : ∀ i, 0 ≤ μ i) (k : ℕ) : 0 ≤ chernClass μ k := by
  rw [chernClass_eq_sum_powersetCard]
  exact Finset.sum_nonneg fun t _ ↦ Finset.prod_nonneg fun i _ ↦ hμ i

/-- Upper bound $c_2(\mu) \le c_1(\mu)^2$ for four nonnegative formal roots
$\mu : \mathrm{Fin}\,4 \to A$. -/
theorem chernClass_fin_four_two_le_pow {μ : Fin 4 → A} (hμ : ∀ i, 0 ≤ μ i) :
    chernClass μ 2 ≤ chernClass μ 1 ^ 2 := by
  have hdiff : chernClass μ 1 ^ 2 - chernClass μ 2 =
      (μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2 + μ 3 ^ 2) + chernClass μ 2 := by
    rw [chernClass_fin_four_one, chernClass_fin_four_two]; ring
  refine sub_nonneg.mp ?_
  rw [hdiff]
  exact add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (pow_nonneg (hμ 0) 2) (pow_nonneg (hμ 1) 2))
      (pow_nonneg (hμ 2) 2)) (pow_nonneg (hμ 3) 2))
    (chernClass_nonneg_of_nonneg hμ 2)

/-- Upper bound $c_3(\mu) \le c_1(\mu)^3$ for four nonnegative formal roots
$\mu : \mathrm{Fin}\,4 \to A$. -/
theorem chernClass_fin_four_three_le_pow {μ : Fin 4 → A} (hμ : ∀ i, 0 ≤ μ i) :
    chernClass μ 3 ≤ chernClass μ 1 ^ 3 := by
  have h0 := hμ 0; have h1 := hμ 1; have h2 := hμ 2; have h3 := hμ 3
  have hdiff : chernClass μ 1 ^ 3 - chernClass μ 3 =
      (μ 0 ^ 3 + μ 1 ^ 3 + μ 2 ^ 3 + μ 3 ^ 3) +
        3 • (μ 0 ^ 2 * (μ 1 + μ 2 + μ 3) + μ 1 ^ 2 * (μ 0 + μ 2 + μ 3) +
          μ 2 ^ 2 * (μ 0 + μ 1 + μ 3) + μ 3 ^ 2 * (μ 0 + μ 1 + μ 2)) +
        5 • chernClass μ 3 := by
    rw [chernClass_fin_four_one, chernClass_fin_four_three]
    simp only [nsmul_eq_mul]; ring
  refine sub_nonneg.mp ?_
  rw [hdiff]
  have ht1 : 0 ≤ μ 0 ^ 3 + μ 1 ^ 3 + μ 2 ^ 3 + μ 3 ^ 3 :=
    add_nonneg (add_nonneg (add_nonneg (pow_nonneg h0 3) (pow_nonneg h1 3)) (pow_nonneg h2 3))
      (pow_nonneg h3 3)
  have ht2 : 0 ≤ μ 0 ^ 2 * (μ 1 + μ 2 + μ 3) + μ 1 ^ 2 * (μ 0 + μ 2 + μ 3) +
      μ 2 ^ 2 * (μ 0 + μ 1 + μ 3) + μ 3 ^ 2 * (μ 0 + μ 1 + μ 2) :=
    add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (pow_nonneg h0 2) (add_nonneg (add_nonneg h1 h2) h3))
      (mul_nonneg (pow_nonneg h1 2) (add_nonneg (add_nonneg h0 h2) h3)))
      (mul_nonneg (pow_nonneg h2 2) (add_nonneg (add_nonneg h0 h1) h3)))
      (mul_nonneg (pow_nonneg h3 2) (add_nonneg (add_nonneg h0 h1) h2))
  exact add_nonneg (add_nonneg ht1 (nsmul_nonneg ht2 3))
    (nsmul_nonneg (chernClass_nonneg_of_nonneg hμ 3) 5)

/-- Upper bound $c_4(\mu) \le c_1(\mu)^4$ for four nonnegative formal roots
$\mu : \mathrm{Fin}\,4 \to A$. -/
theorem chernClass_fin_four_four_le_pow {μ : Fin 4 → A} (hμ : ∀ i, 0 ≤ μ i) :
    chernClass μ 4 ≤ chernClass μ 1 ^ 4 := by
  have hc1 : 0 ≤ chernClass μ 1 := chernClass_nonneg_of_nonneg hμ 1
  have hle : ∀ i : Fin 4, μ i ≤ chernClass μ 1 := fun i ↦ by
    rw [chernClass_one_eq_sum]
    exact Finset.single_le_sum (fun j _ ↦ hμ j) (Finset.mem_univ i)
  have h01 : μ 0 * μ 1 ≤ chernClass μ 1 * chernClass μ 1 :=
    mul_le_mul (hle 0) (hle 1) (hμ 1) hc1
  have h012 : μ 0 * μ 1 * μ 2 ≤ chernClass μ 1 * chernClass μ 1 * chernClass μ 1 :=
    mul_le_mul h01 (hle 2) (hμ 2) (mul_nonneg hc1 hc1)
  have h0123 : μ 0 * μ 1 * μ 2 * μ 3 ≤
      chernClass μ 1 * chernClass μ 1 * chernClass μ 1 * chernClass μ 1 :=
    mul_le_mul h012 (hle 3) (hμ 3) (mul_nonneg (mul_nonneg hc1 hc1) hc1)
  rw [chernClass_fin_four_four]
  simpa only [pow_succ, pow_zero, one_mul] using h0123

private lemma fin_four_sq_mul_pair_sum_nonneg {μ : Fin 4 → A} (hμ : ∀ i, 0 ≤ μ i) :
    0 ≤ μ 0 ^ 2 * (μ 1 * μ 2 + μ 1 * μ 3 + μ 2 * μ 3) +
      μ 1 ^ 2 * (μ 0 * μ 2 + μ 0 * μ 3 + μ 2 * μ 3) +
      μ 2 ^ 2 * (μ 0 * μ 1 + μ 0 * μ 3 + μ 1 * μ 3) +
      μ 3 ^ 2 * (μ 0 * μ 1 + μ 0 * μ 2 + μ 1 * μ 2) := by
  have h0 := hμ 0; have h1 := hμ 1; have h2 := hμ 2; have h3 := hμ 3
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (pow_nonneg h0 2)
      (add_nonneg (add_nonneg (mul_nonneg h1 h2) (mul_nonneg h1 h3)) (mul_nonneg h2 h3)))
    (mul_nonneg (pow_nonneg h1 2)
      (add_nonneg (add_nonneg (mul_nonneg h0 h2) (mul_nonneg h0 h3)) (mul_nonneg h2 h3))))
    (mul_nonneg (pow_nonneg h2 2)
      (add_nonneg (add_nonneg (mul_nonneg h0 h1) (mul_nonneg h0 h3)) (mul_nonneg h1 h3))))
    (mul_nonneg (pow_nonneg h3 2)
      (add_nonneg (add_nonneg (mul_nonneg h0 h1) (mul_nonneg h0 h2)) (mul_nonneg h1 h2)))

/-- Nonnegativity of $S_{(2,1,1)}(c_1(\mu), c_3(\mu), c_4(\mu))$ for four nonnegative formal roots
$\mu : \mathrm{Fin}\,4 \to A$. -/
theorem schurPoly211_chernClass_fin_four_nonneg {μ : Fin 4 → A} (hμ : ∀ i, 0 ≤ μ i) :
    0 ≤ schurPoly211 (chernClass μ 1) (chernClass μ 3) (chernClass μ 4) := by
  have hexp : schurPoly211 (chernClass μ 1) (chernClass μ 3) (chernClass μ 4) =
      μ 0 ^ 2 * (μ 1 * μ 2 + μ 1 * μ 3 + μ 2 * μ 3) +
        μ 1 ^ 2 * (μ 0 * μ 2 + μ 0 * μ 3 + μ 2 * μ 3) +
        μ 2 ^ 2 * (μ 0 * μ 1 + μ 0 * μ 3 + μ 1 * μ 3) +
        μ 3 ^ 2 * (μ 0 * μ 1 + μ 0 * μ 2 + μ 1 * μ 2) +
        3 • chernClass μ 4 := by
    rw [schurPoly211_def, chernClass_fin_four_one, chernClass_fin_four_three,
      chernClass_fin_four_four]
    simp only [nsmul_eq_mul]; ring
  rw [hexp]
  exact add_nonneg (fin_four_sq_mul_pair_sum_nonneg hμ)
    (nsmul_nonneg (chernClass_nonneg_of_nonneg hμ 4) 3)

/-- Nonnegativity of $S_{(2,2)}(c_1(\mu), c_2(\mu), c_3(\mu))$ for four nonnegative formal
roots $\mu : \mathrm{Fin}\,4 \to A$. -/
theorem schurPoly22_chernClass_fin_four_nonneg {μ : Fin 4 → A} (hμ : ∀ i, 0 ≤ μ i) :
    0 ≤ schurPoly22 (chernClass μ 1) (chernClass μ 2) (chernClass μ 3) := by
  have h0 := hμ 0; have h1 := hμ 1; have h2 := hμ 2; have h3 := hμ 3
  have hexp : schurPoly22 (chernClass μ 1) (chernClass μ 2) (chernClass μ 3) =
      (μ 0 ^ 2 * μ 1 ^ 2 + μ 0 ^ 2 * μ 2 ^ 2 + μ 0 ^ 2 * μ 3 ^ 2 +
        μ 1 ^ 2 * μ 2 ^ 2 + μ 1 ^ 2 * μ 3 ^ 2 + μ 2 ^ 2 * μ 3 ^ 2) +
      (μ 0 ^ 2 * (μ 1 * μ 2 + μ 1 * μ 3 + μ 2 * μ 3) +
        μ 1 ^ 2 * (μ 0 * μ 2 + μ 0 * μ 3 + μ 2 * μ 3) +
        μ 2 ^ 2 * (μ 0 * μ 1 + μ 0 * μ 3 + μ 1 * μ 3) +
        μ 3 ^ 2 * (μ 0 * μ 1 + μ 0 * μ 2 + μ 1 * μ 2)) +
      2 • chernClass μ 4 := by
    rw [schurPoly22_def, chernClass_fin_four_one, chernClass_fin_four_two,
      chernClass_fin_four_three, chernClass_fin_four_four]
    ring
  rw [hexp]
  refine add_nonneg (add_nonneg ?_ (fin_four_sq_mul_pair_sum_nonneg hμ))
    (nsmul_nonneg (chernClass_nonneg_of_nonneg hμ 4) 2)
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (pow_nonneg h0 2) (pow_nonneg h1 2))
    (mul_nonneg (pow_nonneg h0 2) (pow_nonneg h2 2)))
    (mul_nonneg (pow_nonneg h0 2) (pow_nonneg h3 2)))
    (mul_nonneg (pow_nonneg h1 2) (pow_nonneg h2 2)))
    (mul_nonneg (pow_nonneg h1 2) (pow_nonneg h3 2)))
    (mul_nonneg (pow_nonneg h2 2) (pow_nonneg h3 2))

/-- Cotangent-root Schur positivity $S_{(2,1,1)}(c_1(-\mu), c_3(-\mu), c_4(-\mu)) \ge 0$ for
nonnegative cotangent roots $\mu : \mathrm{Fin}\,4 \to A$. -/
theorem schurPoly211_chernClass_neg_fin_four_nonneg {μ : Fin 4 → A} (hμ : ∀ i, 0 ≤ μ i) :
    0 ≤ schurPoly211 (chernClass (-μ) 1) (chernClass (-μ) 3) (chernClass (-μ) 4) := by
  simp only [chernClass_neg, pow_one, neg_one_mul, show (-1 : A) ^ 3 = -1 by ring,
    show (-1 : A) ^ 4 = 1 by ring, one_mul, schurPoly211_neg_odd]
  exact schurPoly211_chernClass_fin_four_nonneg hμ

/-- Cotangent-root Schur positivity $S_{(2,2)}(c_1(-\mu), c_2(-\mu), c_3(-\mu)) \ge 0$
for nonnegative cotangent roots $\mu : \mathrm{Fin}\,4 \to A$. -/
theorem schurPoly22_chernClass_neg_fin_four_nonneg {μ : Fin 4 → A} (hμ : ∀ i, 0 ≤ μ i) :
    0 ≤ schurPoly22 (chernClass (-μ) 1) (chernClass (-μ) 2) (chernClass (-μ) 3) := by
  simp only [chernClass_neg, pow_one, neg_one_mul, show (-1 : A) ^ 2 = 1 by ring,
    show (-1 : A) ^ 3 = -1 by ring, one_mul, schurPoly22_neg_odd]
  exact schurPoly22_chernClass_fin_four_nonneg hμ

end ChernRootSchurBounds

section MiyaokaYauAndToddPositivity

/-- The numerical Miyaoka–Yau Chern number inequality in dimension $n$: $2 \le n$ and
$\frac{n}{2(n+1)} (-c_1)^n \le c_2 (-c_1)^{n-2}$. -/
@[expose] def SatisfiesMiyaokaYauInequality (n : ℕ) (c₁ c₂ : ℝ) : Prop :=
  2 ≤ n ∧ ((n : ℝ) / (2 * ((n : ℝ) + 1))) * (-c₁) ^ n ≤ c₂ * (-c₁) ^ (n - 2)

/-- Definitional unfolding of `SatisfiesMiyaokaYauInequality`. -/
theorem satisfiesMiyaokaYauInequality_def (n : ℕ) (c₁ c₂ : ℝ) :
    SatisfiesMiyaokaYauInequality n c₁ c₂ =
      (2 ≤ n ∧ ((n : ℝ) / (2 * ((n : ℝ) + 1))) * (-c₁) ^ n ≤ c₂ * (-c₁) ^ (n - 2)) := rfl

/-- Characterization of `SatisfiesMiyaokaYauInequality` by dimension lower bound and numerical
Chern number inequality. -/
@[grind =] theorem satisfiesMiyaokaYauInequality_iff (n : ℕ) (c₁ c₂ : ℝ) :
    SatisfiesMiyaokaYauInequality n c₁ c₂ ↔
      2 ≤ n ∧ ((n : ℝ) / (2 * ((n : ℝ) + 1))) * (-c₁) ^ n ≤ c₂ * (-c₁) ^ (n - 2) := Iff.rfl

/-- The Miyaoka–Yau inequality fails in dimensions $n < 2$. -/
theorem not_satisfiesMiyaokaYauInequality_of_lt_two {n : ℕ} (hn : n < 2) (c₁ c₂ : ℝ) :
    ¬ SatisfiesMiyaokaYauInequality n c₁ c₂ :=
  fun h ↦ absurd h.1 (by omega)

/-- In dimension $n = 2$, the Miyaoka–Yau inequality is equivalent to $c_1^2 \le 3 c_2$. -/
theorem satisfiesMiyaokaYauInequality_two_iff (c₁ c₂ : ℝ) :
    SatisfiesMiyaokaYauInequality 2 c₁ c₂ ↔ c₁ ^ 2 ≤ 3 * c₂ := by
  rw [satisfiesMiyaokaYauInequality_iff]
  exact ⟨fun h ↦ by norm_num [neg_sq] at h; linarith,
    fun h ↦ ⟨by decide, by norm_num [neg_sq]; linarith⟩⟩

/-- In dimension $n = 3$, the Miyaoka–Yau inequality is equivalent to
$3 (-c_1)^3 \le 8 (c_2 (-c_1))$. -/
theorem satisfiesMiyaokaYauInequality_three_iff (c₁ c₂ : ℝ) :
    SatisfiesMiyaokaYauInequality 3 c₁ c₂ ↔ 3 * (-c₁) ^ 3 ≤ 8 * (c₂ * (-c₁)) := by
  rw [satisfiesMiyaokaYauInequality_iff]
  exact ⟨fun h ↦ by norm_num at h; linarith, fun h ↦ ⟨by decide, by norm_num; linarith⟩⟩

/-- In dimension $n = 4$, the Miyaoka–Yau inequality is equivalent to
$2 c_1^4 \le 5 (c_2 c_1^2)$. -/
theorem satisfiesMiyaokaYauInequality_four_iff (c₁ c₂ : ℝ) :
    SatisfiesMiyaokaYauInequality 4 c₁ c₂ ↔ 2 * c₁ ^ 4 ≤ 5 * (c₂ * c₁ ^ 2) := by
  rw [satisfiesMiyaokaYauInequality_iff,
    show (-c₁) ^ 4 = c₁ ^ 4 by ring, show (-c₁) ^ (4 - 2) = c₁ ^ 2 by ring]
  exact ⟨fun h ↦ by norm_num at h; linarith, fun h ↦ ⟨by decide, by norm_num; linarith⟩⟩

/-- Dimension-$1$ strict positivity: if $0 < -c_1$, then $0 < \widetilde{\mathrm{td}}_1(c_1)$. -/
theorem signedToddPoly1_pos {c₁ : ℝ} (hc₁ : 0 < -c₁) : 0 < signedToddPoly1 c₁ := by
  rw [signedToddPoly1_eq_smul_neg, Rat.smul_def]; norm_num; linarith

/-- Dimension-$2$ lower bound: $\frac{1}{9} c_1^2 \le \mathrm{td}_2(c_1, c_2)$ under Miyaoka–Yau.
-/
theorem toddPoly2_ge_of_miyaokaYau {c₁ c₂ : ℝ} (hMY : SatisfiesMiyaokaYauInequality 2 c₁ c₂) :
    (1 / 9 : ℝ) * c₁ ^ 2 ≤ toddPoly2 c₁ c₂ := by
  rw [satisfiesMiyaokaYauInequality_two_iff] at hMY
  rw [toddPoly2_def, Rat.smul_def]; norm_num; linarith

/-- Dimension-$2$ signed lower bound:
$\frac{1}{9} c_1^2 \le \widetilde{\mathrm{td}}_2(c_1, c_2)$ under Miyaoka–Yau. -/
theorem signedToddPoly2_ge_of_miyaokaYau {c₁ c₂ : ℝ}
    (hMY : SatisfiesMiyaokaYauInequality 2 c₁ c₂) :
    (1 / 9 : ℝ) * c₁ ^ 2 ≤ signedToddPoly2 c₁ c₂ := toddPoly2_ge_of_miyaokaYau hMY

/-- Dimension-$2$ strict positivity of $\widetilde{\mathrm{td}}_2(c_1, c_2)$ under surface
Miyaoka–Yau and $0 < (-c_1)^2$. -/
theorem signedToddPoly2_pos {c₁ c₂ : ℝ} (hMY : SatisfiesMiyaokaYauInequality 2 c₁ c₂)
    (hc₁ : 0 < (-c₁) ^ 2) : 0 < signedToddPoly2 c₁ c₂ := by
  have hle := signedToddPoly2_ge_of_miyaokaYau hMY; rw [neg_sq] at hc₁; linarith

/-- Dimension-$3$ lower bound: $\frac{1}{64} (-c_1)^3 \le \widetilde{\mathrm{td}}_3(c_1, c_2)$
under threefold Miyaoka–Yau. -/
theorem signedToddPoly3_ge_of_miyaokaYau {c₁ c₂ : ℝ}
    (hMY : SatisfiesMiyaokaYauInequality 3 c₁ c₂) :
    (1 / 64 : ℝ) * (-c₁) ^ 3 ≤ signedToddPoly3 c₁ c₂ := by
  rw [satisfiesMiyaokaYauInequality_three_iff] at hMY
  rw [signedToddPoly3_eq_smul_neg, Rat.smul_def]; norm_num; linarith

/-- Dimension-$3$ strict positivity of $\widetilde{\mathrm{td}}_3(c_1, c_2)$ under threefold
Miyaoka–Yau and $0 < (-c_1)^3$. -/
theorem signedToddPoly3_pos {c₁ c₂ : ℝ} (hMY : SatisfiesMiyaokaYauInequality 3 c₁ c₂)
    (hc₁ : 0 < (-c₁) ^ 3) : 0 < signedToddPoly3 c₁ c₂ := by
  have hle := signedToddPoly3_ge_of_miyaokaYau hMY; linarith

/-- Dimension-$4$ first lower bound: $\frac{1}{480} (c_1^2 c_2) \le \mathrm{td}_4(c_1, c_2, c_3,
c_4)$ under Schur nonnegativity and fourfold Miyaoka–Yau. -/
theorem toddPoly4_ge_mul_of_miyaokaYau {c₁ c₂ c₃ c₄ : ℝ} (hS : 0 ≤ schurPoly211 c₁ c₃ c₄)
    (hMY : SatisfiesMiyaokaYauInequality 4 c₁ c₂) :
    (1 / 480 : ℝ) * (c₁ ^ 2 * c₂) ≤ toddPoly4 c₁ c₂ c₃ c₄ := by
  rw [satisfiesMiyaokaYauInequality_four_iff, mul_comm c₂ (c₁ ^ 2)] at hMY
  rw [toddPoly4_eq_cotangent_decomp]; simp only [Rat.smul_def]; norm_num
  linarith [sq_nonneg c₂]

/-- Dimension-$4$ second lower bound: $\frac{1}{1200} c_1^4 \le \mathrm{td}_4(c_1, c_2, c_3, c_4)$
under Schur nonnegativity and fourfold Miyaoka–Yau. -/
theorem toddPoly4_ge_pow_of_miyaokaYau {c₁ c₂ c₃ c₄ : ℝ} (hS : 0 ≤ schurPoly211 c₁ c₃ c₄)
    (hMY : SatisfiesMiyaokaYauInequality 4 c₁ c₂) :
    (1 / 1200 : ℝ) * c₁ ^ 4 ≤ toddPoly4 c₁ c₂ c₃ c₄ := by
  have hmul := toddPoly4_ge_mul_of_miyaokaYau hS hMY
  rw [satisfiesMiyaokaYauInequality_four_iff, mul_comm c₂ (c₁ ^ 2)] at hMY
  linarith

/-- Dimension-$4$ strict positivity of $\mathrm{td}_4(c_1, c_2, c_3, c_4)$ under Schur
nonnegativity, fourfold Miyaoka–Yau, and $0 < (-c_1)^4$. -/
theorem toddPoly4_pos_of_miyaokaYau {c₁ c₂ c₃ c₄ : ℝ} (hS : 0 ≤ schurPoly211 c₁ c₃ c₄)
    (hMY : SatisfiesMiyaokaYauInequality 4 c₁ c₂) (hc₁ : 0 < (-c₁) ^ 4) :
    0 < toddPoly4 c₁ c₂ c₃ c₄ := by
  have hpow := toddPoly4_ge_pow_of_miyaokaYau hS hMY
  rw [show (-c₁) ^ 4 = c₁ ^ 4 by ring] at hc₁; linarith

/-- Dimension-$4$ strict positivity of $\widetilde{\mathrm{td}}_4(c_1, c_2, c_3, c_4)$ under Schur
nonnegativity, fourfold Miyaoka–Yau, and $0 < (-c_1)^4$. -/
theorem signedToddPoly4_pos {c₁ c₂ c₃ c₄ : ℝ} (hS : 0 ≤ schurPoly211 c₁ c₃ c₄)
    (hMY : SatisfiesMiyaokaYauInequality 4 c₁ c₂) (hc₁ : 0 < (-c₁) ^ 4) :
    0 < signedToddPoly4 c₁ c₂ c₃ c₄ := toddPoly4_pos_of_miyaokaYau hS hMY hc₁

/-- Unified strict positivity of $\widetilde{\mathrm{Td}}(n; c_1, c_2, c_3, c_4)$ for all
dimensions $1 \le n \le 4$. -/
theorem signedToddGenus_pos_of_le_four {n : ℕ} {c₁ c₂ c₃ c₄ : ℝ}
    (hn1 : 1 ≤ n) (hn4 : n ≤ 4) (hc₁ : 0 < (-c₁) ^ n)
    (hMY : 2 ≤ n → SatisfiesMiyaokaYauInequality n c₁ c₂)
    (hS : n = 4 → 0 ≤ schurPoly211 c₁ c₃ c₄) :
    0 < signedToddGenus n c₁ c₂ c₃ c₄ := by
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl
  · rw [signedToddGenus_one]; exact signedToddPoly1_pos (by simpa using hc₁)
  · rw [signedToddGenus_two]; exact signedToddPoly2_pos (hMY (by decide)) hc₁
  · rw [signedToddGenus_three]; exact signedToddPoly3_pos (hMY (by decide)) hc₁
  · rw [signedToddGenus_four]; exact signedToddPoly4_pos (hS rfl) (hMY (by decide)) hc₁

/-- Tangent-bundle degree-$4$ lower bound: $\frac{7}{2880} c_1^4 \le \mathrm{td}_4(c_1, c_2, c_3,
c_4)$ when $0 \le S_{(2,1,1)}(c_1, c_3, c_4)$ and $c_1^2 \le 2 c_2$. -/
theorem toddPoly4_ge_of_tangent_bounds {c₁ c₂ c₃ c₄ : ℝ} (hS : 0 ≤ schurPoly211 c₁ c₃ c₄)
    (hc12 : c₁ ^ 2 ≤ 2 * c₂) :
    (7 / 2880 : ℝ) * c₁ ^ 4 ≤ toddPoly4 c₁ c₂ c₃ c₄ := by
  rw [toddPoly4_eq_tangent_decomp]; simp only [Rat.smul_def]; norm_num
  have hsq : 0 ≤ (2 * c₂ - c₁ ^ 2) ^ 2 := sq_nonneg (2 * c₂ - c₁ ^ 2)
  have hprod : 0 ≤ c₁ ^ 2 * (2 * c₂ - c₁ ^ 2) := mul_nonneg (sq_nonneg c₁) (sub_nonneg.mpr hc12)
  linarith

/-- Tangent-bundle degree-$4$ strict positivity of $\mathrm{td}_4(c_1, c_2, c_3, c_4)$ when
$0 \le S_{(2,1,1)}(c_1, c_3, c_4)$, $c_1^2 \le 2 c_2$, and $0 < c_1^4$. -/
theorem toddPoly4_pos_of_tangent_bounds {c₁ c₂ c₃ c₄ : ℝ} (hS : 0 ≤ schurPoly211 c₁ c₃ c₄)
    (hc12 : c₁ ^ 2 ≤ 2 * c₂) (hc₁ : 0 < c₁ ^ 4) : 0 < toddPoly4 c₁ c₂ c₃ c₄ := by
  have hge := toddPoly4_ge_of_tangent_bounds hS hc12; linarith

end MiyaokaYauAndToddPositivity

section NonVacuityAndSharpnessWitnesses

private theorem satisfiesMiyaokaYauInequality_four_witness :
    SatisfiesMiyaokaYauInequality 4 (-2) 2 := by
  rw [satisfiesMiyaokaYauInequality_four_iff]; norm_num

private theorem not_satisfiesMiyaokaYauInequality_four_witness :
    ¬ SatisfiesMiyaokaYauInequality 4 1 0 := by
  rw [satisfiesMiyaokaYauInequality_four_iff]; norm_num

/-- Non-vacuity witness for `SatisfiesMiyaokaYauInequality` in dimension $4$. -/
theorem exists_satisfiesMiyaokaYauInequality :
    ∃ c₁ c₂ : ℝ, SatisfiesMiyaokaYauInequality 4 c₁ c₂ :=
  ⟨-2, 2, satisfiesMiyaokaYauInequality_four_witness⟩

/-- Non-tautology witness for `SatisfiesMiyaokaYauInequality` in dimension $4$. -/
theorem exists_not_satisfiesMiyaokaYauInequality :
    ∃ c₁ c₂ : ℝ, ¬ SatisfiesMiyaokaYauInequality 4 c₁ c₂ :=
  ⟨1, 0, not_satisfiesMiyaokaYauInequality_four_witness⟩

private theorem schurPoly211_witness_pos : (0 : ℝ) < schurPoly211 (-2) (-2) 2 := by
  rw [schurPoly211_def]; norm_num

example : (0 : ℝ) < schurPoly22 (-2) 3 (-2) := by
  rw [schurPoly22_def]; norm_num

example : (0 : ℝ) < signedToddPoly4 (-2) 2 (-2) 2 :=
  signedToddPoly4_pos (le_of_lt schurPoly211_witness_pos)
    satisfiesMiyaokaYauInequality_four_witness (by norm_num)

/-- Sharpness counterexample: dropping $0 \le S_{(2,1,1)}(c_1, c_3, c_4)$ breaks positivity of
$\mathrm{td}_4$, as $\mathrm{td}_4(-2, 2, -2, 100) = -\frac{17}{180} < 0$. -/
theorem toddPoly4_neg_without_schur_bound : toddPoly4 (-2 : ℝ) 2 (-2) 100 < 0 := by
  rw [toddPoly4_def, Rat.smul_def]; norm_num

/-- Packaged sharpness counterexample showing that fourfold Miyaoka–Yau, $c_1^2 \le 2 c_2$, and
$0 < (-c_1)^4$ do not imply $0 < \mathrm{td}_4(c_1, c_2, c_3, c_4)$ without Schur nonnegativity. -/
theorem exists_toddPoly4_neg_of_miyaokaYau_without_schur :
    ∃ c₁ c₂ c₃ c₄ : ℝ, SatisfiesMiyaokaYauInequality 4 c₁ c₂ ∧ c₁ ^ 2 ≤ 2 * c₂ ∧
      0 < (-c₁) ^ 4 ∧ toddPoly4 c₁ c₂ c₃ c₄ < 0 :=
  ⟨-2, 2, -2, 100, satisfiesMiyaokaYauInequality_four_witness, by norm_num, by norm_num,
    toddPoly4_neg_without_schur_bound⟩

/-- Sharpness counterexample: dropping surface Miyaoka–Yau breaks positivity of
$\widetilde{\mathrm{td}}_2$, as $\widetilde{\mathrm{td}}_2(1, -2) = -\frac{1}{12} < 0$. -/
theorem signedToddPoly2_neg_without_miyaokaYau : signedToddPoly2 (1 : ℝ) (-2) < 0 := by
  rw [signedToddPoly2_eq_smul, Rat.smul_def]; norm_num

/-- Packaged sharpness counterexample showing $0 < (-c_1)^2$ alone does not imply
$0 < \widetilde{\mathrm{td}}_2(c_1, c_2)$ without surface Miyaoka–Yau. -/
theorem exists_signedToddPoly2_neg_without_miyaokaYau :
    ∃ c₁ c₂ : ℝ, 0 < (-c₁) ^ 2 ∧ signedToddPoly2 c₁ c₂ < 0 :=
  ⟨1, -2, by norm_num, signedToddPoly2_neg_without_miyaokaYau⟩

end NonVacuityAndSharpnessWitnesses

end PaperLib.AlgebraicGeometry
