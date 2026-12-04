/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.Hirota.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Hirota Differential Polynomials, Perturbation Expansions, and Exponential Eigenfunctions

Bivariate differential polynomials `P(D_x, D_y)` and `P(∂_x, ∂_y)` over a normed commutative
`ℝ`-algebra `R` represented via `MvPolynomial (Fin 2) R`, variable-reflection polynomials
`P(-X_1, -X_2)`, finite-order perturbation hierarchies, and exponential and resonant linear-phase
eigenfunction identities over `ℝ` and `ℂ`.

## Main declarations

* `PlanarPDE.reflectHirotaPoly`: variable-reflection involution `P(X_1, X_2) ↦ P(-X_1, -X_2)`
  on `MvPolynomial (Fin 2) R`, with `@[simp]` algebraic/coefficient rules and
  `reflectHirotaPoly_reflectHirotaPoly`.
* `PlanarPDE.hirotaPoly`, `PlanarPDE.linearDiffPoly`: the Hirota differential polynomial
  `P(D_x, D_y)(f · g)` and its linear counterpart `P(∂_x, ∂_y) f`, with `@[simp]` polynomial
  evaluation lemmas, congruence (`hirotaPoly_congrOn`, `linearDiffPoly_congrOn`), regularity
  (`ContDiffOn.hirotaPoly`, `ContDiffOn.linearDiffPoly`), unit/reflection laws
  (`hirotaPoly_one_right`, `hirotaPoly_one_left`, `hirotaPoly_swap`), and the finite-order
  perturbation expansion (`hirotaPoly_perturbation`).
* `PlanarPDE.mixedPartial_exp_real`, `PlanarPDE.hirotaD_exp_exp_real`,
  `PlanarPDE.hirotaPoly_exp_exp_real`, `PlanarPDE.hirotaPoly_exp_self_real`,
  `PlanarPDE.hirotaPoly_exp_self_eq_zero_real` (and `_complex` counterparts): exponential phase
  eigenfunction identities over `ℝ` and `ℂ`.
* `PlanarPDE.mixedPartial_linear_mul_exp_real`,
  `PlanarPDE.linearDiffPoly_linear_mul_exp_real`,
  `PlanarPDE.hirotaPoly_linear_mul_exp_exp_real` (and `_complex` counterparts): resonant
  linear-phase derivative formulas using `MvPolynomial.pderiv 0` and `MvPolynomial.pderiv 1`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff

namespace PlanarPDE

/-! ### 1. Polynomial Reflection and Hirota Differential Polynomials -/

section Reflection

variable {R : Type*} [CommRing R]

/-- Variable-reflection involution `P(X_1, X_2) ↦ P(-X_1, -X_2)` on bivariate polynomials
`MvPolynomial (Fin 2) R`. -/
noncomputable def reflectHirotaPoly (P : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i ↦ -MvPolynomial.X i) P

/-- Definitional unfolding of `reflectHirotaPoly`. -/
theorem reflectHirotaPoly_def (P : MvPolynomial (Fin 2) R) :
    reflectHirotaPoly P =
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i ↦ -MvPolynomial.X i) P := rfl

@[simp]
theorem reflectHirotaPoly_zero : reflectHirotaPoly (0 : MvPolynomial (Fin 2) R) = 0 :=
  map_zero _

@[simp]
theorem reflectHirotaPoly_one : reflectHirotaPoly (1 : MvPolynomial (Fin 2) R) = 1 :=
  map_one _

@[simp]
theorem reflectHirotaPoly_C (c : R) :
    reflectHirotaPoly (MvPolynomial.C c : MvPolynomial (Fin 2) R) = MvPolynomial.C c := by
  simp [reflectHirotaPoly_def]

@[simp]
theorem reflectHirotaPoly_X (i : Fin 2) :
    reflectHirotaPoly (MvPolynomial.X i : MvPolynomial (Fin 2) R) = -MvPolynomial.X i := by
  simp [reflectHirotaPoly_def]

@[simp]
theorem reflectHirotaPoly_neg (P : MvPolynomial (Fin 2) R) :
    reflectHirotaPoly (-P) = -reflectHirotaPoly P :=
  map_neg _ _

@[simp]
theorem reflectHirotaPoly_add (P Q : MvPolynomial (Fin 2) R) :
    reflectHirotaPoly (P + Q) = reflectHirotaPoly P + reflectHirotaPoly Q :=
  map_add _ _ _

@[simp]
theorem reflectHirotaPoly_sub (P Q : MvPolynomial (Fin 2) R) :
    reflectHirotaPoly (P - Q) = reflectHirotaPoly P - reflectHirotaPoly Q :=
  map_sub _ _ _

@[simp]
theorem reflectHirotaPoly_mul (P Q : MvPolynomial (Fin 2) R) :
    reflectHirotaPoly (P * Q) = reflectHirotaPoly P * reflectHirotaPoly Q :=
  map_mul _ _ _

@[simp]
theorem reflectHirotaPoly_pow (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    reflectHirotaPoly (P ^ k) = reflectHirotaPoly P ^ k :=
  map_pow _ _ _

@[simp]
theorem reflectHirotaPoly_smul (c : R) (P : MvPolynomial (Fin 2) R) :
    reflectHirotaPoly (c • P) = c • reflectHirotaPoly P := by
  rw [MvPolynomial.smul_eq_C_mul, reflectHirotaPoly_mul, reflectHirotaPoly_C,
    MvPolynomial.smul_eq_C_mul]

@[simp]
theorem reflectHirotaPoly_sum {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) R) :
    reflectHirotaPoly (∑ k ∈ s, P k) = ∑ k ∈ s, reflectHirotaPoly (P k) :=
  map_sum _ _ _

@[simp]
theorem reflectHirotaPoly_monomial (m : Fin 2 →₀ ℕ) (c : R) :
    reflectHirotaPoly (MvPolynomial.monomial m c) =
      MvPolynomial.monomial m ((-1 : R) ^ (m 0 + m 1) * c) := by
  rw [reflectHirotaPoly_def, MvPolynomial.eval₂Hom_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, neg_pow, neg_pow,
    MvPolynomial.monomial_eq]
  simp only [map_mul, map_pow, map_neg, map_one,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, pow_add]
  ring

@[simp]
theorem coeff_reflectHirotaPoly (P : MvPolynomial (Fin 2) R) (m : Fin 2 →₀ ℕ) :
    (reflectHirotaPoly P).coeff m = (-1 : R) ^ (m 0 + m 1) * P.coeff m := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [reflectHirotaPoly_sum, MvPolynomial.coeff_sum]
  simp only [reflectHirotaPoly_monomial, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m (fun _ _ hne ↦ ite_eq_right hne) (fun h ↦ absurd hm h),
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero (fun _ hs ↦ ite_eq_right (by rintro rfl; exact hm hs)),
      MvPolynomial.notMem_support_iff.mp hm, mul_zero]

@[simp]
theorem support_reflectHirotaPoly (P : MvPolynomial (Fin 2) R) :
    (reflectHirotaPoly P).support = P.support := by
  ext m
  simp only [MvPolynomial.mem_support_iff, coeff_reflectHirotaPoly, ne_eq]
  constructor
  · intro h h0
    exact h (by rw [h0, mul_zero])
  · intro h h0
    have hmul := congrArg ((-1 : R) ^ (m 0 + m 1) * ·) h0
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, mul_zero] at hmul
    exact h hmul

@[simp]
theorem totalDegree_reflectHirotaPoly (P : MvPolynomial (Fin 2) R) :
    (reflectHirotaPoly P).totalDegree = P.totalDegree := by
  rw [MvPolynomial.totalDegree, support_reflectHirotaPoly, MvPolynomial.totalDegree]

@[simp]
theorem eval_reflectHirotaPoly (v : Fin 2 → R) (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.eval v (reflectHirotaPoly P) = MvPolynomial.eval (fun i ↦ -v i) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

/-- `reflectHirotaPoly` is an involution: reflecting twice recovers the original polynomial. -/
@[simp]
theorem reflectHirotaPoly_reflectHirotaPoly (P : MvPolynomial (Fin 2) R) :
    reflectHirotaPoly (reflectHirotaPoly P) = P := by
  ext m
  simp only [coeff_reflectHirotaPoly, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul]

end Reflection

section HirotaPolynomial

private noncomputable def polyWeightSum {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin 2) R) (a : (Fin 2 →₀ ℕ) → R) : R :=
  ∑ m ∈ P.support, P.coeff m * a m

private lemma polyWeightSum_zero {R : Type*} [CommRing R] (a : (Fin 2 →₀ ℕ) → R) :
    polyWeightSum 0 a = 0 := by
  simp [polyWeightSum]

private lemma polyWeightSum_monomial {R : Type*} [CommRing R]
    (m : Fin 2 →₀ ℕ) (c : R) (a : (Fin 2 →₀ ℕ) → R) :
    polyWeightSum (MvPolynomial.monomial m c) a = c * a m := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [polyWeightSum]
  · simp [polyWeightSum, MvPolynomial.support_monomial, hc]

private lemma polyWeightSum_C {R : Type*} [CommRing R] (c : R) (a : (Fin 2 →₀ ℕ) → R) :
    polyWeightSum (MvPolynomial.C c) a = c * a 0 := by
  rw [MvPolynomial.C_apply, polyWeightSum_monomial]

private lemma polyWeightSum_one {R : Type*} [CommRing R] (a : (Fin 2 →₀ ℕ) → R) :
    polyWeightSum 1 a = a 0 := by
  rw [← MvPolynomial.C_1, polyWeightSum_C, one_mul]

private lemma polyWeightSum_add {R : Type*} [CommRing R]
    (P Q : MvPolynomial (Fin 2) R) (a : (Fin 2 →₀ ℕ) → R) :
    polyWeightSum (P + Q) a = polyWeightSum P a + polyWeightSum Q a := by
  classical
  change (P + Q).coeff.sum (fun m c ↦ c * a m) =
    P.coeff.sum (fun m c ↦ c * a m) + Q.coeff.sum (fun m c ↦ c * a m)
  exact Finsupp.sum_add_index (fun _ _ ↦ zero_mul _) (fun _ _ _ _ ↦ add_mul _ _ _)

private lemma polyWeightSum_neg {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin 2) R) (a : (Fin 2 →₀ ℕ) → R) :
    polyWeightSum (-P) a = -polyWeightSum P a :=
  eq_neg_of_add_eq_zero_left (by rw [← polyWeightSum_add, neg_add_cancel, polyWeightSum_zero])

private lemma polyWeightSum_sub {R : Type*} [CommRing R]
    (P Q : MvPolynomial (Fin 2) R) (a : (Fin 2 →₀ ℕ) → R) :
    polyWeightSum (P - Q) a = polyWeightSum P a - polyWeightSum Q a := by
  rw [sub_eq_add_neg, polyWeightSum_add, polyWeightSum_neg, sub_eq_add_neg]

private lemma polyWeightSum_C_mul {R : Type*} [CommRing R]
    (c : R) (P : MvPolynomial (Fin 2) R) (a : (Fin 2 →₀ ℕ) → R) :
    polyWeightSum (MvPolynomial.C c * P) a = c * polyWeightSum P a := by
  classical
  rw [polyWeightSum, polyWeightSum, Finset.mul_sum]
  have hsub : (MvPolynomial.C c * P).support ⊆ P.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
    rw [MvPolynomial.mem_support_iff]
    exact fun h0 ↦ hm (by rw [h0, mul_zero])
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.coeff_C_mul, mul_assoc]
  · intro m _ hm
    rw [MvPolynomial.notMem_support_iff, MvPolynomial.coeff_C_mul] at hm
    rw [MvPolynomial.coeff_C_mul, hm, zero_mul]

private lemma polyWeightSum_smul {R : Type*} [CommRing R]
    (c : R) (P : MvPolynomial (Fin 2) R) (a : (Fin 2 →₀ ℕ) → R) :
    polyWeightSum (c • P) a = c * polyWeightSum P a := by
  rw [MvPolynomial.smul_eq_C_mul, polyWeightSum_C_mul]

private lemma polyWeightSum_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (P : ι → MvPolynomial (Fin 2) R) (a : (Fin 2 →₀ ℕ) → R) :
    polyWeightSum (∑ k ∈ s, P k) a = ∑ k ∈ s, polyWeightSum (P k) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyWeightSum_zero]
  | insert k t hkt ih => rw [Finset.sum_insert hkt, polyWeightSum_add, ih, Finset.sum_insert hkt]

private lemma add_le_of_mem_support_of_totalDegree_le {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin 2) R} {d : ℕ}
    (hd : P.totalDegree ≤ d) {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) :
    m 0 + m 1 ≤ d := by
  have hsum : m.sum (fun _ e ↦ e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  exact hsum ▸ (MvPolynomial.le_totalDegree hm).trans hd

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]

/-- **Hirota differential polynomial** `P(D_x, D_y)(f · g)` evaluated at `p ∈ ℝ × ℝ`, defined
for `P ∈ R[X_1, X_2]` as the finite weighted sum of `hirotaD (m 0) (m 1) f g p` over `P.support`. -/
noncomputable def hirotaPoly (P : MvPolynomial (Fin 2) R) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) : R :=
  ∑ m ∈ P.support, P.coeff m * hirotaD (m 0) (m 1) f g p

/-- **Linear differential polynomial** `P(∂_x, ∂_y) f` evaluated at `p ∈ ℝ × ℝ`, defined for
`P ∈ R[X_1, X_2]` as the finite weighted sum of `mixedPartial (m 0) (m 1) f p` over `P.support`. -/
noncomputable def linearDiffPoly (P : MvPolynomial (Fin 2) R) (f : ℝ × ℝ → R) (p : ℝ × ℝ) : R :=
  ∑ m ∈ P.support, P.coeff m * mixedPartial (m 0) (m 1) f p

/-- Definitional unfolding of `hirotaPoly`. -/
theorem hirotaPoly_def (P : MvPolynomial (Fin 2) R) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaPoly P f g p = ∑ m ∈ P.support, P.coeff m * hirotaD (m 0) (m 1) f g p := rfl

/-- Definitional unfolding of `linearDiffPoly`. -/
theorem linearDiffPoly_def (P : MvPolynomial (Fin 2) R) (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    linearDiffPoly P f p = ∑ m ∈ P.support, P.coeff m * mixedPartial (m 0) (m 1) f p := rfl

private lemma hirotaPoly_eq_polyWeightSum (P : MvPolynomial (Fin 2) R)
    (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaPoly P f g p = polyWeightSum P (fun m ↦ hirotaD (m 0) (m 1) f g p) := rfl

private lemma linearDiffPoly_eq_polyWeightSum (P : MvPolynomial (Fin 2) R)
    (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    linearDiffPoly P f p = polyWeightSum P (fun m ↦ mixedPartial (m 0) (m 1) f p) := rfl

/-! #### Polynomial Algebraic Evaluation Lemmas -/

@[simp]
theorem hirotaPoly_zero (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaPoly (0 : MvPolynomial (Fin 2) R) f g p = 0 :=
  polyWeightSum_zero _

@[simp]
theorem hirotaPoly_one (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaPoly (1 : MvPolynomial (Fin 2) R) f g p = f p * g p := by
  rw [hirotaPoly_eq_polyWeightSum, polyWeightSum_one]
  simp only [Finsupp.coe_zero, Pi.zero_apply, hirotaD_zero_zero]

@[simp]
theorem hirotaPoly_C (c : R) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaPoly (MvPolynomial.C c) f g p = c * (f p * g p) := by
  rw [hirotaPoly_eq_polyWeightSum, polyWeightSum_C]
  simp only [Finsupp.coe_zero, Pi.zero_apply, hirotaD_zero_zero]

@[simp]
theorem hirotaPoly_monomial (m : Fin 2 →₀ ℕ) (c : R) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaPoly (MvPolynomial.monomial m c) f g p = c * hirotaD (m 0) (m 1) f g p :=
  polyWeightSum_monomial m c _

@[simp]
theorem hirotaPoly_X_zero (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaPoly (MvPolynomial.X 0) f g p = hirotaD 1 0 f g p := by
  rw [MvPolynomial.X, hirotaPoly_monomial, one_mul]
  simp

@[simp]
theorem hirotaPoly_X_one (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaPoly (MvPolynomial.X 1) f g p = hirotaD 0 1 f g p := by
  rw [MvPolynomial.X, hirotaPoly_monomial, one_mul]
  simp

@[simp]
theorem hirotaPoly_neg (P : MvPolynomial (Fin 2) R) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaPoly (-P) f g p = -hirotaPoly P f g p :=
  polyWeightSum_neg P _

@[simp]
theorem hirotaPoly_add (P Q : MvPolynomial (Fin 2) R) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaPoly (P + Q) f g p = hirotaPoly P f g p + hirotaPoly Q f g p :=
  polyWeightSum_add P Q _

@[simp]
theorem hirotaPoly_sub (P Q : MvPolynomial (Fin 2) R) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaPoly (P - Q) f g p = hirotaPoly P f g p - hirotaPoly Q f g p :=
  polyWeightSum_sub P Q _

@[simp]
theorem hirotaPoly_smul (c : R) (P : MvPolynomial (Fin 2) R) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaPoly (c • P) f g p = c * hirotaPoly P f g p :=
  polyWeightSum_smul c P _

@[simp]
theorem hirotaPoly_C_mul (c : R) (P : MvPolynomial (Fin 2) R) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaPoly (MvPolynomial.C c * P) f g p = c * hirotaPoly P f g p :=
  polyWeightSum_C_mul c P _

@[simp]
theorem hirotaPoly_sum {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) R)
    (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaPoly (∑ k ∈ s, P k) f g p = ∑ k ∈ s, hirotaPoly (P k) f g p :=
  polyWeightSum_sum s P _

@[simp]
theorem linearDiffPoly_zero (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    linearDiffPoly (0 : MvPolynomial (Fin 2) R) f p = 0 :=
  polyWeightSum_zero _

@[simp]
theorem linearDiffPoly_one (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    linearDiffPoly (1 : MvPolynomial (Fin 2) R) f p = f p := by
  rw [linearDiffPoly_eq_polyWeightSum, polyWeightSum_one]
  simp only [Finsupp.coe_zero, Pi.zero_apply, mixedPartial_zero_zero]

@[simp]
theorem linearDiffPoly_C (c : R) (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    linearDiffPoly (MvPolynomial.C c) f p = c * f p := by
  rw [linearDiffPoly_eq_polyWeightSum, polyWeightSum_C]
  simp only [Finsupp.coe_zero, Pi.zero_apply, mixedPartial_zero_zero]

@[simp]
theorem linearDiffPoly_monomial (m : Fin 2 →₀ ℕ) (c : R) (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    linearDiffPoly (MvPolynomial.monomial m c) f p = c * mixedPartial (m 0) (m 1) f p :=
  polyWeightSum_monomial m c _

@[simp]
theorem linearDiffPoly_X_zero (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    linearDiffPoly (MvPolynomial.X 0) f p = partialFst f p := by
  rw [MvPolynomial.X, linearDiffPoly_monomial, one_mul]
  simp

@[simp]
theorem linearDiffPoly_X_one (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    linearDiffPoly (MvPolynomial.X 1) f p = partialSnd f p := by
  rw [MvPolynomial.X, linearDiffPoly_monomial, one_mul]
  simp

@[simp]
theorem linearDiffPoly_neg (P : MvPolynomial (Fin 2) R) (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    linearDiffPoly (-P) f p = -linearDiffPoly P f p :=
  polyWeightSum_neg P _

@[simp]
theorem linearDiffPoly_add (P Q : MvPolynomial (Fin 2) R) (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    linearDiffPoly (P + Q) f p = linearDiffPoly P f p + linearDiffPoly Q f p :=
  polyWeightSum_add P Q _

@[simp]
theorem linearDiffPoly_sub (P Q : MvPolynomial (Fin 2) R) (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    linearDiffPoly (P - Q) f p = linearDiffPoly P f p - linearDiffPoly Q f p :=
  polyWeightSum_sub P Q _

@[simp]
theorem linearDiffPoly_smul (c : R) (P : MvPolynomial (Fin 2) R) (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    linearDiffPoly (c • P) f p = c * linearDiffPoly P f p :=
  polyWeightSum_smul c P _

@[simp]
theorem linearDiffPoly_C_mul (c : R) (P : MvPolynomial (Fin 2) R) (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    linearDiffPoly (MvPolynomial.C c * P) f p = c * linearDiffPoly P f p :=
  polyWeightSum_C_mul c P _

@[simp]
theorem linearDiffPoly_sum {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) R)
    (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    linearDiffPoly (∑ k ∈ s, P k) f p = ∑ k ∈ s, linearDiffPoly (P k) f p :=
  polyWeightSum_sum s P _

/-! #### Congruence, Regularity, Unit Laws, Swap, and Perturbation Hierarchy -/

/-- Local congruence for `hirotaPoly` on an open planar domain `Ω`. -/
theorem hirotaPoly_congrOn (P : MvPolynomial (Fin 2) R) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f₁ f₂ g₁ g₂ : ℝ × ℝ → R} {p : ℝ × ℝ} (hp : p ∈ Ω)
    (hf : EqOn f₁ f₂ Ω) (hg : EqOn g₁ g₂ Ω) :
    hirotaPoly P f₁ g₁ p = hirotaPoly P f₂ g₂ p := by
  rw [hirotaPoly_def, hirotaPoly_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hirotaD_congrOn hΩ hp hf hg]

/-- Local congruence for `linearDiffPoly` on an open planar domain `Ω`. -/
theorem linearDiffPoly_congrOn (P : MvPolynomial (Fin 2) R) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f₁ f₂ : ℝ × ℝ → R} {p : ℝ × ℝ} (hp : p ∈ Ω) (hf : EqOn f₁ f₂ Ω) :
    linearDiffPoly P f₁ p = linearDiffPoly P f₂ p := by
  rw [linearDiffPoly_def, linearDiffPoly_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mixedPartial_congrOn hΩ hp hf]

end HirotaPolynomial

end PlanarPDE

section HirotaPolynomial

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]

/-- If `f` and `g` are `C^(k + d)` on an open planar domain `Ω` and `P.totalDegree ≤ d`, then
`hirotaPoly P f g` is `C^k` on `Ω`. -/
theorem ContDiffOn.hirotaPoly {k : WithTop ℕ∞} {d : ℕ} {Ω : Set (ℝ × ℝ)}
    {f g : ℝ × ℝ → R} (P : MvPolynomial (Fin 2) R)
    (hf : ContDiffOn ℝ (k + (d : WithTop ℕ∞)) f Ω)
    (hg : ContDiffOn ℝ (k + (d : WithTop ℕ∞)) g Ω)
    (hd : P.totalDegree ≤ d) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ k (PlanarPDE.hirotaPoly P f g) Ω := by
  rw [show PlanarPDE.hirotaPoly P f g =
    fun p ↦ ∑ m ∈ P.support, P.coeff m * PlanarPDE.hirotaD (m 0) (m 1) f g p from rfl]
  refine ContDiffOn.sum fun m hm ↦ ?_
  have hle : k + ((m 0 + m 1 : ℕ) : WithTop ℕ∞) ≤ k + (d : WithTop ℕ∞) :=
    add_le_add_right
      (by exact_mod_cast PlanarPDE.add_le_of_mem_support_of_totalDegree_le hd hm) k
  exact contDiffOn_const.mul ((hf.of_le hle).hirotaD (m 0) (m 1) (hg.of_le hle) hΩ)

/-- If `f` is `C^(k + d)` on an open planar domain `Ω` and `P.totalDegree ≤ d`, then
`linearDiffPoly P f` is `C^k` on `Ω`. -/
theorem ContDiffOn.linearDiffPoly {k : WithTop ℕ∞} {d : ℕ} {Ω : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → R} (P : MvPolynomial (Fin 2) R)
    (hf : ContDiffOn ℝ (k + (d : WithTop ℕ∞)) f Ω)
    (hd : P.totalDegree ≤ d) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ k (PlanarPDE.linearDiffPoly P f) Ω := by
  rw [show PlanarPDE.linearDiffPoly P f =
    fun p ↦ ∑ m ∈ P.support, P.coeff m * PlanarPDE.mixedPartial (m 0) (m 1) f p from rfl]
  refine ContDiffOn.sum fun m hm ↦ ?_
  have hle : k + ((m 0 + m 1 : ℕ) : WithTop ℕ∞) ≤ k + (d : WithTop ℕ∞) :=
    add_le_add_right
      (by exact_mod_cast PlanarPDE.add_le_of_mem_support_of_totalDegree_le hd hm) k
  exact contDiffOn_const.mul ((hf.of_le hle).mixedPartial (m 0) (m 1) hΩ)

end HirotaPolynomial

namespace PlanarPDE

section HirotaPolynomial

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]

/-- Right unit law: `P(D_x, D_y)(f · 1) = P(∂_x, ∂_y) f`. -/
theorem hirotaPoly_one_right (P : MvPolynomial (Fin 2) R) (f : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaPoly P f (fun _ ↦ 1) p = linearDiffPoly P f p := by
  rw [hirotaPoly_def, linearDiffPoly_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hirotaD_one_right]

/-- Left unit law: `P(D_x, D_y)(1 · g) = P(-∂_x, -∂_y) g`. -/
theorem hirotaPoly_one_left (P : MvPolynomial (Fin 2) R) (g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaPoly P (fun _ ↦ 1) g p = linearDiffPoly (reflectHirotaPoly P) g p := by
  rw [hirotaPoly_def, linearDiffPoly_def, support_reflectHirotaPoly]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hirotaD_one_left, coeff_reflectHirotaPoly]
  ring

/-- Exchange reflection identity: `P(D_x, D_y)(g · f) = P(-D_x, -D_y)(f · g)`. -/
theorem hirotaPoly_swap (P : MvPolynomial (Fin 2) R) (f g : ℝ × ℝ → R) (p : ℝ × ℝ) :
    hirotaPoly P g f p = hirotaPoly (reflectHirotaPoly P) f g p := by
  rw [hirotaPoly_def, hirotaPoly_def, support_reflectHirotaPoly]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hirotaD_swap, coeff_reflectHirotaPoly]
  ring

/-- **Finite-order perturbation expansion** for `P(D_x, D_y)`: if `P.totalDegree ≤ d` and
`F_0, ..., F_K, G_0, ..., G_L ∈ C^d(Ω; R)` on an open planar domain `Ω`, then expanding
`P(D_x, D_y)((∑_{k=0}^K ε^k F_k) · (∑_{l=0}^L ε^l G_l))` collects powers of `ε` via
antidiagonal pairings. -/
theorem hirotaPoly_perturbation (P : MvPolynomial (Fin 2) R) {d : ℕ} (hd : P.totalDegree ≤ d)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {K L : ℕ} {F G : ℕ → ℝ × ℝ → R}
    (hF : ∀ k ≤ K, ContDiffOn ℝ (d : WithTop ℕ∞) (F k) Ω)
    (hG : ∀ l ≤ L, ContDiffOn ℝ (d : WithTop ℕ∞) (G l) Ω)
    (ε : R) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    hirotaPoly P (fun q ↦ ∑ k ∈ Finset.range (K + 1), ε ^ k * F k q)
      (fun q ↦ ∑ l ∈ Finset.range (L + 1), ε ^ l * G l q) p =
      ∑ r ∈ Finset.range (K + L + 1), ε ^ r *
        ∑ kl ∈ (Finset.antidiagonal r).filter (fun kl ↦ kl.1 ≤ K ∧ kl.2 ≤ L),
          hirotaPoly P (F kl.1) (G kl.2) p := by
  have hterm :
      hirotaPoly P (fun q ↦ ∑ k ∈ Finset.range (K + 1), ε ^ k * F k q)
        (fun q ↦ ∑ l ∈ Finset.range (L + 1), ε ^ l * G l q) p =
      ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (L + 1),
        ε ^ (k + l) * hirotaPoly P (F k) (G l) p := by
    rw [hirotaPoly_def]
    calc
      ∑ m ∈ P.support, P.coeff m *
          hirotaD (m 0) (m 1) (fun q ↦ ∑ k ∈ Finset.range (K + 1), ε ^ k * F k q)
            (fun q ↦ ∑ l ∈ Finset.range (L + 1), ε ^ l * G l q) p
        = ∑ m ∈ P.support, ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (L + 1),
            P.coeff m * (ε ^ (k + l) * hirotaD (m 0) (m 1) (F k) (G l) p) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hdeg : ((m 0 + m 1 : ℕ) : WithTop ℕ∞) ≤ (d : WithTop ℕ∞) := by
            exact_mod_cast add_le_of_mem_support_of_totalDegree_le hd hm
          have hFc : ∀ k ∈ Finset.range (K + 1),
              ContDiffOn ℝ ((m 0 + m 1 : ℕ) : WithTop ℕ∞) (fun q ↦ ε ^ k * F k q) Ω :=
            fun k hk ↦ contDiffOn_const.mul
              ((hF k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).of_le hdeg)
          have hGc : ∀ l ∈ Finset.range (L + 1),
              ContDiffOn ℝ ((m 0 + m 1 : ℕ) : WithTop ℕ∞) (fun q ↦ ε ^ l * G l q) Ω :=
            fun l hl ↦ contDiffOn_const.mul
              ((hG l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).of_le hdeg)
          rw [hirotaD_sum_left (Finset.range (K + 1)) hΩ _ hFc hp, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hFkc : ContDiffOn ℝ ((m 0 + m 1 : ℕ) : WithTop ℕ∞) (F k) Ω :=
            (hF k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).of_le hdeg
          rw [hirotaD_const_mul_left hΩ (ε ^ k) hFkc hp,
            hirotaD_sum_right (Finset.range (L + 1)) hΩ (F k) hGc hp, Finset.mul_sum,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hGlc : ContDiffOn ℝ ((m 0 + m 1 : ℕ) : WithTop ℕ∞) (G l) Ω :=
            (hG l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).of_le hdeg
          rw [hirotaD_const_mul_right hΩ (ε ^ l) hGlc hp, pow_add]
          ring
      _ = ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (L + 1),
            ε ^ (k + l) * hirotaPoly P (F k) (G l) p := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hirotaPoly_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
  rw [hterm, ← Finset.sum_product']
  have hmaps : Set.MapsTo (fun kl : ℕ × ℕ ↦ kl.1 + kl.2)
      ↑(Finset.range (K + 1) ×ˢ Finset.range (L + 1)) ↑(Finset.range (K + L + 1)) := by
    intro kl hkl
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hkl ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfilt : (Finset.range (K + 1) ×ˢ Finset.range (L + 1)).filter (fun kl ↦ kl.1 + kl.2 = r) =
      (Finset.antidiagonal r).filter (fun kl ↦ kl.1 ≤ K ∧ kl.2 ≤ L) := by
    ext ⟨k, l⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff,
      Finset.mem_antidiagonal]
    tauto
  rw [hfilt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  rw [Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hkl).1]

end HirotaPolynomial

/-! ### 2. Exponential Phase and Resonant Linear-Phase Eigenfunctions -/

section ExponentialEigenfunctions

private lemma eval_two_eq {R : Type*} [CommRing R] (α β : R) (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.eval ![α, β] P = ∑ m ∈ P.support, P.coeff m * (α ^ m 0 * β ^ m 1) := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Fin.prod_univ_two]

private lemma eval_two_pderiv_zero {R : Type*} [CommRing R] (α β : R)
    (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.eval ![α, β] (MvPolynomial.pderiv 0 P) =
      ∑ m ∈ P.support, P.coeff m * ((m 0 : R) * α ^ (m 0 - 1) * β ^ m 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial]
  have hprod : (m - Finsupp.single 0 1).prod (fun j e ↦ ![α, β] j ^ e) =
      α ^ (m 0 - 1) * β ^ m 1 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp
  rw [hprod]
  ring

private lemma eval_two_pderiv_one {R : Type*} [CommRing R] (α β : R)
    (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.eval ![α, β] (MvPolynomial.pderiv 1 P) =
      ∑ m ∈ P.support, P.coeff m * (α ^ m 0 * ((m 1 : R) * β ^ (m 1 - 1))) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial]
  have hprod : (m - Finsupp.single 1 1).prod (fun j e ↦ ![α, β] j ^ e) =
      α ^ m 0 * β ^ (m 1 - 1) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp
  rw [hprod]
  ring

private lemma natCast_succ_mul_pow_eq {R : Type*} [CommRing R] (k : ℕ) (lam : R) :
    lam ^ k + (k : R) * lam ^ (k - 1) * lam = ((k + 1 : ℕ) : R) * lam ^ k := by
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.cast_succ]
    rw [pow_succ']
    ring

private lemma hasDerivAt_linear_mul_exp_1d {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {E : 𝕜 → 𝕜} (hE : ∀ z : 𝕜, HasDerivAt E (E z) z)
    (k : ℕ) (p q lam δ : 𝕜) (s : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        (lam ^ k * (p * (t • (1 : 𝕜)) + q) + p * ((k : 𝕜) * lam ^ (k - 1))) *
          E (lam * (t • (1 : 𝕜)) + δ))
      ((lam ^ (k + 1) * (p * (s • (1 : 𝕜)) + q) + p * (((k + 1 : ℕ) : 𝕜) * lam ^ k)) *
        E (lam * (s • (1 : 𝕜)) + δ))
      s := by
  have hs : HasDerivAt (fun t : ℝ ↦ t • (1 : 𝕜)) (1 : 𝕜) s :=
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : 𝕜)).hasFDerivAt (x := s)).hasDerivAt.congr_deriv
      (one_smul ℝ (1 : 𝕜))
  have hlin : HasDerivAt
      (fun t : ℝ ↦ lam ^ k * (p * (t • (1 : 𝕜)) + q) + p * ((k : 𝕜) * lam ^ (k - 1)))
      (lam ^ k * (p * 1)) s :=
    (((hs.const_mul p).add_const q).const_mul (lam ^ k)).add_const _
  have hexp : HasDerivAt (fun t : ℝ ↦ E (lam * (t • (1 : 𝕜)) + δ))
      (lam * E (lam * (s • (1 : 𝕜)) + δ)) s := by
    have hcomp := (hE (lam * (s • (1 : 𝕜)) + δ)).scomp s ((hs.const_mul lam).add_const δ)
    simpa only [Function.comp_def, mul_one, smul_eq_mul] using hcomp
  convert hlin.mul hexp using 1
  symm
  calc
    lam ^ k * (p * 1) * E (lam * (s • (1 : 𝕜)) + δ) +
        (lam ^ k * (p * (s • (1 : 𝕜)) + q) + p * ((k : 𝕜) * lam ^ (k - 1))) *
          (lam * E (lam * (s • (1 : 𝕜)) + δ))
      = (lam ^ k * lam * (p * (s • (1 : 𝕜)) + q) +
          p * (lam ^ k + (k : 𝕜) * lam ^ (k - 1) * lam)) *
            E (lam * (s • (1 : 𝕜)) + δ) := by ring
    _ = (lam ^ (k + 1) * (p * (s • (1 : 𝕜)) + q) + p * (((k + 1 : ℕ) : 𝕜) * lam ^ k)) *
          E (lam * (s • (1 : 𝕜)) + δ) := by
      rw [← pow_succ, natCast_succ_mul_pow_eq]

private lemma iteratedDeriv_linear_mul_exp_1d {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {E : 𝕜 → 𝕜} (hE : ∀ z : 𝕜, HasDerivAt E (E z) z)
    (k : ℕ) (p q lam δ : 𝕜) (s : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (p * (t • (1 : 𝕜)) + q) * E (lam * (t • (1 : 𝕜)) + δ)) s =
      (lam ^ k * (p * (s • (1 : 𝕜)) + q) + p * ((k : 𝕜) * lam ^ (k - 1))) *
        E (lam * (s • (1 : 𝕜)) + δ) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k
        (fun t : ℝ ↦ (p * (t • (1 : 𝕜)) + q) * E (lam * (t • (1 : 𝕜)) + δ)) =
        fun t : ℝ ↦ (lam ^ k * (p * (t • (1 : 𝕜)) + q) + p * ((k : 𝕜) * lam ^ (k - 1))) *
          E (lam * (t • (1 : 𝕜)) + δ) := funext ih
    rw [hfun]
    exact (hasDerivAt_linear_mul_exp_1d hE k p q lam δ s).deriv

private lemma mixedPartial_linear_mul_exp_gen {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {E : 𝕜 → 𝕜} (hE : ∀ z : 𝕜, HasDerivAt E (E z) z)
    (m n : ℕ) (a b c α β γ : 𝕜) (p : ℝ × ℝ) :
    mixedPartial m n
      (fun q : ℝ × ℝ ↦
        (a * (q.1 • (1 : 𝕜)) + b * (q.2 • (1 : 𝕜)) + c) *
          E (α * (q.1 • (1 : 𝕜)) + β * (q.2 • (1 : 𝕜)) + γ)) p =
      (α ^ m * β ^ n * (a * (p.1 • (1 : 𝕜)) + b * (p.2 • (1 : 𝕜)) + c) +
        a * ((m : 𝕜) * α ^ (m - 1) * β ^ n) +
        b * (α ^ m * ((n : 𝕜) * β ^ (n - 1)))) *
        E (α * (p.1 • (1 : 𝕜)) + β * (p.2 • (1 : 𝕜)) + γ) := by
  have hsnd : ∀ q : ℝ × ℝ,
      iteratedPartialSnd n
        (fun r : ℝ × ℝ ↦
          (a * (r.1 • (1 : 𝕜)) + b * (r.2 • (1 : 𝕜)) + c) *
            E (α * (r.1 • (1 : 𝕜)) + β * (r.2 • (1 : 𝕜)) + γ)) q =
        ((β ^ n * a) * (q.1 • (1 : 𝕜)) +
          (β ^ n * (b * (q.2 • (1 : 𝕜)) + c) + b * ((n : 𝕜) * β ^ (n - 1)))) *
          E (α * (q.1 • (1 : 𝕜)) + (β * (q.2 • (1 : 𝕜)) + γ)) := by
    intro q
    rw [iteratedPartialSnd_def]
    have h1 := iteratedDeriv_linear_mul_exp_1d hE n b (a * (q.1 • (1 : 𝕜)) + c) β
      (α * (q.1 • (1 : 𝕜)) + γ) q.2
    have hfun : (fun y : ℝ ↦
        (a * (q.1 • (1 : 𝕜)) + b * (y • (1 : 𝕜)) + c) *
          E (α * (q.1 • (1 : 𝕜)) + β * (y • (1 : 𝕜)) + γ)) =
        fun t : ℝ ↦ (b * (t • (1 : 𝕜)) + (a * (q.1 • (1 : 𝕜)) + c)) *
          E (β * (t • (1 : 𝕜)) + (α * (q.1 • (1 : 𝕜)) + γ)) := by
      ext t
      congr 1
      · ring
      · exact congrArg E (by ring)
    rw [hfun, h1]
    congr 1
    · ring
    · exact congrArg E (by ring)
  rw [mixedPartial_def, iteratedPartialFst_def]
  simp_rw [hsnd]
  have h2 := iteratedDeriv_linear_mul_exp_1d hE m (β ^ n * a)
    (β ^ n * (b * (p.2 • (1 : 𝕜)) + c) + b * ((n : 𝕜) * β ^ (n - 1))) α
    (β * (p.2 • (1 : 𝕜)) + γ) p.1
  rw [h2]
  congr 1
  · ring
  · exact congrArg E (by ring)

private lemma mixedPartial_exp_gen {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {E : 𝕜 → 𝕜} (hE : ∀ z : 𝕜, HasDerivAt E (E z) z)
    (m n : ℕ) (c α β γ : 𝕜) (p : ℝ × ℝ) :
    mixedPartial m n
      (fun q : ℝ × ℝ ↦ c * E (α * (q.1 • (1 : 𝕜)) + β * (q.2 • (1 : 𝕜)) + γ)) p =
      α ^ m * β ^ n * (c * E (α * (p.1 • (1 : 𝕜)) + β * (p.2 • (1 : 𝕜)) + γ)) := by
  simpa [mul_assoc] using mixedPartial_linear_mul_exp_gen hE m n 0 0 c α β γ p

private lemma hirotaD_exp_exp_gen {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {E : 𝕜 → 𝕜} (hE : ∀ z : 𝕜, HasDerivAt E (E z) z)
    (hE_add : ∀ z w : 𝕜, E (z + w) = E z * E w)
    (m n : ℕ) (c₁ c₂ α₁ β₁ γ₁ α₂ β₂ γ₂ : 𝕜) (p : ℝ × ℝ) :
    hirotaD m n
      (fun q : ℝ × ℝ ↦ c₁ * E (α₁ * (q.1 • (1 : 𝕜)) + β₁ * (q.2 • (1 : 𝕜)) + γ₁))
      (fun q : ℝ × ℝ ↦ c₂ * E (α₂ * (q.1 • (1 : 𝕜)) + β₂ * (q.2 • (1 : 𝕜)) + γ₂)) p =
      (α₁ - α₂) ^ m * (β₁ - β₂) ^ n *
        (c₁ * c₂ *
          E ((α₁ * (p.1 • (1 : 𝕜)) + β₁ * (p.2 • (1 : 𝕜)) + γ₁) +
            (α₂ * (p.1 • (1 : 𝕜)) + β₂ * (p.2 • (1 : 𝕜)) + γ₂))) := by
  rw [hirotaD_def]
  simp_rw [mixedPartial_exp_gen hE]
  set e₁ := E (α₁ * (p.1 • (1 : 𝕜)) + β₁ * (p.2 • (1 : 𝕜)) + γ₁)
  set e₂ := E (α₂ * (p.1 • (1 : 𝕜)) + β₂ * (p.2 • (1 : 𝕜)) + γ₂)
  calc
    ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        (-1 : 𝕜) ^ (m - i) * (-1 : 𝕜) ^ (n - j) * ((m.choose i * n.choose j : ℕ) : 𝕜) *
          (α₁ ^ i * β₁ ^ j * (c₁ * e₁)) * (α₂ ^ (m - i) * β₂ ^ (n - j) * (c₂ * e₂))
      = (∑ i ∈ Finset.range (m + 1), α₁ ^ i * (-α₂) ^ (m - i) * (m.choose i : 𝕜)) *
          (∑ j ∈ Finset.range (n + 1), β₁ ^ j * (-β₂) ^ (n - j) * (n.choose j : 𝕜)) *
            (c₁ * c₂ * (e₁ * e₂)) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [neg_pow, neg_pow, Nat.cast_mul]
        ring
    _ = (α₁ - α₂) ^ m * (β₁ - β₂) ^ n * (c₁ * c₂ * E (_ + _)) := by
        rw [← add_pow, ← add_pow, ← sub_eq_add_neg, ← sub_eq_add_neg, hE_add]

private lemma hirotaPoly_exp_exp_gen {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {E : 𝕜 → 𝕜} (hE : ∀ z : 𝕜, HasDerivAt E (E z) z)
    (hE_add : ∀ z w : 𝕜, E (z + w) = E z * E w)
    (P : MvPolynomial (Fin 2) 𝕜) (c₁ c₂ α₁ β₁ γ₁ α₂ β₂ γ₂ : 𝕜) (p : ℝ × ℝ) :
    hirotaPoly P
      (fun q : ℝ × ℝ ↦ c₁ * E (α₁ * (q.1 • (1 : 𝕜)) + β₁ * (q.2 • (1 : 𝕜)) + γ₁))
      (fun q : ℝ × ℝ ↦ c₂ * E (α₂ * (q.1 • (1 : 𝕜)) + β₂ * (q.2 • (1 : 𝕜)) + γ₂)) p =
      MvPolynomial.eval ![α₁ - α₂, β₁ - β₂] P *
        (c₁ * c₂ *
          E ((α₁ * (p.1 • (1 : 𝕜)) + β₁ * (p.2 • (1 : 𝕜)) + γ₁) +
            (α₂ * (p.1 • (1 : 𝕜)) + β₂ * (p.2 • (1 : 𝕜)) + γ₂))) := by
  rw [hirotaPoly_def, eval_two_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hirotaD_exp_exp_gen hE hE_add]
  ring

private lemma linearDiffPoly_linear_mul_exp_gen {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {E : 𝕜 → 𝕜} (hE : ∀ z : 𝕜, HasDerivAt E (E z) z)
    (P : MvPolynomial (Fin 2) 𝕜) (a b c α β γ : 𝕜) (p : ℝ × ℝ) :
    linearDiffPoly P
      (fun q : ℝ × ℝ ↦
        (a * (q.1 • (1 : 𝕜)) + b * (q.2 • (1 : 𝕜)) + c) *
          E (α * (q.1 • (1 : 𝕜)) + β * (q.2 • (1 : 𝕜)) + γ)) p =
      (MvPolynomial.eval ![α, β] P * (a * (p.1 • (1 : 𝕜)) + b * (p.2 • (1 : 𝕜)) + c) +
        a * MvPolynomial.eval ![α, β] (MvPolynomial.pderiv 0 P) +
        b * MvPolynomial.eval ![α, β] (MvPolynomial.pderiv 1 P)) *
        E (α * (p.1 • (1 : 𝕜)) + β * (p.2 • (1 : 𝕜)) + γ) := by
  rw [linearDiffPoly_def, eval_two_eq, eval_two_pderiv_zero, eval_two_pderiv_one,
    Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mixedPartial_linear_mul_exp_gen hE]
  ring

private lemma hirotaPoly_linear_mul_exp_exp_gen {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {E : 𝕜 → 𝕜} (hE : ∀ z : 𝕜, HasDerivAt E (E z) z)
    (hE_add : ∀ z w : 𝕜, E (z + w) = E z * E w) (hE_cont : ContDiff ℝ ⊤ E)
    (P : MvPolynomial (Fin 2) 𝕜) (a b c c₂ α₁ β₁ γ₁ α₂ β₂ γ₂ : 𝕜) (p : ℝ × ℝ) :
    hirotaPoly P
      (fun q : ℝ × ℝ ↦
        (a * (q.1 • (1 : 𝕜)) + b * (q.2 • (1 : 𝕜)) + c) *
          E (α₁ * (q.1 • (1 : 𝕜)) + β₁ * (q.2 • (1 : 𝕜)) + γ₁))
      (fun q : ℝ × ℝ ↦ c₂ * E (α₂ * (q.1 • (1 : 𝕜)) + β₂ * (q.2 • (1 : 𝕜)) + γ₂)) p =
      c₂ *
        (MvPolynomial.eval ![α₁ - α₂, β₁ - β₂] P *
            (a * (p.1 • (1 : 𝕜)) + b * (p.2 • (1 : 𝕜)) + c) +
          a * MvPolynomial.eval ![α₁ - α₂, β₁ - β₂] (MvPolynomial.pderiv 0 P) +
          b * MvPolynomial.eval ![α₁ - α₂, β₁ - β₂] (MvPolynomial.pderiv 1 P)) *
        E ((α₁ * (p.1 • (1 : 𝕜)) + β₁ * (p.2 • (1 : 𝕜)) + γ₁) +
          (α₂ * (p.1 • (1 : 𝕜)) + β₂ * (p.2 • (1 : 𝕜)) + γ₂)) := by
  have hfst : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ q.1 • (1 : 𝕜)) := contDiff_fst.smul contDiff_const
  have hsnd : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ q.2 • (1 : 𝕜)) := contDiff_snd.smul contDiff_const
  have hf : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦
      (a * (q.1 • (1 : 𝕜)) + b * (q.2 • (1 : 𝕜)) + c) *
        E (α₁ * (q.1 • (1 : 𝕜)) + β₁ * (q.2 • (1 : 𝕜)) + γ₁)) :=
    (((contDiff_const.mul hfst).add (contDiff_const.mul hsnd)).add contDiff_const).mul
      (hE_cont.comp (((contDiff_const.mul hfst).add (contDiff_const.mul hsnd)).add contDiff_const))
  have hg : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦
      c₂ * E (α₂ * (q.1 • (1 : 𝕜)) + β₂ * (q.2 • (1 : 𝕜)) + γ₂)) :=
    contDiff_const.mul
      (hE_cont.comp (((contDiff_const.mul hfst).add (contDiff_const.mul hsnd)).add contDiff_const))
  let ℓp : 𝕜 := a * (p.1 • (1 : 𝕜)) + b * (p.2 • (1 : 𝕜)) + c
  let ηp : 𝕜 :=
    (α₁ * (p.1 • (1 : 𝕜)) + β₁ * (p.2 • (1 : 𝕜)) + γ₁) +
      (α₂ * (p.1 • (1 : 𝕜)) + β₂ * (p.2 • (1 : 𝕜)) + γ₂)
  have hshift :
      (fun h : ℝ × ℝ ↦
        ((a * ((p.1 + h.1) • (1 : 𝕜)) + b * ((p.2 + h.2) • (1 : 𝕜)) + c) *
            E (α₁ * ((p.1 + h.1) • (1 : 𝕜)) + β₁ * ((p.2 + h.2) • (1 : 𝕜)) + γ₁)) *
          (c₂ * E (α₂ * ((p.1 - h.1) • (1 : 𝕜)) + β₂ * ((p.2 - h.2) • (1 : 𝕜)) + γ₂))) =
      fun h : ℝ × ℝ ↦
        ((c₂ * a) * (h.1 • (1 : 𝕜)) + (c₂ * b) * (h.2 • (1 : 𝕜)) + c₂ * ℓp) *
          E ((α₁ - α₂) * (h.1 • (1 : 𝕜)) + (β₁ - β₂) * (h.2 • (1 : 𝕜)) + ηp) := by
    ext h
    rw [← mul_assoc, mul_comm _ c₂, ← mul_assoc, mul_assoc (_ * _) (E _) (E _), ← hE_add]
    simp only [add_smul, sub_smul, ℓp, ηp]
    congr 1
    · ring
    · exact congrArg E (by ring)
  have hpoly :
      hirotaPoly P
        (fun q : ℝ × ℝ ↦
          (a * (q.1 • (1 : 𝕜)) + b * (q.2 • (1 : 𝕜)) + c) *
            E (α₁ * (q.1 • (1 : 𝕜)) + β₁ * (q.2 • (1 : 𝕜)) + γ₁))
        (fun q : ℝ × ℝ ↦ c₂ * E (α₂ * (q.1 • (1 : 𝕜)) + β₂ * (q.2 • (1 : 𝕜)) + γ₂)) p =
      linearDiffPoly P
        (fun h : ℝ × ℝ ↦
          ((c₂ * a) * (h.1 • (1 : 𝕜)) + (c₂ * b) * (h.2 • (1 : 𝕜)) + c₂ * ℓp) *
            E ((α₁ - α₂) * (h.1 • (1 : 𝕜)) + (β₁ - β₂) * (h.2 • (1 : 𝕜)) + ηp)) (0, 0) := by
    rw [hirotaPoly_def, linearDiffPoly_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hirotaD_eq_mixedPartial_shift isOpen_univ (hf.contDiffOn.of_le le_top)
      (hg.contDiffOn.of_le le_top) (Set.mem_univ p), hshift]
  rw [hpoly, linearDiffPoly_linear_mul_exp_gen hE]
  simp only [zero_smul, mul_zero, add_zero, zero_add]
  ring

/-! #### Real Exponential Eigenfunctions (`Real.exp`) -/

/-- Mixed partial derivatives of a planar real exponential phase `exp (α x + β y + γ)`. -/
theorem mixedPartial_exp_real (m n : ℕ) (α β γ : ℝ) (p : ℝ × ℝ) :
    mixedPartial m n (fun q ↦ Real.exp (α * q.1 + β * q.2 + γ)) p =
      α ^ m * β ^ n * Real.exp (α * p.1 + β * p.2 + γ) := by
  simpa using mixedPartial_exp_gen Real.hasDerivAt_exp m n 1 α β γ p

/-- Hirota bilinear `D`-operator applied to two scalar-multiple real exponential phases
`c₁ exp η₁` and `c₂ exp η₂`. -/
theorem hirotaD_exp_exp_real (m n : ℕ) (c₁ c₂ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ) (p : ℝ × ℝ) :
    hirotaD m n (fun q ↦ c₁ * Real.exp (α₁ * q.1 + β₁ * q.2 + γ₁))
      (fun q ↦ c₂ * Real.exp (α₂ * q.1 + β₂ * q.2 + γ₂)) p =
      (α₁ - α₂) ^ m * (β₁ - β₂) ^ n *
        (c₁ * c₂ * Real.exp ((α₁ * p.1 + β₁ * p.2 + γ₁) + (α₂ * p.1 + β₂ * p.2 + γ₂))) := by
  simpa using hirotaD_exp_exp_gen Real.hasDerivAt_exp Real.exp_add m n c₁ c₂ α₁ β₁ γ₁ α₂ β₂ γ₂ p

/-- **Real exponential phase eigenfunction identity**:
`P(D_x, D_y)(c₁ e^{η₁} · c₂ e^{η₂}) = P(α₁ - α₂, β₁ - β₂) c₁ c₂ e^{η₁ + η₂}`. -/
theorem hirotaPoly_exp_exp_real (P : MvPolynomial (Fin 2) ℝ)
    (c₁ c₂ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ) (p : ℝ × ℝ) :
    hirotaPoly P (fun q ↦ c₁ * Real.exp (α₁ * q.1 + β₁ * q.2 + γ₁))
      (fun q ↦ c₂ * Real.exp (α₂ * q.1 + β₂ * q.2 + γ₂)) p =
      MvPolynomial.eval ![α₁ - α₂, β₁ - β₂] P *
        (c₁ * c₂ * Real.exp ((α₁ * p.1 + β₁ * p.2 + γ₁) + (α₂ * p.1 + β₂ * p.2 + γ₂))) := by
  simpa using hirotaPoly_exp_exp_gen Real.hasDerivAt_exp Real.exp_add P c₁ c₂ α₁ β₁ γ₁ α₂ β₂ γ₂ p

/-- Diagonal real exponential phase identity:
`P(D_x, D_y)(c e^η · c e^η) = P(0, 0) c^2 e^{2η}`. -/
theorem hirotaPoly_exp_self_real (P : MvPolynomial (Fin 2) ℝ) (c α β γ : ℝ) (p : ℝ × ℝ) :
    hirotaPoly P (fun q ↦ c * Real.exp (α * q.1 + β * q.2 + γ))
      (fun q ↦ c * Real.exp (α * q.1 + β * q.2 + γ)) p =
      MvPolynomial.eval ![0, 0] P * (c ^ 2 * Real.exp (2 * (α * p.1 + β * p.2 + γ))) := by
  rw [hirotaPoly_exp_exp_real, sub_self, sub_self, ← two_mul, ← sq]

/-- Every real Hirota differential polynomial with zero constant term (`P(0, 0) = 0`) annihilates
equal exponential phases `c e^η · c e^η`. -/
theorem hirotaPoly_exp_self_eq_zero_real {P : MvPolynomial (Fin 2) ℝ}
    (hP : MvPolynomial.eval ![0, 0] P = 0) (c α β γ : ℝ) (p : ℝ × ℝ) :
    hirotaPoly P (fun q ↦ c * Real.exp (α * q.1 + β * q.2 + γ))
      (fun q ↦ c * Real.exp (α * q.1 + β * q.2 + γ)) p = 0 := by
  rw [hirotaPoly_exp_self_real, hP, zero_mul]

/-- Mixed partial derivatives of a real linear-times-exponential resonant mode
`(a x + b y + c) e^η`. -/
theorem mixedPartial_linear_mul_exp_real (m n : ℕ) (a b c α β γ : ℝ) (p : ℝ × ℝ) :
    mixedPartial m n (fun q ↦ (a * q.1 + b * q.2 + c) * Real.exp (α * q.1 + β * q.2 + γ)) p =
      (α ^ m * β ^ n * (a * p.1 + b * p.2 + c) +
        a * ((m : ℝ) * α ^ (m - 1) * β ^ n) +
        b * (α ^ m * ((n : ℝ) * β ^ (n - 1)))) *
        Real.exp (α * p.1 + β * p.2 + γ) := by
  simpa using mixedPartial_linear_mul_exp_gen Real.hasDerivAt_exp m n a b c α β γ p

/-- Linear differential polynomial applied to a real resonant mode `(a x + b y + c) e^η`, expressed
via `MvPolynomial.pderiv 0 P` and `MvPolynomial.pderiv 1 P`. -/
theorem linearDiffPoly_linear_mul_exp_real (P : MvPolynomial (Fin 2) ℝ)
    (a b c α β γ : ℝ) (p : ℝ × ℝ) :
    linearDiffPoly P (fun q ↦ (a * q.1 + b * q.2 + c) * Real.exp (α * q.1 + β * q.2 + γ)) p =
      (MvPolynomial.eval ![α, β] P * (a * p.1 + b * p.2 + c) +
        a * MvPolynomial.eval ![α, β] (MvPolynomial.pderiv 0 P) +
        b * MvPolynomial.eval ![α, β] (MvPolynomial.pderiv 1 P)) *
        Real.exp (α * p.1 + β * p.2 + γ) := by
  simpa using linearDiffPoly_linear_mul_exp_gen Real.hasDerivAt_exp P a b c α β γ p

/-- **Real resonant linear-phase Hirota identity**:
`P(D_x, D_y)((ℓ e^{η₁}) · (c₂ e^{η₂})) =`
`c₂ (P(Δα, Δβ) ℓ + a (∂_{X₁} P)(Δα, Δβ) + b (∂_{X₂} P)(Δα, Δβ)) e^{η₁ + η₂}`. -/
theorem hirotaPoly_linear_mul_exp_exp_real (P : MvPolynomial (Fin 2) ℝ)
    (a b c c₂ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ) (p : ℝ × ℝ) :
    hirotaPoly P
      (fun q ↦ (a * q.1 + b * q.2 + c) * Real.exp (α₁ * q.1 + β₁ * q.2 + γ₁))
      (fun q ↦ c₂ * Real.exp (α₂ * q.1 + β₂ * q.2 + γ₂)) p =
      c₂ * (MvPolynomial.eval ![α₁ - α₂, β₁ - β₂] P * (a * p.1 + b * p.2 + c) +
          a * MvPolynomial.eval ![α₁ - α₂, β₁ - β₂] (MvPolynomial.pderiv 0 P) +
          b * MvPolynomial.eval ![α₁ - α₂, β₁ - β₂] (MvPolynomial.pderiv 1 P)) *
        Real.exp ((α₁ * p.1 + β₁ * p.2 + γ₁) + (α₂ * p.1 + β₂ * p.2 + γ₂)) := by
  simpa using hirotaPoly_linear_mul_exp_exp_gen Real.hasDerivAt_exp Real.exp_add Real.contDiff_exp
    P a b c c₂ α₁ β₁ γ₁ α₂ β₂ γ₂ p

/-! #### Complex Exponential Eigenfunctions (`Complex.exp`) -/

/-- Mixed partial derivatives of a planar complex exponential phase `exp (α x + β y + γ)`. -/
theorem mixedPartial_exp_complex (m n : ℕ) (α β γ : ℂ) (p : ℝ × ℝ) :
    mixedPartial m n (fun q ↦ Complex.exp (α * q.1 + β * q.2 + γ)) p =
      α ^ m * β ^ n * Complex.exp (α * p.1 + β * p.2 + γ) := by
  simpa [Complex.real_smul] using mixedPartial_exp_gen Complex.hasDerivAt_exp m n 1 α β γ p

/-- Hirota bilinear `D`-operator applied to two scalar-multiple complex exponential phases
`c₁ exp η₁` and `c₂ exp η₂`. -/
theorem hirotaD_exp_exp_complex (m n : ℕ) (c₁ c₂ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ) (p : ℝ × ℝ) :
    hirotaD m n (fun q ↦ c₁ * Complex.exp (α₁ * q.1 + β₁ * q.2 + γ₁))
      (fun q ↦ c₂ * Complex.exp (α₂ * q.1 + β₂ * q.2 + γ₂)) p =
      (α₁ - α₂) ^ m * (β₁ - β₂) ^ n *
        (c₁ * c₂ * Complex.exp ((α₁ * p.1 + β₁ * p.2 + γ₁) + (α₂ * p.1 + β₂ * p.2 + γ₂))) := by
  simpa [Complex.real_smul] using
    hirotaD_exp_exp_gen Complex.hasDerivAt_exp Complex.exp_add m n c₁ c₂ α₁ β₁ γ₁ α₂ β₂ γ₂ p

/-- **Complex exponential phase eigenfunction identity**:
`P(D_x, D_y)(c₁ e^{η₁} · c₂ e^{η₂}) = P(α₁ - α₂, β₁ - β₂) c₁ c₂ e^{η₁ + η₂}`. -/
theorem hirotaPoly_exp_exp_complex (P : MvPolynomial (Fin 2) ℂ)
    (c₁ c₂ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ) (p : ℝ × ℝ) :
    hirotaPoly P (fun q ↦ c₁ * Complex.exp (α₁ * q.1 + β₁ * q.2 + γ₁))
      (fun q ↦ c₂ * Complex.exp (α₂ * q.1 + β₂ * q.2 + γ₂)) p =
      MvPolynomial.eval ![α₁ - α₂, β₁ - β₂] P *
        (c₁ * c₂ * Complex.exp ((α₁ * p.1 + β₁ * p.2 + γ₁) + (α₂ * p.1 + β₂ * p.2 + γ₂))) := by
  simpa [Complex.real_smul] using
    hirotaPoly_exp_exp_gen Complex.hasDerivAt_exp Complex.exp_add P c₁ c₂ α₁ β₁ γ₁ α₂ β₂ γ₂ p

/-- Diagonal complex exponential phase identity:
`P(D_x, D_y)(c e^η · c e^η) = P(0, 0) c^2 e^{2η}`. -/
theorem hirotaPoly_exp_self_complex (P : MvPolynomial (Fin 2) ℂ) (c α β γ : ℂ) (p : ℝ × ℝ) :
    hirotaPoly P (fun q ↦ c * Complex.exp (α * q.1 + β * q.2 + γ))
      (fun q ↦ c * Complex.exp (α * q.1 + β * q.2 + γ)) p =
      MvPolynomial.eval ![0, 0] P * (c ^ 2 * Complex.exp (2 * (α * p.1 + β * p.2 + γ))) := by
  rw [hirotaPoly_exp_exp_complex, sub_self, sub_self, ← two_mul, ← sq]

/-- Every complex Hirota differential polynomial with zero constant term (`P(0, 0) = 0`)
annihilates equal exponential phases `c e^η · c e^η`. -/
theorem hirotaPoly_exp_self_eq_zero_complex {P : MvPolynomial (Fin 2) ℂ}
    (hP : MvPolynomial.eval ![0, 0] P = 0) (c α β γ : ℂ) (p : ℝ × ℝ) :
    hirotaPoly P (fun q ↦ c * Complex.exp (α * q.1 + β * q.2 + γ))
      (fun q ↦ c * Complex.exp (α * q.1 + β * q.2 + γ)) p = 0 := by
  rw [hirotaPoly_exp_self_complex, hP, zero_mul]

/-- Mixed partial derivatives of a complex linear-times-exponential resonant mode
`(a x + b y + c) e^η`. -/
theorem mixedPartial_linear_mul_exp_complex (m n : ℕ) (a b c α β γ : ℂ) (p : ℝ × ℝ) :
    mixedPartial m n (fun q ↦ (a * q.1 + b * q.2 + c) * Complex.exp (α * q.1 + β * q.2 + γ)) p =
      (α ^ m * β ^ n * (a * p.1 + b * p.2 + c) +
        a * ((m : ℂ) * α ^ (m - 1) * β ^ n) +
        b * (α ^ m * ((n : ℂ) * β ^ (n - 1)))) *
        Complex.exp (α * p.1 + β * p.2 + γ) := by
  simpa [Complex.real_smul] using
    mixedPartial_linear_mul_exp_gen Complex.hasDerivAt_exp m n a b c α β γ p

/-- Linear differential polynomial applied to a complex resonant mode `(a x + b y + c) e^η`,
expressed via `MvPolynomial.pderiv 0 P` and `MvPolynomial.pderiv 1 P`. -/
theorem linearDiffPoly_linear_mul_exp_complex (P : MvPolynomial (Fin 2) ℂ)
    (a b c α β γ : ℂ) (p : ℝ × ℝ) :
    linearDiffPoly P (fun q ↦ (a * q.1 + b * q.2 + c) * Complex.exp (α * q.1 + β * q.2 + γ)) p =
      (MvPolynomial.eval ![α, β] P * (a * p.1 + b * p.2 + c) +
        a * MvPolynomial.eval ![α, β] (MvPolynomial.pderiv 0 P) +
        b * MvPolynomial.eval ![α, β] (MvPolynomial.pderiv 1 P)) *
        Complex.exp (α * p.1 + β * p.2 + γ) := by
  simpa [Complex.real_smul] using
    linearDiffPoly_linear_mul_exp_gen Complex.hasDerivAt_exp P a b c α β γ p

/-- **Complex resonant linear-phase Hirota identity**:
`P(D_x, D_y)((ℓ e^{η₁}) · (c₂ e^{η₂})) =`
`c₂ (P(Δα, Δβ) ℓ + a (∂_{X₁} P)(Δα, Δβ) + b (∂_{X₂} P)(Δα, Δβ)) e^{η₁ + η₂}`. -/
theorem hirotaPoly_linear_mul_exp_exp_complex (P : MvPolynomial (Fin 2) ℂ)
    (a b c c₂ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ) (p : ℝ × ℝ) :
    hirotaPoly P
      (fun q ↦ (a * q.1 + b * q.2 + c) * Complex.exp (α₁ * q.1 + β₁ * q.2 + γ₁))
      (fun q ↦ c₂ * Complex.exp (α₂ * q.1 + β₂ * q.2 + γ₂)) p =
      c₂ * (MvPolynomial.eval ![α₁ - α₂, β₁ - β₂] P * (a * p.1 + b * p.2 + c) +
          a * MvPolynomial.eval ![α₁ - α₂, β₁ - β₂] (MvPolynomial.pderiv 0 P) +
          b * MvPolynomial.eval ![α₁ - α₂, β₁ - β₂] (MvPolynomial.pderiv 1 P)) *
        Complex.exp ((α₁ * p.1 + β₁ * p.2 + γ₁) + (α₂ * p.1 + β₂ * p.2 + γ₂)) := by
  simpa [Complex.real_smul] using
    hirotaPoly_linear_mul_exp_exp_gen Complex.hasDerivAt_exp Complex.exp_add
      Complex.contDiff_exp P a b c c₂ α₁ β₁ γ₁ α₂ β₂ γ₂ p

end ExponentialEigenfunctions

end PlanarPDE
