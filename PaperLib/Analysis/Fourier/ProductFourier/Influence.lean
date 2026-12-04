/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import PaperLib.Analysis.Fourier.ProductFourier.Basis

/-!
# Coordinate Operators, Variances, and Influences on Finite Product Spaces

This module develops coordinate expectations $E_i$, coordinate Laplacians $L_i = \mathrm{id} - E_i$,
coordinate variances $\mathrm{Var}_i$, coordinate influences $\mathrm{Inf}_i$, total influence
(average sensitivity) $\mathrm{AS}$, basis-independent spectral projections, Plancherel's
influence–variance formulas, the discrete Efron–Stein–Poincaré inequality, sharp Popoviciu
bounded-range influence bounds, and exact specialization to the Boolean hypercube
$(\iota \to \mathrm{Bool}) \to \mathbb{R}$, following Ryan O'Donnell, *Analysis of Boolean
Functions*, Chapter 8, Section 8.2.

## Main definitions

* `PaperLib.ProductFourier.coordExpect`: coordinate expectation $E_i$.
* `PaperLib.ProductFourier.coordLaplacian`: coordinate Laplacian $L_i = \mathrm{id} - E_i$.
* `PaperLib.ProductFourier.coordVar`: coordinate variance $\mathrm{Var}_i$.
* `PaperLib.ProductFourier.coordInf`, `PaperLib.ProductFourier.totalInf`: coordinate influence
  $\mathrm{Inf}_i$ and total influence (average sensitivity) $\mathrm{AS}$.
* `PaperLib.ProductFourier.freqSupport`: frequency support of a multi-index.

## Main results

* `PaperLib.ProductFourier.coordExpect_update_same`,
  `PaperLib.ProductFourier.coordExpect_coordExpect_same`,
  `PaperLib.ProductFourier.coordExpect_comm`,
  `PaperLib.ProductFourier.coordLaplacian_coordLaplacian_same`,
  `PaperLib.ProductFourier.coordLaplacian_comm`: fiber invariance, idempotence, and commutation of
  coordinate expectations and Laplacians.
* `PaperLib.ProductFourier.coordVar_eq_zero_of_const_on_slice`,
  `PaperLib.ProductFourier.coordVar_eq_coordExpect_coordLaplacian_sq`,
  `PaperLib.ProductFourier.coordVar_le_sub_sq_div_four`,
  `PaperLib.ProductFourier.coordVar_le_sq_div_four`: slice-constancy vanishing, fiberwise
  conditional variance identity $\mathrm{Var}_i f = E_i((L_i f)^2)$, and Popoviciu coordinate
  variance bounds.
* `PaperLib.ProductFourier.uniformExpect_coordExpect`,
  `PaperLib.ProductFourier.coordInf_eq_uniformExpect_coordVar`,
  `PaperLib.ProductFourier.totalInf_eq_uniformExpect_sum_coordVar`,
  `PaperLib.ProductFourier.totalInf_mul_card_eq_sum_coordVar`: tower property and physical-space
  conditional variance identities.
* `PaperLib.ProductFourier.ProductFourierBasis.coordExpect_char`,
  `PaperLib.ProductFourier.ProductFourierBasis.coordLaplacian_char`,
  `PaperLib.ProductFourier.ProductFourierBasis.coordExpect_eq_sum_coeff`,
  `PaperLib.ProductFourier.ProductFourierBasis.coordLaplacian_eq_sum_coeff`,
  `PaperLib.ProductFourier.ProductFourierBasis.coordInf_eq_sum_coeff_sq`,
  `PaperLib.ProductFourier.ProductFourierBasis.totalInf_eq_sum_card_freqSupport_mul_coeff_sq`:
  character eigenrelations, basis-independent spectral expansions, and Plancherel's formulas for
  coordinate and total influences.
* `PaperLib.ProductFourier.uniformVar_le_totalInf`,
  `PaperLib.ProductFourier.coordInf_le_uniformVar`,
  `PaperLib.ProductFourier.ProductFourierBasis.totalInf_sub_uniformVar_eq_sum`,
  `PaperLib.ProductFourier.ProductFourierBasis.uniformVar_eq_totalInf_iff`,
  `PaperLib.ProductFourier.coordInf_le_sub_sq_div_four`,
  `PaperLib.ProductFourier.coordInf_le_sq_div_four`,
  `PaperLib.ProductFourier.totalInf_le_card_mul_sub_sq_div_four`,
  `PaperLib.ProductFourier.totalInf_le_card_mul_sq_div_four`: discrete Efron–Stein–Poincaré
  inequality, additive equality criterion, and Popoviciu bounded-range influence bounds.
* `PaperLib.ProductFourier.coordExpect_bool_eq`, `PaperLib.ProductFourier.coordInf_bool_eq`,
  `PaperLib.ProductFourier.totalInf_bool_eq`: exact specialization to `BooleanFunction` operators
  on $(\iota \to \mathrm{Bool}) \to \mathbb{R}$.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  DOI `10.1017/cbo9781139814782`.
* B. Efron and C. Stein, *The Jackknife Estimate of Variance*, Ann. Stat. (1981),
  DOI `10.1214/aos/1176345462`.
* M. Talagrand, *On Russo's Approximate Zero-One Law*, Ann. Probab. (1994),
  DOI `10.1214/aop/1176988612`.
* E. Mossel, R. O'Donnell, and K. Oleszkiewicz, *Noise stability of functions with low influences:
  Invariance and optimality*, Ann. of Math. 171 (2010), 295–341,
  DOI `10.4007/annals.2010.171.295`.
* R. Bhatia and C. Davis, *A Better Bound on the Variance*, Amer. Math. Monthly (2000),
  DOI `10.1080/00029890.2000.12005203`.
-/

public section

noncomputable section

namespace PaperLib.ProductFourier

/-! ### 1. Coordinate Expectations, Laplacians, and Variances (`\label{def:pf-coord-operators}`) -/

section CoordOperators
variable {ι : Type*} [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- Coordinate expectation $(E_i f)(x) = \mathbb{E}_{y \sim \Omega_i}[f(x[i \mapsto y])]$ averaging
$f$ uniformly along the $i$-th coordinate fiber. -/
def coordExpect (i : ι) (f : (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) : ℝ :=
  uniformExpect (fun y : Ω i ↦ f (Function.update x i y))

/-- Explicit unfolding formula for `PaperLib.ProductFourier.coordExpect`. -/
@[grind =]
theorem coordExpect_def (i : ι) (f : (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) :
    coordExpect i f x = uniformExpect (fun y : Ω i ↦ f (Function.update x i y)) := by rfl

/-- Slicewise congruence for `PaperLib.ProductFourier.coordExpect`. -/
theorem coordExpect_congr {i : ι} {f g : (∀ j, Ω j) → ℝ} {x : ∀ j, Ω j}
    (h : ∀ y : Ω i, f (Function.update x i y) = g (Function.update x i y)) :
    coordExpect i f x = coordExpect i g x :=
  uniformExpect_congr h

/-- The coordinate expectation of the zero function is zero. -/
@[simp, grind =]
theorem coordExpect_zero (i : ι) : coordExpect i (0 : (∀ j, Ω j) → ℝ) = 0 :=
  funext fun _ ↦ uniformExpect_zero

/-- When $\Omega_i$ is nonempty, the $i$-th coordinate expectation of a constant function is that
same constant function. -/
@[simp]
theorem coordExpect_const (i : ι) [Nonempty (Ω i)] (c : ℝ) :
    coordExpect i (fun _ : ∀ j, Ω j ↦ c) = fun _ ↦ c := by ext x; simp [coordExpect_def]

/-- Linearity of `PaperLib.ProductFourier.coordExpect` under addition of functions. -/
theorem coordExpect_add (i : ι) (f g : (∀ j, Ω j) → ℝ) :
    coordExpect i (f + g) = coordExpect i f + coordExpect i g :=
  funext fun _ ↦ uniformExpect_fun_add _ _

/-- Pointwise addition form of `PaperLib.ProductFourier.coordExpect_add`. -/
theorem coordExpect_fun_add (i : ι) (f g : (∀ j, Ω j) → ℝ) :
    coordExpect i (fun x ↦ f x + g x) = coordExpect i f + coordExpect i g := coordExpect_add i f g

/-- Linearity of `PaperLib.ProductFourier.coordExpect` under subtraction of functions. -/
theorem coordExpect_sub (i : ι) (f g : (∀ j, Ω j) → ℝ) :
    coordExpect i (f - g) = coordExpect i f - coordExpect i g :=
  funext fun _ ↦ uniformExpect_fun_sub _ _

/-- Pointwise subtraction form of `PaperLib.ProductFourier.coordExpect_sub`. -/
theorem coordExpect_fun_sub (i : ι) (f g : (∀ j, Ω j) → ℝ) :
    coordExpect i (fun x ↦ f x - g x) = coordExpect i f - coordExpect i g := coordExpect_sub i f g

/-- Linearity of `PaperLib.ProductFourier.coordExpect` under negation of functions. -/
theorem coordExpect_neg (i : ι) (f : (∀ j, Ω j) → ℝ) :
    coordExpect i (-f) = -coordExpect i f := funext fun _ ↦ uniformExpect_fun_neg _

/-- Scalar homogeneity of `PaperLib.ProductFourier.coordExpect` for `•`. -/
theorem coordExpect_smul (i : ι) (c : ℝ) (f : (∀ j, Ω j) → ℝ) :
    coordExpect i (c • f) = c • coordExpect i f := funext fun _ ↦ uniformExpect_const_mul c _

/-- Left scalar multiplication homogeneity of `PaperLib.ProductFourier.coordExpect`. -/
theorem coordExpect_const_mul (i : ι) (c : ℝ) (f : (∀ j, Ω j) → ℝ) :
    coordExpect i (fun x ↦ c * f x) = fun x ↦ c * coordExpect i f x := coordExpect_smul i c f

/-- Right scalar multiplication homogeneity of `PaperLib.ProductFourier.coordExpect`. -/
theorem coordExpect_mul_const (i : ι) (f : (∀ j, Ω j) → ℝ) (c : ℝ) :
    coordExpect i (fun x ↦ f x * c) = fun x ↦ coordExpect i f x * c :=
  funext fun _ ↦ uniformExpect_mul_const _ c

/-- Finite-sum linearity of `PaperLib.ProductFourier.coordExpect`. -/
theorem coordExpect_sum {κ : Type*} (i : ι) (s : Finset κ) (f : κ → (∀ j, Ω j) → ℝ) :
    coordExpect i (∑ k ∈ s, f k) = ∑ k ∈ s, coordExpect i (f k) := by
  ext x; simp only [coordExpect_def, Finset.sum_apply]
  exact uniformExpect_fun_sum s fun k y ↦ f k (Function.update x i y)

/-- Pointwise finite-sum linearity of `PaperLib.ProductFourier.coordExpect`. -/
theorem coordExpect_fun_sum {κ : Type*} (i : ι) (s : Finset κ) (f : κ → (∀ j, Ω j) → ℝ)
    (x : ∀ j, Ω j) :
    coordExpect i (fun z ↦ ∑ k ∈ s, f k z) x = ∑ k ∈ s, coordExpect i (f k) x :=
  uniformExpect_fun_sum s fun k y ↦ f k (Function.update x i y)

/-- Nonnegativity preservation for `PaperLib.ProductFourier.coordExpect`. -/
theorem coordExpect_nonneg (i : ι) {f : (∀ j, Ω j) → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ∀ j, Ω j) :
    0 ≤ coordExpect i f x :=
  uniformExpect_nonneg fun y ↦ hf (Function.update x i y)

/-- Pointwise monotonicity of `PaperLib.ProductFourier.coordExpect`. -/
theorem coordExpect_mono (i : ι) {f g : (∀ j, Ω j) → ℝ} (h : ∀ x, f x ≤ g x) (x : ∀ j, Ω j) :
    coordExpect i f x ≤ coordExpect i g x :=
  uniformExpect_mono fun y ↦ h (Function.update x i y)

/-- Fiber invariance of `PaperLib.ProductFourier.coordExpect` under replacement of the $i$-th
coordinate. -/
@[simp]
theorem coordExpect_update_same (i : ι) (f : (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) (y : Ω i) :
    coordExpect i f (Function.update x i y) = coordExpect i f x := by
  simp only [coordExpect_def, Function.update_idem]

/-- Pull-out property $E_i(f \cdot E_i g) = (E_i f)(E_i g)$ for
`PaperLib.ProductFourier.coordExpect`. -/
theorem coordExpect_mul_coordExpect (i : ι) (f g : (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) :
    coordExpect i (fun z ↦ f z * coordExpect i g z) x = coordExpect i f x * coordExpect i g x := by
  rw [coordExpect_def]; simp only [coordExpect_update_same]
  exact uniformExpect_mul_const (fun y ↦ f (Function.update x i y)) _

/-- Left pull-out property $E_i((E_i f) \cdot g) = (E_i f)(E_i g)$. -/
theorem coordExpect_coordExpect_mul (i : ι) (f g : (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) :
    coordExpect i (fun z ↦ coordExpect i f z * g z) x = coordExpect i f x * coordExpect i g x := by
  rw [coordExpect_def]; simp only [coordExpect_update_same]
  exact uniformExpect_const_mul _ (fun y ↦ g (Function.update x i y))

/-- Idempotence $E_i(E_i f) = E_i f$ of `PaperLib.ProductFourier.coordExpect`. -/
@[simp]
theorem coordExpect_coordExpect_same (i : ι) (f : (∀ j, Ω j) → ℝ) :
    coordExpect i (coordExpect i f) = coordExpect i f := by
  ext x
  rcases isEmpty_or_nonempty (Ω i) with h | h
  · simp [coordExpect_def, uniformExpect_def]
  · rw [coordExpect_def]; simp only [coordExpect_update_same, uniformExpect_const]

/-- Pairwise commutation $E_i(E_j f) = E_j(E_i f)$ of coordinate expectations. -/
theorem coordExpect_comm (i j : ι) (f : (∀ k, Ω k) → ℝ) :
    coordExpect i (coordExpect j f) = coordExpect j (coordExpect i f) := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext x
    simp only [coordExpect_def, uniformExpect_def, div_eq_mul_inv, ← Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, mul_comm (Fintype.card (Ω j) : ℝ)⁻¹]
    congr 1
    exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun y _ ↦
      congrArg f (Function.update_comm hij y w x)

/-- Coordinate Laplacian $(L_i f)(x) = f(x) - (E_i f)(x)$ along coordinate $i$. -/
def coordLaplacian (i : ι) (f : (∀ j, Ω j) → ℝ) : (∀ j, Ω j) → ℝ :=
  fun x ↦ f x - coordExpect i f x

/-- Explicit function-level unfolding formula for `PaperLib.ProductFourier.coordLaplacian`. -/
theorem coordLaplacian_def (i : ι) (f : (∀ j, Ω j) → ℝ) :
    coordLaplacian i f = fun x ↦ f x - coordExpect i f x := by rfl

/-- Pointwise evaluation formula for `PaperLib.ProductFourier.coordLaplacian`. -/
@[grind =]
theorem coordLaplacian_apply (i : ι) (f : (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) :
    coordLaplacian i f x = f x - coordExpect i f x := by rfl

/-- The coordinate Laplacian of the zero function is zero. -/
@[simp, grind =]
theorem coordLaplacian_zero (i : ι) :
    coordLaplacian i (0 : (∀ j, Ω j) → ℝ) = 0 := by ext x; simp [coordLaplacian_apply]

/-- When $\Omega_i$ is nonempty, the $i$-th coordinate Laplacian of a constant function is zero. -/
@[simp]
theorem coordLaplacian_const (i : ι) [Nonempty (Ω i)] (c : ℝ) :
    coordLaplacian i (fun _ : ∀ j, Ω j ↦ c) = 0 := by ext x; simp [coordLaplacian_apply]

/-- Linearity of `PaperLib.ProductFourier.coordLaplacian` under addition of functions. -/
theorem coordLaplacian_add (i : ι) (f g : (∀ j, Ω j) → ℝ) :
    coordLaplacian i (f + g) = coordLaplacian i f + coordLaplacian i g := by
  ext x; simp only [coordLaplacian_apply, Pi.add_apply, coordExpect_add]; ring

/-- Linearity of `PaperLib.ProductFourier.coordLaplacian` under subtraction of functions. -/
theorem coordLaplacian_sub (i : ι) (f g : (∀ j, Ω j) → ℝ) :
    coordLaplacian i (f - g) = coordLaplacian i f - coordLaplacian i g := by
  ext x; simp only [coordLaplacian_apply, Pi.sub_apply, coordExpect_sub]; ring

/-- Linearity of `PaperLib.ProductFourier.coordLaplacian` under negation of functions. -/
theorem coordLaplacian_neg (i : ι) (f : (∀ j, Ω j) → ℝ) :
    coordLaplacian i (-f) = -coordLaplacian i f := by
  ext x; simp only [coordLaplacian_apply, Pi.neg_apply, coordExpect_neg]; ring

/-- Scalar homogeneity of `PaperLib.ProductFourier.coordLaplacian` for `•`. -/
theorem coordLaplacian_smul (i : ι) (c : ℝ) (f : (∀ j, Ω j) → ℝ) :
    coordLaplacian i (c • f) = c • coordLaplacian i f := by
  ext x; simp only [coordLaplacian_apply, Pi.smul_apply, coordExpect_smul, smul_eq_mul]; ring

/-- Pointwise left scalar multiplication homogeneity of `PaperLib.ProductFourier.coordLaplacian`. -/
theorem coordLaplacian_const_mul (i : ι) (c : ℝ) (f : (∀ j, Ω j) → ℝ) :
    coordLaplacian i (fun x ↦ c * f x) = fun x ↦ c * coordLaplacian i f x :=
  coordLaplacian_smul i c f

/-- Finite-sum linearity of `PaperLib.ProductFourier.coordLaplacian`. -/
theorem coordLaplacian_sum {κ : Type*} (i : ι) (s : Finset κ) (f : κ → (∀ j, Ω j) → ℝ) :
    coordLaplacian i (∑ k ∈ s, f k) = ∑ k ∈ s, coordLaplacian i (f k) := by
  ext x; simp only [coordLaplacian_apply, Finset.sum_apply, coordExpect_sum, Finset.sum_sub_distrib]

/-- Annihilation identity $E_i(L_i f) = 0$. -/
@[simp]
theorem coordExpect_coordLaplacian_same (i : ι) (f : (∀ j, Ω j) → ℝ) :
    coordExpect i (coordLaplacian i f) = 0 := by
  rw [coordLaplacian_def, coordExpect_fun_sub, coordExpect_coordExpect_same, sub_self]

/-- Annihilation identity $L_i(E_i f) = 0$. -/
@[simp]
theorem coordLaplacian_coordExpect_same (i : ι) (f : (∀ j, Ω j) → ℝ) :
    coordLaplacian i (coordExpect i f) = 0 := by ext x; simp [coordLaplacian_apply]

/-- Idempotence $L_i(L_i f) = L_i f$ of `PaperLib.ProductFourier.coordLaplacian`. -/
@[simp]
theorem coordLaplacian_coordLaplacian_same (i : ι) (f : (∀ j, Ω j) → ℝ) :
    coordLaplacian i (coordLaplacian i f) = coordLaplacian i f := by
  ext x; simp [coordLaplacian_apply]

/-- Commutation $E_i(L_j f) = L_j(E_i f)$ of coordinate expectations and coordinate Laplacians. -/
theorem coordExpect_coordLaplacian_comm (i j : ι) (f : (∀ k, Ω k) → ℝ) :
    coordExpect i (coordLaplacian j f) = coordLaplacian j (coordExpect i f) := by
  rw [coordLaplacian_def, coordExpect_fun_sub, coordExpect_comm, coordLaplacian_def]; rfl

/-- Pairwise commutation $L_i(L_j f) = L_j(L_i f)$ of coordinate Laplacians. -/
theorem coordLaplacian_comm (i j : ι) (f : (∀ k, Ω k) → ℝ) :
    coordLaplacian i (coordLaplacian j f) = coordLaplacian j (coordLaplacian i f) := by
  ext x; simp only [coordLaplacian_apply, coordExpect_coordLaplacian_comm, coordExpect_comm i j]
  ring

/-- Coordinate variance $(\mathrm{Var}_i f)(x) = \mathrm{Var}_{y \sim \Omega_i}[f(x[i \mapsto y])]$
along the $i$-th coordinate fiber through $x$. -/
def coordVar (i : ι) (f : (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) : ℝ :=
  uniformVar (fun y : Ω i ↦ f (Function.update x i y))

/-- Explicit unfolding formula for `PaperLib.ProductFourier.coordVar`. -/
@[grind =]
theorem coordVar_def (i : ι) (f : (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) :
    coordVar i f x = uniformVar (fun y : Ω i ↦ f (Function.update x i y)) := by rfl

/-- Second-moment representation $(\mathrm{Var}_i f)(x) = (E_i(f^2))(x) - ((E_i f)(x))^2$. -/
theorem coordVar_eq_coordExpect_sq_sub (i : ι) (f : (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) :
    coordVar i f x = coordExpect i (fun z ↦ (f z) ^ 2) x - (coordExpect i f x) ^ 2 := by
  rw [coordVar_def, uniformVar_def, coordExpect_def, coordExpect_def]

/-- Pointwise nonnegativity $(\mathrm{Var}_i f)(x) \ge 0$ of `PaperLib.ProductFourier.coordVar`. -/
theorem coordVar_nonneg (i : ι) (f : (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) :
    0 ≤ coordVar i f x := by
  rcases isEmpty_or_nonempty (Ω i) with h | h
  · simp [coordVar_def]
  · exact uniformVar_nonneg _

/-- Every constant function has zero coordinate variance. -/
@[simp]
theorem coordVar_const (i : ι) (c : ℝ) : coordVar i (fun _ : ∀ j, Ω j ↦ c) = 0 := by
  ext x; rcases isEmpty_or_nonempty (Ω i) with h | h <;> simp [coordVar_def]

/-- On a subsingleton coordinate factor $\Omega_i$, every function has zero $i$-th coordinate
variance. -/
@[simp]
theorem coordVar_of_subsingleton (i : ι) [Subsingleton (Ω i)] (f : (∀ j, Ω j) → ℝ) :
    coordVar i f = 0 := by ext x; simp [coordVar_def]

/-- Fiber invariance of `PaperLib.ProductFourier.coordVar` under replacement of the $i$-th
coordinate. -/
@[simp]
theorem coordVar_update_same (i : ι) (f : (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) (y : Ω i) :
    coordVar i f (Function.update x i y) = coordVar i f x := by
  simp only [coordVar_def, Function.update_idem]

/-- If $f$ is constant equal to $c$ along the $i$-th coordinate fiber through $x$, then
$(\mathrm{Var}_i f)(x) = 0$. -/
theorem coordVar_eq_zero_of_const_on_slice {i : ι} {f : (∀ j, Ω j) → ℝ} {x : ∀ j, Ω j} {c : ℝ}
    (h : ∀ y : Ω i, f (Function.update x i y) = c) :
    coordVar i f x = 0 := by
  rw [coordVar_def, show (fun y : Ω i ↦ f (Function.update x i y)) = fun _ ↦ c from funext h]
  rcases isEmpty_or_nonempty (Ω i) with hΩ | hΩ
  · exact uniformVar_of_subsingleton _
  · exact uniformVar_const c

/-- Fiberwise conditional variance identity $(\mathrm{Var}_i f)(x) = (E_i((L_i f)^2))(x)$ when
$\Omega_i$ is nonempty. -/
theorem coordVar_eq_coordExpect_coordLaplacian_sq (i : ι) [Nonempty (Ω i)]
    (f : (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) :
    coordVar i f x = coordExpect i (fun z ↦ (coordLaplacian i f z) ^ 2) x := by
  rw [coordVar_def, uniformVar_eq_uniformExpect_sub_sq, coordExpect_def]
  exact uniformExpect_congr fun y ↦ by simp [coordLaplacian_apply, coordExpect_def]

/-- Popoviciu's bound for coordinate variance on $[m, M]$: if $f(x) \in [m, M]$ for all $x$, then
$(\mathrm{Var}_i f)(x) \le (M - m)^2 / 4$. -/
theorem coordVar_le_sub_sq_div_four (i : ι) [Nonempty (Ω i)] {f : (∀ j, Ω j) → ℝ} {m M : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc m M) (x : ∀ j, Ω j) :
    coordVar i f x ≤ (M - m) ^ 2 / 4 :=
  uniformVar_le_sub_sq_div_four fun y ↦ hf (Function.update x i y)

/-- Popoviciu's bound for coordinate variance on $[0, M]$: if $f(x) \in [0, M]$ for all $x$, then
$(\mathrm{Var}_i f)(x) \le M^2 / 4$. -/
theorem coordVar_le_sq_div_four (i : ι) [Nonempty (Ω i)] {f : (∀ j, Ω j) → ℝ} {M : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc 0 M) (x : ∀ j, Ω j) :
    coordVar i f x ≤ M ^ 2 / 4 := by
  simpa only [sub_zero] using coordVar_le_sub_sq_div_four i hf x

end CoordOperators

/-! ### 2. Coordinate and Total Influence (`\label{thm:pf-influence-plancherel}`) -/

section InfluenceDefs
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- Coordinate influence $\mathrm{Inf}_i[f] = \langle f, L_i f \rangle$ of coordinate $i$ on $f$. -/
def coordInf (i : ι) (f : (∀ j, Ω j) → ℝ) : ℝ :=
  uniformInner f (coordLaplacian i f)

/-- Explicit unfolding formula for `PaperLib.ProductFourier.coordInf`. -/
@[grind =]
theorem coordInf_def (i : ι) (f : (∀ j, Ω j) → ℝ) :
    coordInf i f = uniformInner f (coordLaplacian i f) := by rfl

/-- The coordinate influence of the zero function is zero. -/
@[simp, grind =]
theorem coordInf_zero (i : ι) : coordInf i (0 : (∀ j, Ω j) → ℝ) = 0 := by simp [coordInf_def]

/-- Total influence (average sensitivity) $\mathrm{AS}[f] = \sum_{i \in \iota} \mathrm{Inf}_i[f]$
of $f$ across all coordinates. -/
def totalInf (f : (∀ j, Ω j) → ℝ) : ℝ :=
  ∑ i : ι, coordInf i f

/-- Explicit unfolding formula for `PaperLib.ProductFourier.totalInf`. -/
@[grind =]
theorem totalInf_def (f : (∀ j, Ω j) → ℝ) : totalInf f = ∑ i : ι, coordInf i f := by rfl

/-- The total influence of the zero function is zero. -/
@[simp, grind =]
theorem totalInf_zero : totalInf (0 : (∀ j, Ω j) → ℝ) = 0 := by simp [totalInf_def]

/-- Over an empty index type $\iota$, every function has zero total influence. -/
@[simp]
theorem totalInf_of_isEmpty [IsEmpty ι] (f : (∀ j, Ω j) → ℝ) : totalInf f = 0 := by
  simp [totalInf_def]

/-- Coordinate-fiber decomposition of `PaperLib.ProductFourier.uniformExpect` along coordinate $i$:
$\mathbb{E}_{x}[f(x)] = \mathbb{E}_{z \in \Omega_{-i}}[\mathbb{E}_{y \in \Omega_i}[f(y, z)]]$. -/
private lemma uniformExpect_split_coord (i : ι) (g : (∀ j, Ω j) → ℝ) :
    uniformExpect g =
      uniformExpect (fun z : (∀ j : {j : ι // j ≠ i}, Ω j) ↦
        uniformExpect (fun y : Ω i ↦
          g (fun j ↦ if h : j = i then h ▸ y else z ⟨j, h⟩))) := by
  let e : (Ω i × ∀ j : {j : ι // j ≠ i}, Ω j) ≃ ∀ j, Ω j :=
    { toFun := fun ⟨y, z⟩ j ↦ if h : j = i then h ▸ y else z ⟨j, h⟩
      invFun := fun x ↦ ⟨x i, fun j ↦ x j.1⟩
      left_inv := fun ⟨y, z⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2])
      right_inv := fun x ↦ funext fun j ↦ by
        rcases eq_or_ne j i with rfl | h; · simp
        simp [h] }
  have hsum : (∑ p : Ω i × ∀ j : {j : ι // j ≠ i}, Ω j, (g ∘ e) p) =
      ∑ z : (∀ j : {j : ι // j ≠ i}, Ω j), ∑ y : Ω i, g (e (y, z)) :=
    (Fintype.sum_prod_type' fun y z ↦ g (e (y, z))).trans Finset.sum_comm
  rw [← uniformExpect_equiv e g, uniformExpect_def, hsum, Fintype.card_prod]
  simp only [e, Equiv.coe_fn_mk, uniformExpect_def, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev,
    ← Finset.sum_mul, mul_assoc, mul_comm (Fintype.card (Ω i) : ℝ)⁻¹]

end InfluenceDefs

section TowerAndVarianceIdentities
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  [∀ i, Nonempty (Ω i)]

/-- Tower property $\mathbb{E}[E_i f] = \mathbb{E}[f]$ for `PaperLib.ProductFourier.coordExpect`. -/
theorem uniformExpect_coordExpect (i : ι) (f : (∀ j, Ω j) → ℝ) :
    uniformExpect (coordExpect i f) = uniformExpect f := by
  rw [uniformExpect_split_coord i (coordExpect i f), uniformExpect_split_coord i f]
  refine uniformExpect_congr fun z ↦ ?_
  have hslice : ∀ y : Ω i,
      coordExpect i f (fun j ↦ if h : j = i then h ▸ y else z ⟨j, h⟩) =
        uniformExpect (fun w : Ω i ↦ f (fun j ↦ if h : j = i then h ▸ w else z ⟨j, h⟩)) := by
    intro y; rw [coordExpect_def]
    refine uniformExpect_congr fun w ↦ congrArg f (funext fun j ↦ ?_)
    rcases eq_or_ne j i with rfl | h; · simp
    simp [h]
  simp_rw [hslice, uniformExpect_const]

/-- Every coordinate Laplacian has zero global expectation: $\mathbb{E}[L_i f] = 0$. -/
@[simp]
theorem uniformExpect_coordLaplacian (i : ι) (f : (∀ j, Ω j) → ℝ) :
    uniformExpect (coordLaplacian i f) = 0 := by
  rw [coordLaplacian_def, uniformExpect_fun_sub, uniformExpect_coordExpect, sub_self]

/-- Orthogonal projection identity $\langle E_i f, g \rangle = \langle E_i f, E_i g \rangle$ for
`PaperLib.ProductFourier.coordExpect`. -/
theorem uniformInner_coordExpect_self (i : ι) (f g : (∀ j, Ω j) → ℝ) :
    uniformInner (coordExpect i f) g = uniformInner (coordExpect i f) (coordExpect i g) := by
  rw [uniformInner_def, ← uniformExpect_coordExpect i (fun x ↦ coordExpect i f x * g x),
    uniformInner_def]
  exact uniformExpect_congr fun x ↦ coordExpect_coordExpect_mul i f g x

/-- Self-adjointness $\langle E_i f, g \rangle = \langle f, E_i g \rangle$ of
`PaperLib.ProductFourier.coordExpect` under `PaperLib.ProductFourier.uniformInner`. -/
theorem uniformInner_coordExpect_comm (i : ι) (f g : (∀ j, Ω j) → ℝ) :
    uniformInner (coordExpect i f) g = uniformInner f (coordExpect i g) := by
  rw [uniformInner_coordExpect_self, uniformInner_comm, ← uniformInner_coordExpect_self,
    uniformInner_comm]

/-- Self-adjointness $\langle L_i f, g \rangle = \langle f, L_i g \rangle$ of
`PaperLib.ProductFourier.coordLaplacian` under `PaperLib.ProductFourier.uniformInner`. -/
theorem uniformInner_coordLaplacian_comm (i : ι) (f g : (∀ j, Ω j) → ℝ) :
    uniformInner (coordLaplacian i f) g = uniformInner f (coordLaplacian i g) := by
  change uniformInner (f - coordExpect i f) g = uniformInner f (g - coordExpect i g)
  rw [uniformInner_sub_left, uniformInner_sub_right, uniformInner_coordExpect_comm]

/-- Orthogonal projection identity $\langle L_i f, g \rangle = \langle L_i f, L_i g \rangle$ for
`PaperLib.ProductFourier.coordLaplacian`. -/
theorem uniformInner_coordLaplacian_self (i : ι) (f g : (∀ j, Ω j) → ℝ) :
    uniformInner (coordLaplacian i f) g =
      uniformInner (coordLaplacian i f) (coordLaplacian i g) := by
  conv_lhs => rw [← coordLaplacian_coordLaplacian_same i f]
  exact uniformInner_coordLaplacian_comm i (coordLaplacian i f) g

/-- Orthogonality $\langle E_i f, L_i g \rangle = 0$ between coordinate expectations and coordinate
Laplacians along the same coordinate. -/
@[simp]
theorem uniformInner_coordExpect_coordLaplacian (i : ι) (f g : (∀ j, Ω j) → ℝ) :
    uniformInner (coordExpect i f) (coordLaplacian i g) = 0 := by
  rw [uniformInner_coordExpect_comm, coordExpect_coordLaplacian_same, uniformInner_zero_right]

/-- Second-moment Laplacian identity $\mathrm{Inf}_i[f] = \mathbb{E}[(L_i f)^2]$. -/
theorem coordInf_eq_uniformExpect_coordLaplacian_sq (i : ι) (f : (∀ j, Ω j) → ℝ) :
    coordInf i f = uniformExpect (fun x ↦ (coordLaplacian i f x) ^ 2) := by
  rw [coordInf_def, uniformInner_comm, uniformInner_coordLaplacian_self, uniformInner_def]
  exact uniformExpect_congr fun x ↦ (sq _).symm

/-- Expected conditional variance identity
$\mathrm{Inf}_i[f] = \mathbb{E}_{x \sim \Omega}[(\mathrm{Var}_i f)(x)]$. -/
theorem coordInf_eq_uniformExpect_coordVar (i : ι) (f : (∀ j, Ω j) → ℝ) :
    coordInf i f = uniformExpect (coordVar i f) := by
  rw [coordInf_eq_uniformExpect_coordLaplacian_sq,
    ← uniformExpect_coordExpect i (fun z ↦ (coordLaplacian i f z) ^ 2)]
  exact uniformExpect_congr fun x ↦ (coordVar_eq_coordExpect_coordLaplacian_sq i f x).symm

/-- Total influence equals the expected sum of coordinate variances:
$\mathrm{AS}[f] = \mathbb{E}_{x \sim \Omega}[\sum_{i \in \iota} (\mathrm{Var}_i f)(x)]$. -/
theorem totalInf_eq_uniformExpect_sum_coordVar (f : (∀ j, Ω j) → ℝ) :
    totalInf f = uniformExpect (fun x ↦ ∑ i : ι, coordVar i f x) := by
  rw [totalInf_def, uniformExpect_fun_sum]
  exact Finset.sum_congr rfl fun i _ ↦ coordInf_eq_uniformExpect_coordVar i f

/-- Unnormalized sum identity for total influence:
$\mathrm{AS}[f] \cdot \prod_{i \in \iota} |\Omega_i| = \sum_{x \in \Omega} \sum_{i \in \iota}
(\mathrm{Var}_i f)(x)$. -/
theorem totalInf_mul_card_eq_sum_coordVar (f : (∀ j, Ω j) → ℝ) :
    totalInf f * (∏ i : ι, (Fintype.card (Ω i) : ℝ)) =
      ∑ x : (∀ j, Ω j), ∑ i : ι, coordVar i f x := by
  rw [totalInf_eq_uniformExpect_sum_coordVar, ← Nat.cast_prod, ← Fintype.card_pi,
    uniformExpect_mul_card]

/-- Characterization of zero coordinate influence: $\mathrm{Inf}_i[f] = 0$ if and only if
$L_i f = 0$. -/
theorem coordInf_eq_zero_iff_coordLaplacian_eq_zero (i : ι) (f : (∀ j, Ω j) → ℝ) :
    coordInf i f = 0 ↔ coordLaplacian i f = 0 := by
  rw [coordInf_def, uniformInner_comm, uniformInner_coordLaplacian_self,
    uniformInner_self_eq_zero_iff]

end TowerAndVarianceIdentities

section InfluenceBasicProps
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- Nonnegativity $\mathrm{Inf}_i[f] \ge 0$ of coordinate influence. -/
theorem coordInf_nonneg (i : ι) (f : (∀ j, Ω j) → ℝ) : 0 ≤ coordInf i f := by
  by_cases hne : ∀ j, Nonempty (Ω j)
  · rw [coordInf_eq_uniformExpect_coordLaplacian_sq]
    exact uniformExpect_nonneg fun x ↦ sq_nonneg _
  · push Not at hne; obtain ⟨j, hj⟩ := hne
    have hEmpty : IsEmpty (∀ k, Ω k) := ⟨fun x ↦ hj.false (x j)⟩
    simp [coordInf_def, uniformInner_def, uniformExpect_def]

/-- Nonnegativity $\mathrm{AS}[f] \ge 0$ of total influence. -/
theorem totalInf_nonneg (f : (∀ j, Ω j) → ℝ) : 0 ≤ totalInf f :=
  Finset.sum_nonneg fun i _ ↦ coordInf_nonneg i f

/-- Every constant function has zero coordinate influence. -/
@[simp]
theorem coordInf_const (i : ι) (c : ℝ) : coordInf i (fun _ : ∀ j, Ω j ↦ c) = 0 := by
  by_cases hne : ∀ j, Nonempty (Ω j)
  · have hni : Nonempty (Ω i) := hne i; simp [coordInf_def]
  · push Not at hne; obtain ⟨j, hj⟩ := hne
    have hEmpty : IsEmpty (∀ k, Ω k) := ⟨fun x ↦ hj.false (x j)⟩
    simp [coordInf_def, uniformInner_def, uniformExpect_def]

/-- Every constant function has zero total influence. -/
@[simp]
theorem totalInf_const (c : ℝ) : totalInf (fun _ : ∀ j, Ω j ↦ c) = 0 := by simp [totalInf_def]

/-- On a subsingleton coordinate factor $\Omega_i$, every function has zero $i$-th coordinate
influence. -/
@[simp]
theorem coordInf_of_subsingleton (i : ι) [Subsingleton (Ω i)] (f : (∀ j, Ω j) → ℝ) :
    coordInf i f = 0 := by
  by_cases hne : ∀ j, Nonempty (Ω j)
  · rw [coordInf_eq_uniformExpect_coordVar]; simp
  · push Not at hne; obtain ⟨j, hj⟩ := hne
    have hEmpty : IsEmpty (∀ k, Ω k) := ⟨fun x ↦ hj.false (x j)⟩
    simp [coordInf_def, uniformInner_def, uniformExpect_def]

/-- If every coordinate alphabet satisfies $|\Omega_i| \le 1$, then every function on
$\prod_i \Omega_i$ has zero total influence. -/
theorem totalInf_eq_zero_of_forall_card_le_one {f : (∀ j, Ω j) → ℝ}
    (h : ∀ i, Fintype.card (Ω i) ≤ 1) :
    totalInf f = 0 := by
  rw [totalInf_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hsub : Subsingleton (Ω i) := Fintype.card_le_one_iff_subsingleton.mp (h i)
  exact coordInf_of_subsingleton i f

end InfluenceBasicProps

/-! ### 3. Spectral Expansions and Plancherel's Influence Formula -/

section FreqSupport
variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]

/-- Frequency support $\mathrm{supp}(\alpha) = \{i \in \iota : \alpha_i \ne 0\}$ of a multi-index
$\alpha \in \mathrm{FreqIdx}(\Omega)$. -/
def freqSupport (α : FreqIdx Ω) : Finset ι :=
  Finset.univ.filter (fun i ↦ α i ≠ 0)

/-- Explicit unfolding formula for `PaperLib.ProductFourier.freqSupport`. -/
@[grind =]
theorem freqSupport_def (α : FreqIdx Ω) :
    freqSupport α = Finset.univ.filter (fun i ↦ α i ≠ 0) := by rfl

/-- Membership in the frequency support `PaperLib.ProductFourier.freqSupport`. -/
@[simp, grind =]
theorem mem_freqSupport_iff {α : FreqIdx Ω} {i : ι} : i ∈ freqSupport α ↔ α i ≠ 0 := by
  simp [freqSupport_def]

/-- The zero frequency multi-index has empty frequency support. -/
@[simp, grind =]
theorem freqSupport_zeroFreq : freqSupport (zeroFreq Ω) = ∅ := by ext i; simp

/-- A frequency multi-index has empty support if and only if it is the zero frequency. -/
@[simp, grind =]
theorem freqSupport_eq_empty_iff {α : FreqIdx Ω} : freqSupport α = ∅ ↔ α = zeroFreq Ω := by
  simp [Finset.ext_iff, funext_iff]

/-- A frequency multi-index $\alpha$ is nonzero if and only if $|\mathrm{supp}(\alpha)| \ge 1$. -/
theorem one_le_card_freqSupport_iff {α : FreqIdx Ω} :
    1 ≤ (freqSupport α).card ↔ α ≠ zeroFreq Ω := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero, freqSupport_eq_empty_iff]

end FreqSupport

section SpectralInfluence
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  [∀ i, Nonempty (Ω i)]

/-- Coordinate expectation eigenrelation on product Fourier characters:
$E_i \phi_\alpha = \phi_\alpha$ if $\alpha_i = 0$ and $0$ if $\alpha_i \ne 0$. -/
theorem ProductFourierBasis.coordExpect_char (B : ProductFourierBasis Ω) (i : ι)
    (α : FreqIdx Ω) :
    coordExpect i (B.char α) = if α i = 0 then B.char α else 0 := by
  ext x
  have hfac : ∀ y : Ω i, B.char α (Function.update x i y) =
      B.coordBasis i (α i) y * ∏ j ∈ Finset.univ.erase i, B.coordBasis j (α j) (x j) := by
    intro y
    rw [B.char_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  rw [coordExpect_def]; simp_rw [hfac]; rw [uniformExpect_mul_const]
  split_ifs with hα
  · have h0 : B.coordBasis i (α i) = fun _ ↦ 1 := funext fun y ↦ by
      rw [hα, (B.coordBasis i).zero_apply]
    rw [h0, uniformExpect_const, one_mul, B.char_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hα,
      (B.coordBasis i).zero_apply, one_mul]
  · rw [(B.coordBasis i).uniformExpect_of_ne_zero hα, zero_mul, Pi.zero_apply]

/-- Coordinate Laplacian eigenrelation on product Fourier characters:
$L_i \phi_\alpha = 0$ if $\alpha_i = 0$ and $\phi_\alpha$ if $\alpha_i \ne 0$. -/
theorem ProductFourierBasis.coordLaplacian_char (B : ProductFourierBasis Ω) (i : ι)
    (α : FreqIdx Ω) :
    coordLaplacian i (B.char α) = if α i = 0 then 0 else B.char α := by
  ext x; rw [coordLaplacian_apply, B.coordExpect_char]; split_ifs <;> simp

/-- Fourier coefficients of `PaperLib.ProductFourier.coordExpect`:
$\widehat{E_i f}(\alpha) = \mathbf{1}_{\alpha_i = 0}\,\widehat{f}(\alpha)$. -/
@[simp, grind =]
theorem ProductFourierBasis.coeff_coordExpect (B : ProductFourierBasis Ω) (i : ι)
    (f : (∀ j, Ω j) → ℝ) (α : FreqIdx Ω) :
    B.coeff (coordExpect i f) α = if α i = 0 then B.coeff f α else 0 := by
  rw [B.coeff_def, uniformInner_coordExpect_comm, B.coordExpect_char]
  split_ifs <;> [exact (B.coeff_def f α).symm; exact uniformInner_zero_right f]

/-- Fourier coefficients of `PaperLib.ProductFourier.coordLaplacian`:
$\widehat{L_i f}(\alpha) = \mathbf{1}_{\alpha_i \ne 0}\,\widehat{f}(\alpha)$. -/
@[simp, grind =]
theorem ProductFourierBasis.coeff_coordLaplacian (B : ProductFourierBasis Ω) (i : ι)
    (f : (∀ j, Ω j) → ℝ) (α : FreqIdx Ω) :
    B.coeff (coordLaplacian i f) α = if α i = 0 then 0 else B.coeff f α := by
  rw [B.coeff_def, uniformInner_coordLaplacian_comm, B.coordLaplacian_char]
  split_ifs <;> [exact uniformInner_zero_right f; exact (B.coeff_def f α).symm]

/-- Spectral expansion of `PaperLib.ProductFourier.coordExpect` in any product Fourier basis:
$(E_i f)(x) = \sum_{\alpha : \alpha_i = 0} \widehat{f}(\alpha)\,\phi_\alpha(x)$. -/
theorem ProductFourierBasis.coordExpect_eq_sum_coeff (B : ProductFourierBasis Ω) (i : ι)
    (f : (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) :
    coordExpect i f x =
      ∑ α ∈ Finset.univ.filter (fun α : FreqIdx Ω ↦ α i = 0), B.coeff f α * B.char α x := by
  rw [← B.fourier_inversion (coordExpect i f) x]
  simp_rw [B.coeff_coordExpect, ite_mul, zero_mul, ← Finset.sum_filter]

/-- Spectral expansion of `PaperLib.ProductFourier.coordLaplacian` in any product Fourier basis:
$(L_i f)(x) = \sum_{\alpha : \alpha_i \ne 0} \widehat{f}(\alpha)\,\phi_\alpha(x)$. -/
theorem ProductFourierBasis.coordLaplacian_eq_sum_coeff (B : ProductFourierBasis Ω) (i : ι)
    (f : (∀ j, Ω j) → ℝ) (x : ∀ j, Ω j) :
    coordLaplacian i f x =
      ∑ α ∈ Finset.univ.filter (fun α : FreqIdx Ω ↦ α i ≠ 0), B.coeff f α * B.char α x := by
  rw [← B.fourier_inversion (coordLaplacian i f) x]; simp_rw [B.coeff_coordLaplacian]
  rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun α _ ↦ by by_cases h : α i = 0 <;> simp [h]

/-- Plancherel's formula for coordinate influence in any product Fourier basis:
$\mathrm{Inf}_i[f] = \sum_{\alpha : \alpha_i \ne 0} \widehat{f}(\alpha)^2$. -/
theorem ProductFourierBasis.coordInf_eq_sum_coeff_sq (B : ProductFourierBasis Ω) (i : ι)
    (f : (∀ j, Ω j) → ℝ) :
    coordInf i f = ∑ α ∈ Finset.univ.filter (fun α : FreqIdx Ω ↦ α i ≠ 0), (B.coeff f α) ^ 2 := by
  rw [coordInf_eq_uniformExpect_coordLaplacian_sq, B.plancherel (coordLaplacian i f),
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [B.coeff_coordLaplacian]; by_cases h : α i = 0 <;> simp [h]

/-- Plancherel's formula for total influence in any product Fourier basis:
$\mathrm{AS}[f] = \sum_{\alpha} |\mathrm{supp}(\alpha)|\,\widehat{f}(\alpha)^2$. -/
theorem ProductFourierBasis.totalInf_eq_sum_card_freqSupport_mul_coeff_sq
    (B : ProductFourierBasis Ω) (f : (∀ j, Ω j) → ℝ) :
    totalInf f = ∑ α : FreqIdx Ω, ((freqSupport α).card : ℝ) * (B.coeff f α) ^ 2 := by
  rw [totalInf_def]; simp_rw [B.coordInf_eq_sum_coeff_sq, Finset.sum_filter]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_filter, ← freqSupport_def, Finset.sum_const, nsmul_eq_mul]

end SpectralInfluence

/-! ### 4. Efron–Stein / Poincaré Inequality, Range Bounds, and Hypercube Bridge -/

section PoincareAndRangeBounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  [∀ i, Nonempty (Ω i)]

/-- **Discrete Efron–Stein / Poincaré inequality**: on any finite product space of nonempty
coordinate factors, $\mathrm{Var}[f] \le \mathrm{AS}[f] = \sum_{i \in \iota} \mathrm{Inf}_i[f]$. -/
theorem uniformVar_le_totalInf (f : (∀ j, Ω j) → ℝ) :
    uniformVar f ≤ totalInf f := by
  let B := defaultProductFourierBasis Ω
  rw [B.uniformVar_eq_sum_coeff_sq, B.totalInf_eq_sum_card_freqSupport_mul_coeff_sq,
    Finset.sum_filter]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  split_ifs with hα
  · have h1 : (1 : ℝ) ≤ (freqSupport α).card :=
      Nat.one_le_cast.mpr (one_le_card_freqSupport_iff.mpr hα)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Every single coordinate influence is bounded above by the global variance:
$\mathrm{Inf}_i[f] \le \mathrm{Var}[f]$. -/
theorem coordInf_le_uniformVar (i : ι) (f : (∀ j, Ω j) → ℝ) :
    coordInf i f ≤ uniformVar f := by
  let B := defaultProductFourierBasis Ω
  rw [B.coordInf_eq_sum_coeff_sq, B.uniformVar_eq_sum_coeff_sq]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun α hα ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
  rw [Finset.mem_filter] at hα ⊢
  exact ⟨Finset.mem_univ α, fun h0 ↦ hα.2 (by simp [h0])⟩

/-- Exact spectral deficit identity for the Efron–Stein–Poincaré inequality:
$\mathrm{AS}[f] - \mathrm{Var}[f] = \sum_{|\mathrm{supp}(\alpha)| \ge 2}
(|\mathrm{supp}(\alpha)| - 1)\,\widehat{f}(\alpha)^2$. -/
theorem ProductFourierBasis.totalInf_sub_uniformVar_eq_sum (B : ProductFourierBasis Ω)
    (f : (∀ j, Ω j) → ℝ) :
    totalInf f - uniformVar f =
      ∑ α ∈ Finset.univ.filter (fun α : FreqIdx Ω ↦ 2 ≤ (freqSupport α).card),
        (((freqSupport α).card : ℝ) - 1) * (B.coeff f α) ^ 2 := by
  rw [B.totalInf_eq_sum_card_freqSupport_mul_coeff_sq, B.uniformVar_eq_sum_coeff_sq,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases h0 : α = zeroFreq Ω
  · subst h0; simp
  · have h1 : 1 ≤ (freqSupport α).card := one_le_card_freqSupport_iff.mpr h0
    by_cases h2 : 2 ≤ (freqSupport α).card
    · simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte, h2]; ring
    · have hc1 : (freqSupport α).card = 1 := by omega
      simp [h0, hc1]

/-- Equality $\mathrm{Var}[f] = \mathrm{AS}[f]$ in the Efron–Stein–Poincaré inequality holds if and
only if $\widehat{f}(\alpha) = 0$ whenever $|\mathrm{supp}(\alpha)| \ge 2$. -/
theorem ProductFourierBasis.uniformVar_eq_totalInf_iff (B : ProductFourierBasis Ω)
    (f : (∀ j, Ω j) → ℝ) :
    uniformVar f = totalInf f ↔
      ∀ α : FreqIdx Ω, 2 ≤ (freqSupport α).card → B.coeff f α = 0 := by
  have hnn : ∀ α ∈ Finset.univ.filter (fun α : FreqIdx Ω ↦ 2 ≤ (freqSupport α).card),
      0 ≤ (((freqSupport α).card : ℝ) - 1) * (B.coeff f α) ^ 2 := fun α hα ↦ by
    have h2 : (2 : ℝ) ≤ (freqSupport α).card := Nat.ofNat_le_cast.mpr (Finset.mem_filter.mp hα).2
    exact mul_nonneg (by linarith) (sq_nonneg _)
  rw [eq_comm, ← sub_eq_zero, B.totalInf_sub_uniformVar_eq_sum,
    Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun hall α h2 ↦ ?_, fun h0 α hα ↦ ?_⟩
  · have hmul := hall α (Finset.mem_filter.mpr ⟨Finset.mem_univ α, h2⟩)
    have hge : (2 : ℝ) ≤ (freqSupport α).card := Nat.ofNat_le_cast.mpr h2
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left (by linarith))
  · rw [h0 α (Finset.mem_filter.mp hα).2, sq, mul_zero, mul_zero]

/-- Bounded-range coordinate influence inequality on $[m, M]$: if $f(x) \in [m, M]$ for all $x$,
then $\mathrm{Inf}_i[f] \le (M - m)^2 / 4$. -/
theorem coordInf_le_sub_sq_div_four (i : ι) {f : (∀ j, Ω j) → ℝ} {m M : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc m M) :
    coordInf i f ≤ (M - m) ^ 2 / 4 := by
  rw [coordInf_eq_uniformExpect_coordVar]
  exact (uniformExpect_mono (coordVar_le_sub_sq_div_four i hf)).trans_eq (uniformExpect_const _)

/-- Bounded-range coordinate influence inequality on $[0, M]$: if $f(x) \in [0, M]$ for all $x$,
then $\mathrm{Inf}_i[f] \le M^2 / 4$. -/
theorem coordInf_le_sq_div_four (i : ι) {f : (∀ j, Ω j) → ℝ} {M : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc 0 M) :
    coordInf i f ≤ M ^ 2 / 4 := by
  simpa only [sub_zero] using coordInf_le_sub_sq_div_four i hf

/-- Bounded-range total influence inequality on $[m, M]$: if $f(x) \in [m, M]$ for all $x$, then
$\mathrm{AS}[f] \le |\iota| \cdot (M - m)^2 / 4$. -/
theorem totalInf_le_card_mul_sub_sq_div_four {f : (∀ j, Ω j) → ℝ} {m M : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc m M) :
    totalInf f ≤ (Fintype.card ι : ℝ) * ((M - m) ^ 2 / 4) := by
  rw [totalInf_def]
  exact (Finset.sum_le_sum fun i _ ↦ coordInf_le_sub_sq_div_four i hf).trans_eq (by simp)

/-- Bounded-range total influence inequality on $[0, M]$: if $f(x) \in [0, M]$ for all $x$, then
$\mathrm{AS}[f] \le |\iota| \cdot M^2 / 4$. -/
theorem totalInf_le_card_mul_sq_div_four {f : (∀ j, Ω j) → ℝ} {M : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc 0 M) :
    totalInf f ≤ (Fintype.card ι : ℝ) * (M ^ 2 / 4) := by
  simpa only [sub_zero] using totalInf_le_card_mul_sub_sq_div_four hf

end PoincareAndRangeBounds

section BooleanHypercubeBridge

/-- Exact agreement between `PaperLib.ProductFourier.coordExpect` on $\Omega_i = \mathrm{Bool}$ and
`BooleanFunction.coordExpect`. -/
theorem coordExpect_bool_eq {ι : Type*} [DecidableEq ι] (i : ι) (f : (ι → Bool) → ℝ) :
    coordExpect (Ω := fun _ ↦ Bool) i f = BooleanFunction.coordExpect i f := by
  ext x
  rw [coordExpect_def, uniformExpect_def, Fintype.sum_bool, Fintype.card_bool,
    BooleanFunction.coordExpect_apply]
  push_cast; ring

/-- Exact agreement between `PaperLib.ProductFourier.coordVar` on $\Omega_i = \mathrm{Bool}$ and
the squared discrete derivative $(D_i f(x))^2$. -/
theorem coordVar_bool_eq {ι : Type*} [DecidableEq ι] (i : ι) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) :
    coordVar (Ω := fun _ ↦ Bool) i f x = (BooleanFunction.coordDiff i f x) ^ 2 := by
  rw [coordVar_def, uniformVar_def, uniformExpect_def, uniformExpect_def, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.card_bool, BooleanFunction.coordDiff_apply]
  push_cast; ring

/-- Exact agreement between `PaperLib.ProductFourier.uniformExpect` on $\iota \to \mathrm{Bool}$ and
`BooleanFunction.cubeExpect`. -/
theorem uniformExpect_bool_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    uniformExpect f = BooleanFunction.cubeExpect f := by
  have huniv : ∀ (i₁ i₂ : Fintype (ι → Bool)),
      @Finset.univ (ι → Bool) i₁ = @Finset.univ (ι → Bool) i₂ :=
    fun i₁ i₂ ↦ Subsingleton.elim i₁ i₂ ▸ rfl
  rw [uniformExpect_def, BooleanFunction.cubeExpect_def, Fintype.card_fun, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat]
  exact congrArg (· / (2 : ℝ) ^ Fintype.card ι) (congrArg (fun s ↦ ∑ x ∈ s, f x) (huniv _ _))

/-- Exact agreement between `PaperLib.ProductFourier.coordInf` on $\Omega_i = \mathrm{Bool}$ and
`BooleanFunction.coordInf`. -/
theorem coordInf_bool_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (f : (ι → Bool) → ℝ) :
    coordInf (Ω := fun _ ↦ Bool) i f = BooleanFunction.coordInf i f := by
  rw [coordInf_eq_uniformExpect_coordVar, BooleanFunction.coordInf_def, ← uniformExpect_bool_eq]
  exact uniformExpect_congr fun x ↦ coordVar_bool_eq i f x

/-- Exact agreement between `PaperLib.ProductFourier.totalInf` on $\Omega_i = \mathrm{Bool}$ and
`BooleanFunction.totalInf`. -/
theorem totalInf_bool_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    totalInf (Ω := fun _ ↦ Bool) f = BooleanFunction.totalInf f := by
  rw [totalInf_def, BooleanFunction.totalInf_def]
  exact Finset.sum_congr rfl fun i _ ↦ coordInf_bool_eq i f

end BooleanHypercubeBridge

end PaperLib.ProductFourier

end
