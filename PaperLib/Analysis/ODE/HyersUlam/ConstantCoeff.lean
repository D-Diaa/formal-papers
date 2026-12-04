/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import PaperLib.Analysis.ODE.HyersUlam.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Constant-Coefficient Factored Differential Operators and Resonance Instability

Algebraic and analytic theory for constant-coefficient first-order and factored higher-order linear
differential operators `(D + w₀)(D + w₁) ⋯ (D + w_{n-1})` on `ℝ → E` for complex normed spaces
`E`, quantitative and existential Hyers–Ulam stability predicates for factored constant-coefficient
equations, exponential shift-difference operators `(Δ_{w, h} g)(s) = g(s + h) - exp(-w h) • g(s)`,
factor commutation and permutation invariance, kernel annihilation and reduction on open upper rays
`(a, ∞)`, and Hyers–Ulam resonance instability on `(a, ∞)` and `(-∞, b)` whenever at least one
characteristic parameter `w k` has zero real part.

## Main definitions

* `PaperLib.ODE.constFirstOrderOp`: first-order operator `(D + w) g (s) = g'(s) + w • g(s)` on a
  complex normed space `E`.
* `PaperLib.ODE.factoredConstOp`: `n`-fold factored constant-coefficient operator
  `(D + w₀) ⋯ (D + w_{n-1}) g` on a complex normed space `E`.
* `PaperLib.ODE.HasFactoredConstHyersUlamConstantOn`,
  `PaperLib.ODE.IsFactoredConstHyersUlamStableOn`: quantitative and existential Hyers–Ulam
  stability predicates for `factoredConstOp w y = 0` on `U : Set ℝ` in a complex normed space `E`.
* `PaperLib.ODE.expShiftDiff`: exponential shift-difference operator
  `g(s + h) - Complex.exp (-w * h) • g(s)`.
* `PaperLib.ODE.iteratedExpShiftDiff`: `m`-fold iterated exponential shift-difference operator.

## Main results

* `PaperLib.ODE.constFirstOrderOp_eq_firstOrderWeightOp`,
  `PaperLib.ODE.constFirstOrderOp_const_smul`, `PaperLib.ODE.factoredConstOp_const_smul`:
  identification with unit-weight `PaperLib.ODE.firstOrderWeightOp` and complex scalar homogeneity
  on complex normed spaces.
* `PaperLib.ODE.constFirstOrderOp_comm`, `PaperLib.ODE.factoredConstOp_comp_equiv`: pairwise
  commutativity and `Equiv.Perm (Fin n)` invariance of `PaperLib.ODE.factoredConstOp` on open
  subsets of `ℝ`.
* `PaperLib.ODE.deriv_expShiftDiff_Ioi`, `PaperLib.ODE.isTimesDifferentiableOn_expShiftDiff_Ioi`,
  `PaperLib.ODE.isTimesDifferentiableOn_iteratedExpShiftDiff_Ioi`,
  `PaperLib.ODE.expShiftDiff_constFirstOrderOp_Ioi`,
  `PaperLib.ODE.expShiftDiff_eq_zero_of_constFirstOrderOp_eq_zero_Ioi`,
  `PaperLib.ODE.exists_iteratedExpShiftDiff_eq_mul_exp_of_factoredConstOp_eq_zero_Ioi`:
  regularity preservation, commutation, kernel annihilation, and iterated kernel reduction of
  `PaperLib.ODE.factoredConstOp` on `Set.Ioi a`.
* `PaperLib.ODE.exists_contDiff_unbounded_sub_of_exists_re_eq_zero_Ioi`,
  `PaperLib.ODE.exists_contDiff_unbounded_sub_of_exists_re_eq_zero_Iio`,
  `PaperLib.ODE.not_isFactoredConstHyersUlamStableOn_of_exists_re_eq_zero_Ioi`,
  `PaperLib.ODE.not_isFactoredConstHyersUlamStableOn_of_exists_re_eq_zero_Iio`: smooth resonance
  witnesses and failure of Hyers–Ulam stability on `Set.Ioi a` and `Set.Iio b` whenever
  `∃ k, (w k).re = 0`.

## References

* C. Alsina and R. Ger, *On some inequalities and stability results related to the exponential
  function*, J. Inequal. Appl. **1998** (1998), no. 4, 246904, `doi:10.1155/s102558349800023x`.
* D. H. Hyers, G. Isac, and T. M. Rassias, *Stability of Functional Equations in Several
  Variables*, Birkhäuser, Boston, 1998, `doi:10.1007/978-1-4612-1790-9`.
* S.-M. Jung, *Hyers–Ulam–Rassias Stability of Functional Equations in Nonlinear Analysis*,
  Springer, 2011, `doi:10.1007/978-1-4419-9637-4`.
* T. Miura, S. Miyajima, and S.-E. Takahasi, *Hyers–Ulam stability of linear differential operator
  with constant coefficients*, Math. Nachr. **258** (2003), 90–96, `doi:10.1002/mana.200310088`.
* S.-E. Takahasi, T. Miura, and S. Miyajima, *On the Hyers–Ulam stability of the Banach
  space-valued differential equation $y' = \lambda y$*, Bull. Korean Math. Soc. **39** (2002),
  no. 2, 309–315, `doi:10.4134/bkms.2002.39.2.309`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.ODE

/-! ### 1. Constant-Coefficient Factored and Shift-Difference Operators -/

section FactoredOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

/-- The constant-coefficient first-order linear differential operator
`(D + w) g (s) = g'(s) + w • g(s)` acting on functions `g : ℝ → E`. -/
noncomputable def constFirstOrderOp (w : ℂ) (g : ℝ → E) (s : ℝ) : E :=
  deriv g s + w • g s

/-- Explicit function-level defining formula for `PaperLib.ODE.constFirstOrderOp`. -/
theorem constFirstOrderOp_def (w : ℂ) (g : ℝ → E) :
    constFirstOrderOp w g = fun s ↦ deriv g s + w • g s := by rfl

/-- Pointwise evaluation formula for `PaperLib.ODE.constFirstOrderOp`. -/
@[grind =]
theorem constFirstOrderOp_apply (w : ℂ) (g : ℝ → E) (s : ℝ) :
    constFirstOrderOp w g s = deriv g s + w • g s := by rfl

/-- Identification of `PaperLib.ODE.constFirstOrderOp` with unit-weight
`PaperLib.ODE.firstOrderWeightOp`. -/
theorem constFirstOrderOp_eq_firstOrderWeightOp (w : ℂ) (g : ℝ → E) (s : ℝ) :
    constFirstOrderOp w g s = firstOrderWeightOp (fun _ ↦ 1) w g s := by
  simp [constFirstOrderOp_apply, firstOrderWeightOp_apply]

/-- `PaperLib.ODE.constFirstOrderOp` sends the zero function `0 : ℝ → E` to `0`. -/
@[simp]
theorem constFirstOrderOp_zero_fun (w : ℂ) : constFirstOrderOp w (0 : ℝ → E) = 0 := by
  ext s
  simp [constFirstOrderOp_apply, Pi.zero_def]

/-- `PaperLib.ODE.constFirstOrderOp` commutes with negation of functions. -/
theorem constFirstOrderOp_neg (w : ℂ) (g : ℝ → E) (s : ℝ) :
    constFirstOrderOp w (-g) s = -constFirstOrderOp w g s := by
  simp only [constFirstOrderOp_apply, Pi.neg_apply, deriv.neg, smul_neg, neg_add]

/-- Pointwise additivity of `PaperLib.ODE.constFirstOrderOp` at a point of differentiability. -/
theorem constFirstOrderOp_add (w : ℂ) {g₁ g₂ : ℝ → E} {s : ℝ}
    (hg₁ : DifferentiableAt ℝ g₁ s) (hg₂ : DifferentiableAt ℝ g₂ s) :
    constFirstOrderOp w (g₁ + g₂) s = constFirstOrderOp w g₁ s + constFirstOrderOp w g₂ s := by
  simp only [constFirstOrderOp_apply, Pi.add_apply, deriv_add hg₁ hg₂, smul_add]
  abel

/-- Pointwise subtraction law for `PaperLib.ODE.constFirstOrderOp` at a point of
differentiability. -/
theorem constFirstOrderOp_sub (w : ℂ) {g₁ g₂ : ℝ → E} {s : ℝ}
    (hg₁ : DifferentiableAt ℝ g₁ s) (hg₂ : DifferentiableAt ℝ g₂ s) :
    constFirstOrderOp w (g₁ - g₂) s = constFirstOrderOp w g₁ s - constFirstOrderOp w g₂ s := by
  simp only [constFirstOrderOp_apply, Pi.sub_apply, deriv_sub hg₁ hg₂, smul_sub]
  abel

/-- Complex scalar homogeneity of `PaperLib.ODE.constFirstOrderOp`. -/
theorem constFirstOrderOp_const_smul [IsScalarTower ℝ ℂ E] (w c : ℂ) (g : ℝ → E) (s : ℝ) :
    constFirstOrderOp w (fun u ↦ c • g u) s = c • constFirstOrderOp w g s := by
  simp only [constFirstOrderOp_apply,
    show deriv (fun u ↦ c • g u) s = c • deriv g s from deriv_fun_const_smul_field c g,
    smul_add, smul_comm w c]

/-- Complex constant multiplication homogeneity of `PaperLib.ODE.constFirstOrderOp` on
`ℝ → ℂ`. -/
theorem constFirstOrderOp_const_mul (w c : ℂ) (g : ℝ → ℂ) (s : ℝ) :
    constFirstOrderOp w (fun u ↦ c * g u) s = c * constFirstOrderOp w g s :=
  constFirstOrderOp_const_smul w c g s

/-- Local congruence of `PaperLib.ODE.constFirstOrderOp` on an open set `U ⊆ ℝ`. -/
theorem constFirstOrderOp_congr_of_isOpen {U : Set ℝ} (hU : IsOpen U) {g₁ g₂ : ℝ → E}
    (h : EqOn g₁ g₂ U) {s : ℝ} (hs : s ∈ U) (w : ℂ) :
    constFirstOrderOp w g₁ s = constFirstOrderOp w g₂ s := by
  have hev : g₁ =ᶠ[𝓝 s] g₂ := h.eventuallyEq_of_mem (hU.mem_nhds hs)
  simp only [constFirstOrderOp_apply, hev.deriv_eq, h hs]

/-- Reflection identity for `PaperLib.ODE.constFirstOrderOp` under `s ↦ -s`. -/
theorem constFirstOrderOp_comp_neg (w : ℂ) {g : ℝ → E} {s : ℝ}
    (hg : DifferentiableAt ℝ g (-s)) :
    constFirstOrderOp w (fun u ↦ g (-u)) s = -constFirstOrderOp (-w) g (-s) := by
  have hd : deriv (fun u ↦ g (-u)) s = (-1 : ℝ) • deriv g (-s) :=
    (hg.hasDerivAt.scomp s (hasDerivAt_neg s)).deriv
  simp only [constFirstOrderOp_apply, hd, neg_smul, one_smul, neg_add, neg_neg]

/-- The `n`-th order factored constant-coefficient linear differential operator
`(D + w₀)(D + w₁) ⋯ (D + w_{n-1}) g` acting on `g : ℝ → E`. -/
noncomputable def factoredConstOp : ∀ {n : ℕ}, (Fin n → ℂ) → (ℝ → E) → ℝ → E
  | 0, _, g => g
  | _ + 1, w, g => constFirstOrderOp (w 0) (factoredConstOp (w ∘ Fin.succ) g)

/-- Explicit right-fold defining representation of `PaperLib.ODE.factoredConstOp`. -/
theorem factoredConstOp_def {n : ℕ} (w : Fin n → ℂ) (g : ℝ → E) :
    factoredConstOp w g = Fin.foldr n (fun i f ↦ constFirstOrderOp (w i) f) g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.foldr_succ]
    exact congrArg (constFirstOrderOp (w 0)) (ih (w ∘ Fin.succ))

/-- Base-case evaluation of `PaperLib.ODE.factoredConstOp` at order `0`. -/
@[simp, grind =]
theorem factoredConstOp_zero (w : Fin 0 → ℂ) (g : ℝ → E) :
    factoredConstOp w g = g := by rfl

/-- Recursive step evaluation of `PaperLib.ODE.factoredConstOp` at order `n + 1`. -/
@[simp, grind =]
theorem factoredConstOp_succ {n : ℕ} (w : Fin (n + 1) → ℂ) (g : ℝ → E) :
    factoredConstOp w g = constFirstOrderOp (w 0) (factoredConstOp (w ∘ Fin.succ) g) := by rfl

/-- First-order specialization of `PaperLib.ODE.factoredConstOp` at order `1`. -/
theorem factoredConstOp_one (w : Fin 1 → ℂ) (g : ℝ → E) :
    factoredConstOp w g = constFirstOrderOp (w 0) g := by rfl

/-- `PaperLib.ODE.factoredConstOp` sends the zero function `0 : ℝ → E` to `0`. -/
@[simp]
theorem factoredConstOp_zero_fun {n : ℕ} (w : Fin n → ℂ) :
    factoredConstOp w (0 : ℝ → E) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih (w ∘ Fin.succ)]

/-- Complex scalar homogeneity of `PaperLib.ODE.factoredConstOp`. -/
theorem factoredConstOp_const_smul [IsScalarTower ℝ ℂ E] {n : ℕ} (w : Fin n → ℂ) (c : ℂ)
    (g : ℝ → E) (s : ℝ) :
    factoredConstOp w (fun u ↦ c • g u) s = c • factoredConstOp w g s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [factoredConstOp_succ]
    have hfun : factoredConstOp (w ∘ Fin.succ) (fun u ↦ c • g u) =
        fun u ↦ c • factoredConstOp (w ∘ Fin.succ) g u := by
      ext u
      exact ih (w ∘ Fin.succ) u
    rw [hfun, constFirstOrderOp_const_smul]

/-- Complex constant multiplication homogeneity of `PaperLib.ODE.factoredConstOp` on
`ℝ → ℂ`. -/
theorem factoredConstOp_const_mul {n : ℕ} (w : Fin n → ℂ) (c : ℂ) (g : ℝ → ℂ) (s : ℝ) :
    factoredConstOp w (fun u ↦ c * g u) s = c * factoredConstOp w g s :=
  factoredConstOp_const_smul w c g s

/-- `PaperLib.ODE.factoredConstOp` commutes with negation of functions. -/
theorem factoredConstOp_neg {n : ℕ} (w : Fin n → ℂ) (g : ℝ → E) (s : ℝ) :
    factoredConstOp w (-g) s = -factoredConstOp w g s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [factoredConstOp_succ]
    have hfun : factoredConstOp (w ∘ Fin.succ) (-g) = -factoredConstOp (w ∘ Fin.succ) g := by
      ext u
      exact ih (w ∘ Fin.succ) u
    rw [hfun, constFirstOrderOp_neg]

/-- Local congruence of `PaperLib.ODE.factoredConstOp` on an open set `U ⊆ ℝ`. -/
theorem factoredConstOp_congr_of_isOpen {n : ℕ} (w : Fin n → ℂ) {U : Set ℝ} (hU : IsOpen U)
    {g₁ g₂ : ℝ → E} (h : EqOn g₁ g₂ U) {s : ℝ} (hs : s ∈ U) :
    factoredConstOp w g₁ s = factoredConstOp w g₂ s := by
  induction n generalizing s with
  | zero => exact h hs
  | succ n ih =>
    exact constFirstOrderOp_congr_of_isOpen hU
      (fun u hu ↦ ih (w ∘ Fin.succ) hu) hs (w 0)

/-- Smoothness preservation for `PaperLib.ODE.constFirstOrderOp` on `ContDiff ℝ ⊤` functions. -/
theorem contDiff_constFirstOrderOp [IsScalarTower ℝ ℂ E] (w : ℂ) {g : ℝ → E}
    (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (constFirstOrderOp w g) :=
  hg.deriv'.add (hg.const_smul w)

/-- Smoothness preservation for `PaperLib.ODE.factoredConstOp` on `ContDiff ℝ ⊤` functions. -/
theorem contDiff_factoredConstOp [IsScalarTower ℝ ℂ E] {n : ℕ} (w : Fin n → ℂ) {g : ℝ → E}
    (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (factoredConstOp w g) := by
  induction n with
  | zero => exact hg
  | succ n ih => exact contDiff_constFirstOrderOp (w 0) (ih (w ∘ Fin.succ))

end FactoredOperators

section FactoredStabilityDefs

/-- Quantitative Hyers–Ulam stability constant `K > 0` on `U : Set ℝ` for the homogeneous
factored constant-coefficient equation `factoredConstOp w y = 0` in a complex normed space `E`:
every `n`-times classically differentiable `ε`-approximate solution on `U` lies within uniform
distance `K * ε` on `U` of an exact `n`-times classically differentiable solution. -/
def HasFactoredConstHyersUlamConstantOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] {n : ℕ} (w : Fin n → ℂ) (U : Set ℝ) (K : ℝ) : Prop :=
  0 < K ∧ ∀ ε > 0, ∀ x : ℝ → E, IsTimesDifferentiableOn n x U →
    (∀ s ∈ U, ‖factoredConstOp w x s‖ ≤ ε) →
    ∃ y : ℝ → E, IsTimesDifferentiableOn n y U ∧
      (∀ s ∈ U, factoredConstOp w y s = 0) ∧
      ∀ s ∈ U, ‖y s - x s‖ ≤ K * ε

/-- Explicit defining formula for `PaperLib.ODE.HasFactoredConstHyersUlamConstantOn`. -/
theorem hasFactoredConstHyersUlamConstantOn_def (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {n : ℕ} (w : Fin n → ℂ) (U : Set ℝ) (K : ℝ) :
    HasFactoredConstHyersUlamConstantOn E w U K =
      (0 < K ∧ ∀ ε > 0, ∀ x : ℝ → E, IsTimesDifferentiableOn n x U →
        (∀ s ∈ U, ‖factoredConstOp w x s‖ ≤ ε) →
        ∃ y : ℝ → E, IsTimesDifferentiableOn n y U ∧
          (∀ s ∈ U, factoredConstOp w y s = 0) ∧
          ∀ s ∈ U, ‖y s - x s‖ ≤ K * ε) := by rfl

/-- Characterization of `PaperLib.ODE.HasFactoredConstHyersUlamConstantOn`. -/
@[grind =]
theorem hasFactoredConstHyersUlamConstantOn_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {n : ℕ} {w : Fin n → ℂ} {U : Set ℝ} {K : ℝ} :
    HasFactoredConstHyersUlamConstantOn E w U K ↔
      0 < K ∧ ∀ ε > 0, ∀ x : ℝ → E, IsTimesDifferentiableOn n x U →
        (∀ s ∈ U, ‖factoredConstOp w x s‖ ≤ ε) →
        ∃ y : ℝ → E, IsTimesDifferentiableOn n y U ∧
          (∀ s ∈ U, factoredConstOp w y s = 0) ∧
          ∀ s ∈ U, ‖y s - x s‖ ≤ K * ε := by rfl

/-- Existential Hyers–Ulam stability on `U : Set ℝ` for `factoredConstOp w y = 0` in a complex
normed space `E`. -/
def IsFactoredConstHyersUlamStableOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] {n : ℕ} (w : Fin n → ℂ) (U : Set ℝ) : Prop :=
  ∃ K : ℝ, HasFactoredConstHyersUlamConstantOn E w U K

/-- Explicit defining formula for `PaperLib.ODE.IsFactoredConstHyersUlamStableOn`. -/
theorem isFactoredConstHyersUlamStableOn_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] {n : ℕ} (w : Fin n → ℂ) (U : Set ℝ) :
    IsFactoredConstHyersUlamStableOn E w U =
      ∃ K : ℝ, HasFactoredConstHyersUlamConstantOn E w U K := by rfl

/-- Characterization of `PaperLib.ODE.IsFactoredConstHyersUlamStableOn`. -/
@[grind =]
theorem isFactoredConstHyersUlamStableOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] {n : ℕ} {w : Fin n → ℂ} {U : Set ℝ} :
    IsFactoredConstHyersUlamStableOn E w U ↔
      ∃ K : ℝ, HasFactoredConstHyersUlamConstantOn E w U K := by rfl

/-- Every factored Hyers–Ulam stability constant `K` is strictly positive. -/
theorem HasFactoredConstHyersUlamConstantOn.pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {n : ℕ} {w : Fin n → ℂ} {U : Set ℝ} {K : ℝ}
    (h : HasFactoredConstHyersUlamConstantOn E w U K) : 0 < K := h.1

/-- Any explicit factored Hyers–Ulam constant witnesses
`PaperLib.ODE.IsFactoredConstHyersUlamStableOn`. -/
theorem HasFactoredConstHyersUlamConstantOn.isFactoredConstHyersUlamStableOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] {n : ℕ} {w : Fin n → ℂ}
    {U : Set ℝ} {K : ℝ} (h : HasFactoredConstHyersUlamConstantOn E w U K) :
    IsFactoredConstHyersUlamStableOn E w U := ⟨K, h⟩

/-- Enlarging the constant `K ≤ K'` preserves
`PaperLib.ODE.HasFactoredConstHyersUlamConstantOn`. -/
theorem HasFactoredConstHyersUlamConstantOn.mono_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {n : ℕ} {w : Fin n → ℂ} {U : Set ℝ} {K K' : ℝ}
    (h : HasFactoredConstHyersUlamConstantOn E w U K) (hKK' : K ≤ K') :
    HasFactoredConstHyersUlamConstantOn E w U K' := by
  refine ⟨lt_of_lt_of_le h.1 hKK', fun ε hε x hx hx_op ↦ ?_⟩
  obtain ⟨y, hy_diff, hy_sol, hy_est⟩ := h.2 ε hε x hx hx_op
  exact ⟨y, hy_diff, hy_sol, fun s hs ↦
    (hy_est s hs).trans (mul_le_mul_of_nonneg_right hKK' hε.le)⟩

end FactoredStabilityDefs

section ShiftDiffDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The exponential shift-difference operator
`(Δ_{w, h} g)(s) = g(s + h) - Complex.exp (-w * h) • g(s)` associated with parameter `w : ℂ` and
step `h : ℝ`. -/
noncomputable def expShiftDiff (w : ℂ) (h : ℝ) (g : ℝ → E) (s : ℝ) : E :=
  g (s + h) - Complex.exp (-w * h) • g s

/-- Explicit function-level defining formula for `PaperLib.ODE.expShiftDiff`. -/
theorem expShiftDiff_def (w : ℂ) (h : ℝ) (g : ℝ → E) :
    expShiftDiff w h g = fun s ↦ g (s + h) - Complex.exp (-w * h) • g s := by rfl

/-- Pointwise evaluation formula for `PaperLib.ODE.expShiftDiff`. -/
@[grind =]
theorem expShiftDiff_apply (w : ℂ) (h : ℝ) (g : ℝ → E) (s : ℝ) :
    expShiftDiff w h g s = g (s + h) - Complex.exp (-w * h) • g s := by rfl

/-- Pointwise subtraction law for `PaperLib.ODE.expShiftDiff`. -/
theorem expShiftDiff_sub (w : ℂ) (h : ℝ) (g₁ g₂ : ℝ → E) (s : ℝ) :
    expShiftDiff w h (g₁ - g₂) s = expShiftDiff w h g₁ s - expShiftDiff w h g₂ s := by
  simp only [expShiftDiff_apply, Pi.sub_apply, smul_sub]
  abel

/-- The `m`-fold iterated exponential shift-difference operator associated with weights
`w : Fin m → ℂ` and common step `h : ℝ`. -/
noncomputable def iteratedExpShiftDiff : ∀ {m : ℕ}, (Fin m → ℂ) → ℝ → (ℝ → E) → ℝ → E
  | 0, _, _, g => g
  | _ + 1, w, h, g => expShiftDiff (w 0) h (iteratedExpShiftDiff (w ∘ Fin.succ) h g)

/-- Explicit right-fold defining representation of `PaperLib.ODE.iteratedExpShiftDiff`. -/
theorem iteratedExpShiftDiff_def {m : ℕ} (w : Fin m → ℂ) (h : ℝ) (g : ℝ → E) :
    iteratedExpShiftDiff w h g = Fin.foldr m (fun i f ↦ expShiftDiff (w i) h f) g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Fin.foldr_succ]
    exact congrArg (expShiftDiff (w 0) h) (ih (w ∘ Fin.succ))

/-- Base-case evaluation of `PaperLib.ODE.iteratedExpShiftDiff` at order `0`. -/
@[simp, grind =]
theorem iteratedExpShiftDiff_zero (w : Fin 0 → ℂ) (h : ℝ) (g : ℝ → E) :
    iteratedExpShiftDiff w h g = g := by rfl

/-- Recursive step evaluation of `PaperLib.ODE.iteratedExpShiftDiff` at order `m + 1`. -/
@[simp, grind =]
theorem iteratedExpShiftDiff_succ {m : ℕ} (w : Fin (m + 1) → ℂ) (h : ℝ) (g : ℝ → E) :
    iteratedExpShiftDiff w h g =
      expShiftDiff (w 0) h (iteratedExpShiftDiff (w ∘ Fin.succ) h g) := by rfl

/-- Subtraction law for `PaperLib.ODE.iteratedExpShiftDiff`. -/
theorem iteratedExpShiftDiff_sub {m : ℕ} (w : Fin m → ℂ) (h : ℝ) (g₁ g₂ : ℝ → E) (s : ℝ) :
    iteratedExpShiftDiff w h (g₁ - g₂) s =
      iteratedExpShiftDiff w h g₁ s - iteratedExpShiftDiff w h g₂ s := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    have hfun : iteratedExpShiftDiff (w ∘ Fin.succ) h (g₁ - g₂) =
        iteratedExpShiftDiff (w ∘ Fin.succ) h g₁ - iteratedExpShiftDiff (w ∘ Fin.succ) h g₂ := by
      ext u
      exact ih (w ∘ Fin.succ) u
    simp only [iteratedExpShiftDiff_succ, hfun, expShiftDiff_sub]

end ShiftDiffDefs

/-! ### 2. Regularity, Commutativity, Linearity, Reflection, and Permutation Invariance -/

section RegularityAndCommutation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

private lemma isTimesDifferentiableOn_constFirstOrderOp [IsScalarTower ℝ ℂ E] {U : Set ℝ}
    (hU : IsOpen U) {n : ℕ} (w : ℂ) {g : ℝ → E} (hg : IsTimesDifferentiableOn (n + 1) g U) :
    IsTimesDifferentiableOn n (constFirstOrderOp w g) U := by
  have heq : constFirstOrderOp w g = firstOrderWeightOp (fun _ ↦ 1) w g :=
    funext (constFirstOrderOp_eq_firstOrderWeightOp w g)
  rw [heq]
  exact hg.firstOrderWeightOp w hU contDiffOn_const

/-- Applying `PaperLib.ODE.constFirstOrderOp` consumes one derivative of `DifferentiableOn`
regularity on an open set `U ⊆ ℝ`. -/
theorem differentiableOn_deriv_iterate_constFirstOrderOp [IsScalarTower ℝ ℂ E] {U : Set ℝ}
    (hU : IsOpen U) {n : ℕ} (w : ℂ) {g : ℝ → E}
    (hg : ∀ k < n + 1, DifferentiableOn ℝ (deriv^[k] g) U) :
    ∀ k < n, DifferentiableOn ℝ (deriv^[k] (constFirstOrderOp w g)) U :=
  isTimesDifferentiableOn_iff_forall_iterate_deriv.mp
    (isTimesDifferentiableOn_constFirstOrderOp hU w
      (isTimesDifferentiableOn_iff_forall_iterate_deriv.mpr hg))

private lemma isTimesDifferentiableOn_factoredConstOp [IsScalarTower ℝ ℂ E] {U : Set ℝ}
    (hU : IsOpen U) :
    ∀ {n m : ℕ} (w : Fin n → ℂ) {g : ℝ → E},
      IsTimesDifferentiableOn (m + n) g U →
      IsTimesDifferentiableOn m (factoredConstOp w g) U
  | 0, _, _, _, hg => hg
  | n + 1, m, w, g, hg => by
    have hg' : IsTimesDifferentiableOn ((m + 1) + n) g U := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hg
    exact isTimesDifferentiableOn_constFirstOrderOp hU (w 0)
      (isTimesDifferentiableOn_factoredConstOp hU (m := m + 1) (w ∘ Fin.succ) hg')

/-- Additivity of `PaperLib.ODE.factoredConstOp` on an open set `U ⊆ ℝ`. -/
theorem factoredConstOp_add [IsScalarTower ℝ ℂ E] {n : ℕ} (w : Fin n → ℂ) {U : Set ℝ}
    (hU : IsOpen U) {g₁ g₂ : ℝ → E}
    (hg₁ : IsTimesDifferentiableOn n g₁ U) (hg₂ : IsTimesDifferentiableOn n g₂ U)
    {s : ℝ} (hs : s ∈ U) :
    factoredConstOp w (g₁ + g₂) s = factoredConstOp w g₁ s + factoredConstOp w g₂ s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [factoredConstOp_succ]
    have heq : EqOn (factoredConstOp (w ∘ Fin.succ) (g₁ + g₂))
        (factoredConstOp (w ∘ Fin.succ) g₁ + factoredConstOp (w ∘ Fin.succ) g₂) U :=
      fun u hu ↦ ih (w ∘ Fin.succ) (hg₁.of_le (Nat.le_succ n)) (hg₂.of_le (Nat.le_succ n)) hu
    rw [constFirstOrderOp_congr_of_isOpen hU heq hs]
    have hd₁ : DifferentiableAt ℝ (factoredConstOp (w ∘ Fin.succ) g₁) s :=
      ((isTimesDifferentiableOn_factoredConstOp hU (m := 1) (w ∘ Fin.succ)
        (by simpa [Nat.add_comm] using hg₁)).differentiableOn Nat.zero_lt_one).differentiableAt
        (hU.mem_nhds hs)
    have hd₂ : DifferentiableAt ℝ (factoredConstOp (w ∘ Fin.succ) g₂) s :=
      ((isTimesDifferentiableOn_factoredConstOp hU (m := 1) (w ∘ Fin.succ)
        (by simpa [Nat.add_comm] using hg₂)).differentiableOn Nat.zero_lt_one).differentiableAt
        (hU.mem_nhds hs)
    exact constFirstOrderOp_add (w 0) hd₁ hd₂

/-- Subtraction law for `PaperLib.ODE.factoredConstOp` on an open set `U ⊆ ℝ`. -/
theorem factoredConstOp_sub [IsScalarTower ℝ ℂ E] {n : ℕ} (w : Fin n → ℂ) {U : Set ℝ}
    (hU : IsOpen U) {g₁ g₂ : ℝ → E}
    (hg₁ : IsTimesDifferentiableOn n g₁ U) (hg₂ : IsTimesDifferentiableOn n g₂ U)
    {s : ℝ} (hs : s ∈ U) :
    factoredConstOp w (g₁ - g₂) s = factoredConstOp w g₁ s - factoredConstOp w g₂ s := by
  have hg₂_neg : IsTimesDifferentiableOn n (-g₂) U := hg₂.neg
  rw [sub_eq_add_neg, factoredConstOp_add w hU hg₁ hg₂_neg hs, factoredConstOp_neg,
    sub_eq_add_neg]

/-- Reflection identity for `PaperLib.ODE.factoredConstOp` under `u ↦ -u` on an open set
`U ⊆ ℝ`. -/
theorem factoredConstOp_comp_neg [IsScalarTower ℝ ℂ E] {n : ℕ} (w : Fin n → ℂ) {U : Set ℝ}
    (hU : IsOpen U) {g : ℝ → E} (hg : IsTimesDifferentiableOn n g U) {s : ℝ} (hs : -s ∈ U) :
    factoredConstOp w (fun u ↦ g (-u)) s = ((-1 : ℂ) ^ n) • factoredConstOp (-w) g (-s) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have hU_neg : IsOpen {u : ℝ | -u ∈ U} := hU.preimage continuous_neg
    have heq : EqOn (factoredConstOp (w ∘ Fin.succ) (fun u ↦ g (-u)))
        (fun u ↦ ((-1 : ℂ) ^ n) • factoredConstOp (-(w ∘ Fin.succ)) g (-u))
        {u : ℝ | -u ∈ U} :=
      fun u hu ↦ ih (w ∘ Fin.succ) (hg.of_le (Nat.le_succ n)) hu
    simp only [factoredConstOp_succ]
    rw [constFirstOrderOp_congr_of_isOpen hU_neg heq hs, constFirstOrderOp_const_smul]
    have hd : DifferentiableAt ℝ (factoredConstOp (-(w ∘ Fin.succ)) g) (-s) :=
      ((isTimesDifferentiableOn_factoredConstOp hU (m := 1) (-(w ∘ Fin.succ))
        (by simpa [Nat.add_comm] using hg)).differentiableOn Nat.zero_lt_one).differentiableAt
        (hU.mem_nhds hs)
    rw [constFirstOrderOp_comp_neg (w 0) hd]
    have hneg_succ : (-(w ∘ Fin.succ)) = (-w) ∘ Fin.succ := rfl
    rw [hneg_succ, show -w 0 = (-w) 0 from rfl, pow_succ, mul_smul, neg_one_smul]

/-- Two constant-coefficient first-order differential operators commute on any open set `U ⊆ ℝ`
where `g` and `deriv g` are differentiable. -/
theorem constFirstOrderOp_comm [IsScalarTower ℝ ℂ E] {U : Set ℝ} (hU : IsOpen U) (w₁ w₂ : ℂ)
    {g : ℝ → E} (hg : DifferentiableOn ℝ g U) (hdg : DifferentiableOn ℝ (deriv g) U)
    {s : ℝ} (hs : s ∈ U) :
    constFirstOrderOp w₁ (constFirstOrderOp w₂ g) s =
      constFirstOrderOp w₂ (constFirstOrderOp w₁ g) s := by
  have hg_at : DifferentiableAt ℝ g s := hg.differentiableAt (hU.mem_nhds hs)
  have hdg_at : DifferentiableAt ℝ (deriv g) s := hdg.differentiableAt (hU.mem_nhds hs)
  have hexpand : ∀ a b : ℂ, constFirstOrderOp a (constFirstOrderOp b g) s =
      deriv (deriv g) s + (a + b) • deriv g s + (a * b) • g s := by
    intro a b
    simp only [constFirstOrderOp_apply]
    rw [constFirstOrderOp_def, deriv_fun_add hdg_at (hg_at.fun_const_smul b),
      deriv_fun_const_smul_field b g, smul_add, add_smul, mul_smul]
    abel
  rw [hexpand w₁ w₂, hexpand w₂ w₁, add_comm w₁ w₂, mul_comm w₁ w₂]

private lemma factoredConstOp_swap_castSucc_succ [IsScalarTower ℝ ℂ E] {n : ℕ} (i : Fin n)
    (w : Fin (n + 1) → ℂ) {U : Set ℝ} (hU : IsOpen U) {g : ℝ → E}
    (hg : IsTimesDifferentiableOn (n + 1) g U) {s : ℝ} (hs : s ∈ U) :
    factoredConstOp (w ∘ Equiv.swap i.castSucc i.succ) g s = factoredConstOp w g s := by
  induction n generalizing s with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have h0 : (w ∘ Equiv.swap (0 : Fin (n + 1)).castSucc (0 : Fin (n + 1)).succ) 0 = w 1 := by
        simp [Fin.castSucc_zero, Fin.succ_zero_eq_one]
      have h1 : ((w ∘ Equiv.swap (0 : Fin (n + 1)).castSucc (0 : Fin (n + 1)).succ) ∘ Fin.succ) 0 =
          w 0 := by
        simp [Fin.castSucc_zero, Fin.succ_zero_eq_one]
      have htail : ((w ∘ Equiv.swap (0 : Fin (n + 1)).castSucc (0 : Fin (n + 1)).succ) ∘
          Fin.succ) ∘ Fin.succ = (w ∘ Fin.succ) ∘ Fin.succ := by
        ext x
        have hx0 : x.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
        have hx1 : x.succ.succ ≠ (1 : Fin (n + 2)) := by
          rw [← Fin.succ_zero_eq_one]
          exact Fin.succ_inj.ne.mpr (Fin.succ_ne_zero x)
        simp [Fin.castSucc_zero, Fin.succ_zero_eq_one, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
      simp only [factoredConstOp_succ, h0, h1, htail]
      have hreg := isTimesDifferentiableOn_factoredConstOp hU (m := 2)
        ((w ∘ Fin.succ) ∘ Fin.succ) (by rwa [show 2 + n = n + 1 + 1 by omega])
      have hreg1 := isTimesDifferentiableOn_succ_iff.mp hreg
      have hreg2 := isTimesDifferentiableOn_succ_iff.mp hreg1.2
      exact constFirstOrderOp_comm hU (w 1) (w 0) hreg1.1 hreg2.1 hs
    · have h0 : (w ∘ Equiv.swap j.succ.castSucc j.succ.succ) 0 = w 0 := by
        simp only [Function.comp_apply, Fin.castSucc_succ]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
      have htail : (w ∘ Equiv.swap j.succ.castSucc j.succ.succ) ∘ Fin.succ =
          (w ∘ Fin.succ) ∘ Equiv.swap j.castSucc j.succ := by
        ext x
        simp only [Function.comp_apply, Fin.castSucc_succ]
        by_cases hx1 : x = j.castSucc
        · subst hx1; simp
        · by_cases hx2 : x = j.succ
          · subst hx2; simp
          · have h1 : Fin.succ x ≠ Fin.succ j.castSucc := Fin.succ_inj.ne.mpr hx1
            have h2 : Fin.succ x ≠ Fin.succ j.succ := Fin.succ_inj.ne.mpr hx2
            rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp only [factoredConstOp_succ, h0, htail]
      exact constFirstOrderOp_congr_of_isOpen hU
        (fun u hu ↦ ih j (w ∘ Fin.succ) (hg.of_le (Nat.le_succ (n + 1))) hu) hs (w 0)

/-- Permutation invariance of `PaperLib.ODE.factoredConstOp` on an open set `U ⊆ ℝ`: reordering the
characteristic parameter tuple `w` by any `σ : Equiv.Perm (Fin n)` leaves `factoredConstOp w g`
unchanged on `U`. -/
theorem factoredConstOp_comp_equiv [IsScalarTower ℝ ℂ E] {n : ℕ} (w : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) {U : Set ℝ} (hU : IsOpen U) {g : ℝ → E}
    (hg : IsTimesDifferentiableOn n g U) {s : ℝ} (hs : s ∈ U) :
    factoredConstOp (w ∘ σ) g s = factoredConstOp w g s := by
  cases n with
  | zero => rfl
  | succ n =>
    have hmem : σ ∈ Submonoid.closure (Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hmem using Submonoid.closure_induction generalizing w s with
    | mem _ hτ =>
      rcases hτ with ⟨i, rfl⟩
      exact factoredConstOp_swap_castSucc_succ i w hU hg hs
    | one => rfl
    | mul τ₁ τ₂ _ _ ih₁ ih₂ =>
      have hmul : w ∘ ⇑(τ₁ * τ₂) = (w ∘ ⇑τ₁) ∘ ⇑τ₂ := rfl
      rw [hmul, ih₂ hs (w ∘ ⇑τ₁), ih₁ hs w]

end RegularityAndCommutation

/-! ### 3. Exponential Shift-Difference Bounds, Commutation, and Kernel Reduction -/

section ShiftDiffNormBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Boundedness preservation of `PaperLib.ODE.expShiftDiff` on `Set.Ioi a` for nonnegative step
`0 ≤ h`. -/
theorem norm_expShiftDiff_le_of_Ioi (w : ℂ) {a h B : ℝ} (hh : 0 ≤ h) {g : ℝ → E}
    (hg : ∀ s ∈ Ioi a, ‖g s‖ ≤ B) {s : ℝ} (hs : s ∈ Ioi a) :
    ‖expShiftDiff w h g s‖ ≤ (1 + ‖Complex.exp (-w * h)‖) * B := by
  have hsh : s + h ∈ Ioi a := by
    simp only [mem_Ioi] at hs ⊢
    linarith
  calc
    ‖expShiftDiff w h g s‖ = ‖g (s + h) - Complex.exp (-w * h) • g s‖ := rfl
    _ ≤ ‖g (s + h)‖ + ‖Complex.exp (-w * h) • g s‖ := norm_sub_le _ _
    _ = ‖g (s + h)‖ + ‖Complex.exp (-w * h)‖ * ‖g s‖ := by rw [norm_smul]
    _ ≤ B + ‖Complex.exp (-w * h)‖ * B := by
      gcongr
      · exact hg (s + h) hsh
      · exact hg s hs
    _ = (1 + ‖Complex.exp (-w * h)‖) * B := by ring

/-- Iterated boundedness preservation of `PaperLib.ODE.iteratedExpShiftDiff` on `Set.Ioi a` for
`0 ≤ h`. -/
theorem exists_norm_iteratedExpShiftDiff_le_of_Ioi {m : ℕ} (w : Fin m → ℂ) {a h B : ℝ}
    (hh : 0 ≤ h) {g : ℝ → E} (hg : ∀ s ∈ Ioi a, ‖g s‖ ≤ B) :
    ∃ B' : ℝ, ∀ s ∈ Ioi a, ‖iteratedExpShiftDiff w h g s‖ ≤ B' := by
  induction m with
  | zero => exact ⟨B, hg⟩
  | succ m ih =>
    rcases ih (w ∘ Fin.succ) with ⟨B', hB'⟩
    exact ⟨(1 + ‖Complex.exp (-w 0 * h)‖) * B',
      fun s hs ↦ norm_expShiftDiff_le_of_Ioi (w 0) hh hB' hs⟩

private lemma expShiftDiff_comm (w₁ w₂ : ℂ) (h : ℝ) (g : ℝ → E) :
    expShiftDiff w₁ h (expShiftDiff w₂ h g) = expShiftDiff w₂ h (expShiftDiff w₁ h g) := by
  ext s
  simp only [expShiftDiff_apply, smul_sub, smul_comm (Complex.exp (-w₁ * h))]
  abel

private lemma expShiftDiff_iteratedExpShiftDiff_comm :
    ∀ {m : ℕ} (u : ℂ) (w : Fin m → ℂ) (h : ℝ) (g : ℝ → E),
      expShiftDiff u h (iteratedExpShiftDiff w h g) =
        iteratedExpShiftDiff w h (expShiftDiff u h g)
  | 0, _, _, _, _ => rfl
  | _ + 1, u, w, h, g => by
    simp only [iteratedExpShiftDiff_succ]
    rw [expShiftDiff_comm, expShiftDiff_iteratedExpShiftDiff_comm]

end ShiftDiffNormBounds

section ShiftDiffTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

/-- Differentiability preservation of `PaperLib.ODE.expShiftDiff` on `Set.Ioi a` for `0 ≤ h`. -/
theorem differentiableOn_expShiftDiff_Ioi [IsScalarTower ℝ ℂ E] (w : ℂ) {a h : ℝ} (hh : 0 ≤ h)
    {g : ℝ → E} (hg : DifferentiableOn ℝ g (Ioi a)) :
    DifferentiableOn ℝ (expShiftDiff w h g) (Ioi a) := by
  intro s hs
  have hsh : s + h ∈ Ioi a := by
    simp only [mem_Ioi] at hs ⊢
    linarith
  have hd_shift : DifferentiableAt ℝ (fun u ↦ g (u + h)) s :=
    (hg.differentiableAt (isOpen_Ioi.mem_nhds hsh)).comp s (differentiableAt_id.add_const h)
  have hd_s : DifferentiableAt ℝ g s := hg.differentiableAt (isOpen_Ioi.mem_nhds hs)
  exact (hd_shift.sub (hd_s.const_smul _)).differentiableWithinAt

/-- Commutation of `deriv` with `PaperLib.ODE.expShiftDiff` on `Set.Ioi a` for `0 ≤ h`. -/
theorem deriv_expShiftDiff_Ioi [IsScalarTower ℝ ℂ E] (w : ℂ) {a h : ℝ} (hh : 0 ≤ h)
    {g : ℝ → E} (hg : DifferentiableOn ℝ g (Ioi a)) :
    ∀ s ∈ Ioi a, deriv (expShiftDiff w h g) s = expShiftDiff w h (deriv g) s := by
  intro s hs
  have hsh : s + h ∈ Ioi a := by
    simp only [mem_Ioi] at hs ⊢
    linarith
  have hd_sh : DifferentiableAt ℝ g (s + h) := hg.differentiableAt (isOpen_Ioi.mem_nhds hsh)
  have hd_s : DifferentiableAt ℝ g s := hg.differentiableAt (isOpen_Ioi.mem_nhds hs)
  have hlin : HasDerivAt (fun u : ℝ ↦ u + h) 1 s := by
    simpa using (hasDerivAt_id' s).add_const h
  have hd_comp : DifferentiableAt ℝ (fun u ↦ g (u + h)) s :=
    hd_sh.comp s (differentiableAt_id.add_const h)
  have hshift : deriv (fun u ↦ g (u + h)) s = (1 : ℝ) • deriv g (s + h) :=
    (hd_sh.hasDerivAt.scomp s hlin).deriv
  rw [expShiftDiff_def, deriv_fun_sub hd_comp (hd_s.fun_const_smul _), hshift, one_smul,
    deriv_fun_const_smul_field]
  rfl

/-- Iterated differentiability preservation of `PaperLib.ODE.expShiftDiff` on `Set.Ioi a` for
`0 ≤ h`. -/
theorem isTimesDifferentiableOn_expShiftDiff_Ioi [IsScalarTower ℝ ℂ E] (w : ℂ) {a h : ℝ}
    (hh : 0 ≤ h) {r : ℕ} {g : ℝ → E} (hg : IsTimesDifferentiableOn r g (Ioi a)) :
    IsTimesDifferentiableOn r (expShiftDiff w h g) (Ioi a) := by
  induction r generalizing g with
  | zero => exact isTimesDifferentiableOn_zero _ _
  | succ r ih =>
    rw [isTimesDifferentiableOn_succ_iff] at hg ⊢
    exact ⟨differentiableOn_expShiftDiff_Ioi w hh hg.1,
      (ih hg.2).congr_of_isOpen isOpen_Ioi
        (fun s hs ↦ (deriv_expShiftDiff_Ioi w hh hg.1 s hs).symm)⟩

/-- Commutation of `PaperLib.ODE.expShiftDiff` with `PaperLib.ODE.constFirstOrderOp` on
`Set.Ioi a` for `0 ≤ h`. -/
theorem expShiftDiff_constFirstOrderOp_Ioi [IsScalarTower ℝ ℂ E] (w w' : ℂ) {a h : ℝ} (hh : 0 ≤ h)
    {g : ℝ → E} (hg : DifferentiableOn ℝ g (Ioi a)) {s : ℝ} (hs : s ∈ Ioi a) :
    expShiftDiff w h (constFirstOrderOp w' g) s =
      constFirstOrderOp w' (expShiftDiff w h g) s := by
  simp only [constFirstOrderOp_apply, deriv_expShiftDiff_Ioi w hh hg s hs, expShiftDiff_apply,
    smul_sub, smul_add, smul_comm w' (Complex.exp (-w * h))]
  abel

private lemma exists_eq_mul_exp_of_constFirstOrderOp_eq_zero_Ioi [IsScalarTower ℝ ℂ E] (w : ℂ)
    {a : ℝ} {g : ℝ → E} (hg : DifferentiableOn ℝ g (Ioi a))
    (hker : ∀ s ∈ Ioi a, constFirstOrderOp w g s = 0) :
    ∃ c : E, ∀ s ∈ Ioi a, g s = Complex.exp (-w * s) • c := by
  let F : ℝ → E := fun s ↦ Complex.exp (w * s) • g s
  have hF_deriv : ∀ s ∈ Ioi a, HasDerivAt F 0 s := by
    intro s hs
    have hd_s : DifferentiableAt ℝ g s := hg.differentiableAt (isOpen_Ioi.mem_nhds hs)
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (w * u)) (Complex.exp (w * s) * w) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ w * (u : ℂ)) w s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul w
      exact hlin.cexp
    have hmul : HasDerivAt F
        (Complex.exp (w * s) • deriv g s + (Complex.exp (w * s) * w) • g s) s :=
      hexp.smul hd_s.hasDerivAt
    have hzero : Complex.exp (w * s) • deriv g s + (Complex.exp (w * s) * w) • g s = 0 := by
      calc
        Complex.exp (w * s) • deriv g s + (Complex.exp (w * s) * w) • g s
            = Complex.exp (w * s) • constFirstOrderOp w g s := by
          simp only [constFirstOrderOp_apply, smul_add, mul_smul]
        _ = 0 := by rw [hker s hs, smul_zero]
    rwa [hzero] at hmul
  have hF_diff : DifferentiableOn ℝ F (Ioi a) :=
    fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt
  have hF_fderiv : ∀ s ∈ Ioi a, fderivWithin ℝ F (Ioi a) s = 0 := by
    intro s hs
    rw [fderivWithin_of_isOpen isOpen_Ioi hs, (hF_deriv s hs).hasFDerivAt.fderiv]
    simp
  refine ⟨F (a + 1), fun s hs ↦ ?_⟩
  have ha1 : a + 1 ∈ Ioi a := by simp
  have heq : Complex.exp (w * s) • g s = F (a + 1) :=
    (convex_Ioi a).is_const_of_fderivWithin_eq_zero hF_diff hF_fderiv hs ha1
  calc
    g s = Complex.exp (-w * s) • (Complex.exp (w * s) • g s) := by
      rw [smul_smul, ← Complex.exp_add]
      simp
    _ = Complex.exp (-w * s) • F (a + 1) := by rw [heq]

/-- Kernel annihilation of `PaperLib.ODE.expShiftDiff` on `Set.Ioi a` (`0 ≤ h`): any solution of
`(D + w) g = 0` on `(a, ∞)` lies in the kernel of `expShiftDiff w h` on `(a, ∞)`. -/
theorem expShiftDiff_eq_zero_of_constFirstOrderOp_eq_zero_Ioi [IsScalarTower ℝ ℂ E] (w : ℂ)
    {a h : ℝ} (hh : 0 ≤ h) {g : ℝ → E} (hg : DifferentiableOn ℝ g (Ioi a))
    (hker : ∀ s ∈ Ioi a, constFirstOrderOp w g s = 0) {s : ℝ} (hs : s ∈ Ioi a) :
    expShiftDiff w h g s = 0 := by
  rcases exists_eq_mul_exp_of_constFirstOrderOp_eq_zero_Ioi w hg hker with ⟨c, hc⟩
  have hsh : s + h ∈ Ioi a := by
    simp only [mem_Ioi] at hs ⊢
    linarith
  simp only [expShiftDiff_apply, hc s hs, hc (s + h) hsh, Complex.ofReal_add, smul_smul]
  rw [show -w * ((s : ℂ) + (h : ℂ)) = -w * (h : ℂ) + -w * (s : ℂ) by ring, Complex.exp_add,
    sub_self]

private lemma expShiftDiff_factoredConstOp_Ioi [IsScalarTower ℝ ℂ E] (u : ℂ) {n : ℕ}
    (w : Fin n → ℂ) {a h : ℝ} (hh : 0 ≤ h) {g : ℝ → E}
    (hg : IsTimesDifferentiableOn n g (Ioi a)) {s : ℝ} (hs : s ∈ Ioi a) :
    expShiftDiff u h (factoredConstOp w g) s =
      factoredConstOp w (expShiftDiff u h g) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [factoredConstOp_succ]
    have hdf : DifferentiableOn ℝ (factoredConstOp (w ∘ Fin.succ) g) (Ioi a) :=
      (isTimesDifferentiableOn_factoredConstOp isOpen_Ioi (m := 1) (w ∘ Fin.succ)
        (by simpa [Nat.add_comm] using hg)).differentiableOn Nat.zero_lt_one
    rw [expShiftDiff_constFirstOrderOp_Ioi u (w 0) hh hdf hs]
    exact constFirstOrderOp_congr_of_isOpen isOpen_Ioi
      (fun t ht ↦ ih (w ∘ Fin.succ) (hg.of_le (Nat.le_succ n)) ht) hs (w 0)

/-- Differentiability preservation of `PaperLib.ODE.iteratedExpShiftDiff` on `Set.Ioi a` for
`0 ≤ h`. -/
theorem differentiableOn_iteratedExpShiftDiff_Ioi [IsScalarTower ℝ ℂ E] {m : ℕ} (w : Fin m → ℂ)
    {a h : ℝ} (hh : 0 ≤ h) {g : ℝ → E} (hg : DifferentiableOn ℝ g (Ioi a)) :
    DifferentiableOn ℝ (iteratedExpShiftDiff w h g) (Ioi a) := by
  induction m with
  | zero => exact hg
  | succ m ih => exact differentiableOn_expShiftDiff_Ioi (w 0) hh (ih (w ∘ Fin.succ))

/-- Iterated differentiability preservation of `PaperLib.ODE.iteratedExpShiftDiff` on `Set.Ioi a`
for `0 ≤ h`. -/
theorem isTimesDifferentiableOn_iteratedExpShiftDiff_Ioi [IsScalarTower ℝ ℂ E] {m : ℕ}
    (w : Fin m → ℂ) {a h : ℝ} (hh : 0 ≤ h) {r : ℕ} {g : ℝ → E}
    (hg : IsTimesDifferentiableOn r g (Ioi a)) :
    IsTimesDifferentiableOn r (iteratedExpShiftDiff w h g) (Ioi a) := by
  induction m with
  | zero => exact hg
  | succ m ih => exact isTimesDifferentiableOn_expShiftDiff_Ioi (w 0) hh (ih (w ∘ Fin.succ))

/-- Iterated kernel reduction on `Set.Ioi a` (`0 ≤ h`): if `factoredConstOp w Y = 0` on `(a, ∞)`
for `w : Fin (m + 1) → ℂ`, then applying `iteratedExpShiftDiff` along the first `m` parameters
`w ∘ Fin.castSucc` annihilates all but the last factor `constFirstOrderOp (w (Fin.last m))`. -/
theorem constFirstOrderOp_iteratedExpShiftDiff_eq_zero_Ioi [IsScalarTower ℝ ℂ E] {m : ℕ}
    (w : Fin (m + 1) → ℂ) {a h : ℝ} (hh : 0 ≤ h) {Y : ℝ → E}
    (hY : IsTimesDifferentiableOn (m + 1) Y (Ioi a))
    (hker : ∀ s ∈ Ioi a, factoredConstOp w Y s = 0) {s : ℝ} (hs : s ∈ Ioi a) :
    constFirstOrderOp (w (Fin.last m)) (iteratedExpShiftDiff (w ∘ Fin.castSucc) h Y) s = 0 := by
  induction m generalizing Y s with
  | zero =>
    simpa [Fin.last] using hker s hs
  | succ m ih =>
    have hdf : DifferentiableOn ℝ (factoredConstOp (w ∘ Fin.succ) Y) (Ioi a) :=
      (isTimesDifferentiableOn_factoredConstOp isOpen_Ioi (m := 1) (w ∘ Fin.succ)
        (by simpa [Nat.add_comm] using hY)).differentiableOn Nat.zero_lt_one
    have hker' : ∀ t ∈ Ioi a, factoredConstOp (w ∘ Fin.succ) (expShiftDiff (w 0) h Y) t = 0 := by
      intro t ht
      rw [← expShiftDiff_factoredConstOp_Ioi (w 0) (w ∘ Fin.succ) hh
        (hY.of_le (Nat.le_succ (m + 1))) ht]
      exact expShiftDiff_eq_zero_of_constFirstOrderOp_eq_zero_Ioi (w 0) hh hdf hker ht
    have hY' : IsTimesDifferentiableOn (m + 1) (expShiftDiff (w 0) h Y) (Ioi a) :=
      isTimesDifferentiableOn_expShiftDiff_Ioi (w 0) hh (hY.of_le (Nat.le_succ (m + 1)))
    have hstep := ih (w ∘ Fin.succ) hY' hker' hs
    have hcast : (w ∘ Fin.succ) ∘ Fin.castSucc = (w ∘ Fin.castSucc) ∘ Fin.succ := by
      ext i
      simp only [Function.comp_apply, Fin.castSucc_succ]
    have hfun : iteratedExpShiftDiff ((w ∘ Fin.succ) ∘ Fin.castSucc) h (expShiftDiff (w 0) h Y) =
        iteratedExpShiftDiff (w ∘ Fin.castSucc) h Y := by
      rw [hcast, ← expShiftDiff_iteratedExpShiftDiff_comm]
      rfl
    have hlast : (w ∘ Fin.succ) (Fin.last m) = w (Fin.last (m + 1)) := by
      simp [Fin.succ_last]
    rwa [hfun, hlast] at hstep

/-- Exponential representation of the `m`-fold shift-difference of any homogeneous solution of
`factoredConstOp w Y = 0` on `Set.Ioi a` (`0 ≤ h`). -/
theorem exists_iteratedExpShiftDiff_eq_mul_exp_of_factoredConstOp_eq_zero_Ioi
    [IsScalarTower ℝ ℂ E] {m : ℕ} (w : Fin (m + 1) → ℂ) {a h : ℝ} (hh : 0 ≤ h) {Y : ℝ → E}
    (hY : IsTimesDifferentiableOn (m + 1) Y (Ioi a))
    (hker : ∀ s ∈ Ioi a, factoredConstOp w Y s = 0) :
    ∃ c : E, ∀ s ∈ Ioi a,
      iteratedExpShiftDiff (w ∘ Fin.castSucc) h Y s = Complex.exp (-w (Fin.last m) * s) • c :=
  exists_eq_mul_exp_of_constFirstOrderOp_eq_zero_Ioi (w (Fin.last m))
    (differentiableOn_iteratedExpShiftDiff_Ioi (w ∘ Fin.castSucc) hh
      (hY.differentiableOn (Nat.zero_lt_succ m)))
    (fun _ hs ↦ constFirstOrderOp_iteratedExpShiftDiff_eq_zero_Ioi w hh hY hker hs)

end ShiftDiffTheory

/-! ### 4. Resonance Instability for Purely Imaginary Characteristic Roots -/

section ResonanceInstability

private noncomputable def quasiExp (w₀ : ℂ) (P : Polynomial ℂ) (s : ℝ) : ℂ :=
  P.eval (s : ℂ) * Complex.exp (-w₀ * s)

private lemma contDiff_quasiExp (w₀ : ℂ) (P : Polynomial ℂ) :
    ContDiff ℝ ⊤ (quasiExp w₀ P) := by
  have hpoly : ContDiff ℝ ⊤ (fun s : ℝ ↦ P.eval (s : ℂ)) := by
    refine Polynomial.induction_on' P (fun P₁ P₂ h₁ h₂ ↦ ?_) (fun n c ↦ ?_)
    · simp only [Polynomial.eval_add]
      exact h₁.add h₂
    · simp only [Polynomial.eval_monomial]
      exact contDiff_const.mul (Complex.ofRealCLM.contDiff.pow n)
  have hexp : ContDiff ℝ ⊤ (fun s : ℝ ↦ Complex.exp (-w₀ * s)) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  exact hpoly.mul hexp

private lemma hasDerivAt_eval_ofReal (P : Polynomial ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ P.eval (u : ℂ)) (P.derivative.eval (s : ℂ)) s := by
  refine Polynomial.induction_on' P (fun P₁ P₂ h₁ h₂ ↦ ?_) (fun n c ↦ ?_)
  · simp only [Polynomial.eval_add, Polynomial.derivative_add]
    exact h₁.add h₂
  · cases n with
    | zero =>
      simp only [Polynomial.eval_monomial, pow_zero, mul_one, Polynomial.derivative_monomial,
        Nat.cast_zero, mul_zero, zero_mul]
      exact hasDerivAt_const s c
    | succ n =>
      simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
      have hpow : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (n + 1))
          (((n + 1 : ℕ) : ℂ) * (s : ℂ) ^ n * 1) s :=
        (Complex.ofRealCLM.hasDerivAt (x := s)).pow (n + 1)
      have hcmul := hpow.const_mul c
      convert hcmul using 1
      push_cast
      ring

private lemma constFirstOrderOp_quasiExp (w₀ u : ℂ) (P : Polynomial ℂ) :
    constFirstOrderOp u (quasiExp w₀ P) =
      quasiExp w₀ (P.derivative + Polynomial.C (u - w₀) * P) := by
  ext s
  have hp : HasDerivAt (fun t : ℝ ↦ P.eval (t : ℂ)) (P.derivative.eval (s : ℂ)) s :=
    hasDerivAt_eval_ofReal P s
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-w₀ * t))
      (Complex.exp (-w₀ * s) * (-w₀)) s := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -w₀ * (t : ℂ)) (-w₀) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-w₀)
    exact hlin.cexp
  have hmul : HasDerivAt (quasiExp w₀ P)
      (P.derivative.eval (s : ℂ) * Complex.exp (-w₀ * s) +
        P.eval (s : ℂ) * (Complex.exp (-w₀ * s) * (-w₀))) s :=
    hp.mul hexp
  simp only [constFirstOrderOp_apply, smul_eq_mul, hmul.deriv, quasiExp, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C]
  ring

private lemma factoredConstOp_const_quasiExp (w₀ : ℂ) :
    ∀ (p : ℕ) (P : Polynomial ℂ),
      factoredConstOp (fun _ : Fin p ↦ w₀) (quasiExp w₀ P) =
        quasiExp w₀ (Polynomial.derivative^[p] P)
  | 0, P => rfl
  | p + 1, P => by
    simp only [factoredConstOp_succ]
    have hcomp : ((fun _ : Fin (p + 1) ↦ w₀) ∘ Fin.succ) = fun _ : Fin p ↦ w₀ := rfl
    rw [hcomp, factoredConstOp_const_quasiExp w₀ p P, constFirstOrderOp_quasiExp, sub_self,
      map_zero, zero_mul, add_zero, Function.iterate_succ_apply']

private lemma factoredConstOp_quasiExp_C (w₀ : ℂ) :
    ∀ {q : ℕ} (u : Fin q → ℂ) (c : ℂ),
      factoredConstOp u (quasiExp w₀ (Polynomial.C c)) =
        quasiExp w₀ (Polynomial.C ((∏ j : Fin q, (u j - w₀)) * c))
  | 0, _, c => by simp
  | q + 1, u, c => by
    simp only [factoredConstOp_succ]
    rw [factoredConstOp_quasiExp_C w₀ (u ∘ Fin.succ) c, constFirstOrderOp_quasiExp,
      Polynomial.derivative_C, zero_add, ← Polynomial.C_mul, Fin.prod_univ_succ, mul_assoc]
    rfl

private noncomputable def polyShiftDiff (w₀ u : ℂ) (h : ℝ) (P : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.C (Complex.exp (-w₀ * h)) * P.comp (Polynomial.X + Polynomial.C (h : ℂ)) -
    Polynomial.C (Complex.exp (-u * h)) * P

private lemma expShiftDiff_quasiExp (w₀ u : ℂ) (h : ℝ) (P : Polynomial ℂ) :
    expShiftDiff u h (quasiExp w₀ P) = quasiExp w₀ (polyShiftDiff w₀ u h P) := by
  ext s
  simp only [expShiftDiff_apply, smul_eq_mul, quasiExp, polyShiftDiff, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Complex.ofReal_add]
  rw [show -w₀ * ((s : ℂ) + (h : ℂ)) = -w₀ * (h : ℂ) + -w₀ * (s : ℂ) by ring, Complex.exp_add]
  ring

private def IsExactDeg (d : ℕ) (P : Polynomial ℂ) : Prop :=
  (∀ k > d, P.coeff k = 0) ∧ P.coeff d ≠ 0

private lemma coeff_X_add_C_pow (c : ℂ) (j k : ℕ) :
    ((Polynomial.X + Polynomial.C c) ^ j).coeff k =
      if k ≤ j then (j.choose k : ℂ) * c ^ (j - k) else 0 := by
  rw [add_pow]
  have hsum : (∑ m ∈ Finset.range (j + 1),
      Polynomial.X ^ m * Polynomial.C c ^ (j - m) * (j.choose m : Polynomial ℂ)) =
      ∑ m ∈ Finset.range (j + 1),
        Polynomial.C ((j.choose m : ℂ) * c ^ (j - m)) * Polynomial.X ^ m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    calc Polynomial.X ^ m * Polynomial.C c ^ (j - m) * (j.choose m : Polynomial ℂ)
        = (Polynomial.C (j.choose m : ℂ) * Polynomial.C (c ^ (j - m))) * Polynomial.X ^ m := by
          rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
          ring
      _ = Polynomial.C ((j.choose m : ℂ) * c ^ (j - m)) * Polynomial.X ^ m := by
          rw [Polynomial.C_mul]
  rw [hsum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  have hite : (∑ x ∈ Finset.range (j + 1),
      if k = x then (j.choose x : ℂ) * c ^ (j - x) else 0) =
      if k ∈ Finset.range (j + 1) then (j.choose k : ℂ) * c ^ (j - k) else 0 := by
    simp [Finset.sum_ite_eq]
  simp only [hite, Finset.mem_range_succ_iff]

private lemma isExactDeg_polyShiftDiff_self (w₀ : ℂ) {h : ℝ} (hh : h ≠ 0) {d : ℕ}
    {P : Polynomial ℂ} (hP : IsExactDeg (d + 1) P) :
    IsExactDeg d (polyShiftDiff w₀ w₀ h P) := by
  have hc_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hdeg : P.natDegree < d + 2 :=
    Nat.lt_succ_iff.mpr (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hP.1 k hk)
  have hP_sum : P = ∑ j ∈ Finset.range (d + 2), Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' P (d + 2) hdeg
  have hdiff_eq : P.comp (Polynomial.X + Polynomial.C (h : ℂ)) - P =
      ∑ j ∈ Finset.range (d + 2),
        Polynomial.C (P.coeff j) *
          ((Polynomial.X + Polynomial.C (h : ℂ)) ^ j - Polynomial.X ^ j) := by
    conv_lhs => rw [hP_sum]
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_sub]
  have hpoly : polyShiftDiff w₀ w₀ h P =
      Polynomial.C (Complex.exp (-w₀ * h)) *
        (P.comp (Polynomial.X + Polynomial.C (h : ℂ)) - P) := by
    simp [polyShiftDiff, mul_sub]
  have hterm_zero : ∀ j k : ℕ, j ≤ k →
      (((Polynomial.X + Polynomial.C (h : ℂ)) ^ j - Polynomial.X ^ j).coeff k) = 0 := by
    intro j k hjk
    rw [Polynomial.coeff_sub, coeff_X_add_C_pow, Polynomial.coeff_X_pow]
    rcases hjk.eq_or_lt with rfl | hlt
    · simp
    · have hnotle : ¬ k ≤ j := not_le.mpr hlt
      have hne : k ≠ j := hlt.ne'
      simp [hnotle, hne]
  constructor
  · intro k hk
    rw [hpoly, Polynomial.coeff_C_mul, hdiff_eq, Polynomial.finsetSum_coeff]
    suffices h0 : (∑ j ∈ Finset.range (d + 2),
        (Polynomial.C (P.coeff j) *
          ((Polynomial.X + Polynomial.C (h : ℂ)) ^ j - Polynomial.X ^ j)).coeff k) = 0 by
      rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Polynomial.coeff_C_mul, hterm_zero j k (by rw [Finset.mem_range] at hj; omega), mul_zero]
  · rw [hpoly, Polynomial.coeff_C_mul, hdiff_eq, Finset.sum_range_succ, Polynomial.coeff_add,
      Polynomial.finsetSum_coeff]
    have hlow : (∑ j ∈ Finset.range (d + 1),
        (Polynomial.C (P.coeff j) *
          ((Polynomial.X + Polynomial.C (h : ℂ)) ^ j - Polynomial.X ^ j)).coeff d) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Polynomial.coeff_C_mul, hterm_zero j d (Finset.mem_range_succ_iff.mp hj), mul_zero]
    rw [hlow, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub, coeff_X_add_C_pow,
      Polynomial.coeff_X_pow]
    have hle : d ≤ d + 1 := Nat.le_succ d
    have hne : d ≠ d + 1 := (Nat.lt_succ_self d).ne
    simp only [hle, ↓reduceIte, hne, Nat.add_sub_cancel_left, pow_one, sub_zero,
      Nat.choose_succ_self_right]
    refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hP.2 (mul_ne_zero ?_ hc_ne))
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)

private lemma iteratedExpShiftDiff_const_quasiExp_aux (w₀ : ℂ) {h : ℝ} (hh : h ≠ 0) :
    ∀ (r d : ℕ) {P : Polynomial ℂ}, IsExactDeg (d + 1 + r) P →
      ∃ P₁ : Polynomial ℂ, IsExactDeg (d + 1) P₁ ∧
        iteratedExpShiftDiff (fun _ : Fin r ↦ w₀) h (quasiExp w₀ P) = quasiExp w₀ P₁
  | 0, _, P, hP => ⟨P, hP, rfl⟩
  | r + 1, d, P, hP => by
    have hcomp : ((fun _ : Fin (r + 1) ↦ w₀) ∘ Fin.succ) = fun _ : Fin r ↦ w₀ := rfl
    have hd_eq : d + 1 + (r + 1) = (d + 1) + 1 + r := by omega
    rw [hd_eq] at hP
    rcases iteratedExpShiftDiff_const_quasiExp_aux w₀ hh r (d + 1) hP with ⟨P', hP', heq⟩
    refine ⟨polyShiftDiff w₀ w₀ h P', isExactDeg_polyShiftDiff_self w₀ hh hP', ?_⟩
    rw [iteratedExpShiftDiff_succ, hcomp, heq, expShiftDiff_quasiExp]

private lemma iteratedExpShiftDiff_const_quasiExp (w₀ : ℂ) {h : ℝ} (hh : h ≠ 0) (r : ℕ)
    {P : Polynomial ℂ} (hP : IsExactDeg (r + 1) P) :
    ∃ P₁ : Polynomial ℂ, IsExactDeg 1 P₁ ∧
      iteratedExpShiftDiff (fun _ : Fin r ↦ w₀) h (quasiExp w₀ P) = quasiExp w₀ P₁ :=
  iteratedExpShiftDiff_const_quasiExp_aux w₀ hh r 0 (by simpa [Nat.add_comm] using hP)

private lemma polyShiftDiff_linear (w₀ u : ℂ) (h : ℝ) (a₁ a₀ : ℂ) :
    polyShiftDiff w₀ u h (Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) =
      Polynomial.C ((Complex.exp (-w₀ * h) - Complex.exp (-u * h)) * a₁) * Polynomial.X +
        Polynomial.C (Complex.exp (-w₀ * h) * (a₁ * (h : ℂ) + a₀) -
          Complex.exp (-u * h) * a₀) := by
  simp only [polyShiftDiff, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, map_sub, map_mul, map_add]
  ring

private lemma iteratedExpShiftDiff_linear_quasiExp (w₀ : ℂ) (h : ℝ) :
    ∀ {q : ℕ} (u : Fin q → ℂ),
      (∀ j : Fin q, Complex.exp (-w₀ * h) ≠ Complex.exp (-u j * h)) →
      ∀ {a₁ a₀ : ℂ}, a₁ ≠ 0 →
      ∃ b₁ b₀ : ℂ, b₁ ≠ 0 ∧
        iteratedExpShiftDiff u h
          (quasiExp w₀ (Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀)) =
          quasiExp w₀ (Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀)
  | 0, _, _, a₁, a₀, ha₁ => ⟨a₁, a₀, ha₁, rfl⟩
  | q + 1, u, hu, a₁, a₀, ha₁ => by
    rcases iteratedExpShiftDiff_linear_quasiExp w₀ h (u ∘ Fin.succ) (fun j ↦ hu j.succ) ha₁ with
      ⟨b₁, b₀, hb₁, heq⟩
    refine ⟨(Complex.exp (-w₀ * h) - Complex.exp (-u 0 * h)) * b₁,
      Complex.exp (-w₀ * h) * (b₁ * (h : ℂ) + b₀) - Complex.exp (-u 0 * h) * b₀,
      mul_ne_zero (sub_ne_zero.mpr (hu 0)) hb₁, ?_⟩
    rw [iteratedExpShiftDiff_succ, heq, expShiftDiff_quasiExp, polyShiftDiff_linear]

private lemma factoredConstOp_finCongr {n₁ n₂ : ℕ} (h : n₁ = n₂) (w : Fin n₂ → ℂ) (g : ℝ → ℂ) :
    factoredConstOp (w ∘ finCongr h) g = factoredConstOp w g := by
  subst h
  rfl

private lemma iteratedExpShiftDiff_finCongr {m₁ m₂ : ℕ} (h : m₁ = m₂) (w : Fin m₂ → ℂ)
    (step : ℝ) (g : ℝ → ℂ) :
    iteratedExpShiftDiff (w ∘ finCongr h) step g = iteratedExpShiftDiff w step g := by
  subst h
  rfl

private lemma fin_append_succ_tail {q p : ℕ} (u : Fin (q + 1) → ℂ) (v : Fin p → ℂ) :
    (Fin.append u v ∘ finCongr (Nat.succ_add q p).symm) ∘ Fin.succ =
      Fin.append (u ∘ Fin.succ) v := by
  ext x
  rcases Fin.addCases (m := q) (n := p)
    (motive := fun x ↦ ((Fin.append u v ∘ finCongr (Nat.succ_add q p).symm) ∘ Fin.succ) x =
      Fin.append (u ∘ Fin.succ) v x)
    (fun i ↦ by
      have hlhs : finCongr (Nat.succ_add q p).symm (Fin.castAdd p i).succ =
          Fin.castAdd p i.succ := by
        ext
        simp
      simp [Function.comp_apply, hlhs, Fin.append_left])
    (fun j ↦ by
      have hlhs : finCongr (Nat.succ_add q p).symm (Fin.natAdd q j).succ =
          Fin.natAdd (q + 1) j := by
        ext
        simp [Nat.succ_add]
      simp [Function.comp_apply, hlhs, Fin.append_right])
    x with h
  exact h

private lemma fin_append_nil {p : ℕ} (u : Fin 0 → ℂ) (v : Fin p → ℂ) :
    Fin.append u v = v ∘ finCongr (Nat.zero_add p) := by
  ext i
  have hi : i = Fin.natAdd 0 (finCongr (Nat.zero_add p) i) := by ext; simp
  conv_lhs => rw [hi]
  exact Fin.append_right u v _

private lemma fin_append_succ_zero {q p : ℕ} (u : Fin (q + 1) → ℂ) (v : Fin p → ℂ) :
    (Fin.append u v ∘ finCongr (Nat.succ_add q p).symm) 0 = u 0 := by
  have hzero : finCongr (Nat.succ_add q p).symm 0 = Fin.castAdd p (0 : Fin (q + 1)) := by
    ext; simp
  simp [Function.comp_apply, hzero, Fin.append_left]

private lemma factoredConstOp_append :
    ∀ {q p : ℕ} (u : Fin q → ℂ) (v : Fin p → ℂ) (g : ℝ → ℂ),
      factoredConstOp (Fin.append u v) g = factoredConstOp u (factoredConstOp v g)
  | 0, _, u, v, g => by rw [fin_append_nil, factoredConstOp_finCongr]; rfl
  | _ + 1, p, u, v, g => by
    rw [← factoredConstOp_finCongr (Nat.succ_add _ p).symm (Fin.append u v) g,
      factoredConstOp_succ, fin_append_succ_tail, factoredConstOp_append, fin_append_succ_zero]
    rfl

private lemma iteratedExpShiftDiff_append :
    ∀ {q p : ℕ} (u : Fin q → ℂ) (v : Fin p → ℂ) (h : ℝ) (g : ℝ → ℂ),
      iteratedExpShiftDiff (Fin.append u v) h g =
        iteratedExpShiftDiff u h (iteratedExpShiftDiff v h g)
  | 0, _, u, v, h, g => by rw [fin_append_nil, iteratedExpShiftDiff_finCongr]; rfl
  | _ + 1, p, u, v, h, g => by
    rw [← iteratedExpShiftDiff_finCongr (Nat.succ_add _ p).symm (Fin.append u v) h g,
      iteratedExpShiftDiff_succ, fin_append_succ_tail, iteratedExpShiftDiff_append,
      fin_append_succ_zero]
    rfl

private lemma exp_neg_mul_ne_of_norm_lt_two_pi {w₀ u : ℂ} {h : ℝ} (hne : u ≠ w₀) (hh : 0 < h)
    (hlt : ‖u - w₀‖ * h < 2 * Real.pi) :
    Complex.exp (-w₀ * h) ≠ Complex.exp (-u * h) := by
  intro heq
  rcases Complex.exp_eq_exp_iff_exists_int.mp heq.symm with ⟨m, hm⟩
  have hdiff : -(u - w₀) * (h : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination hm
  have hnorm_lhs_pos : 0 < ‖-(u - w₀) * (h : ℂ)‖ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hh.le]
    exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hh
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, Int.cast_zero, zero_mul] at hdiff
    rw [hdiff, norm_zero] at hnorm_lhs_pos
    exact lt_irrefl 0 hnorm_lhs_pos
  have hm_one : (1 : ℝ) ≤ ‖(m : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hm_ne
  have hnorm_rhs : 2 * Real.pi ≤ ‖(m : ℂ) * (2 * Real.pi * Complex.I)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one,
      show ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg Real.two_pi_pos.le]]
    nlinarith [Real.two_pi_pos]
  have hnorm_eq : ‖u - w₀‖ * h = ‖(m : ℂ) * (2 * Real.pi * Complex.I)‖ := by
    calc ‖u - w₀‖ * h = ‖-(u - w₀) * (h : ℂ)‖ := by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hh.le]
      _ = ‖(m : ℂ) * (2 * Real.pi * Complex.I)‖ := by rw [hdiff]
  linarith [hlt, hnorm_rhs, hnorm_eq]

private lemma exists_perm_append_const {n : ℕ} (w : Fin n → ℂ) (k₀ : Fin n) :
    ∃ (q r : ℕ) (hn : q + (r + 1) = n) (σ : Equiv.Perm (Fin n)) (u : Fin q → ℂ),
      (∀ j : Fin q, u j ≠ w k₀ ∧ ∃ k : Fin n, u j = w k) ∧
      w ∘ σ = Fin.append u (fun _ : Fin (r + 1) ↦ w k₀) ∘ finCongr hn.symm := by
  classical
  let w₀ : ℂ := w k₀
  let q : ℕ := Fintype.card {k : Fin n // w k ≠ w₀}
  let p : ℕ := Fintype.card {k : Fin n // ¬ w k ≠ w₀}
  have hp_pos : 0 < p := Fintype.card_pos_iff.mpr ⟨⟨k₀, not_not.mpr rfl⟩⟩
  let r : ℕ := p - 1
  have hp_eq : p = r + 1 := (Nat.sub_add_cancel hp_pos).symm
  let e_ne : Fin q ≃ {k : Fin n // w k ≠ w₀} := (Fintype.equivFin _).symm
  let e_eq : Fin (r + 1) ≃ {k : Fin n // ¬ w k ≠ w₀} :=
    (finCongr hp_eq.symm).trans (Fintype.equivFin _).symm
  let e_sum : Fin (q + (r + 1)) ≃ Fin n :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr e_ne e_eq).trans (Equiv.sumCompl (fun k ↦ w k ≠ w₀)))
  have hn_eq : q + (r + 1) = n := by simpa using Fintype.card_congr e_sum
  let σ : Equiv.Perm (Fin n) := (finCongr hn_eq.symm).trans e_sum
  let u : Fin q → ℂ := fun j ↦ w (e_ne j).1
  have hw_std : w ∘ e_sum = Fin.append u (fun _ : Fin (r + 1) ↦ w₀) := by
    ext x
    rcases Fin.addCases (m := q) (n := r + 1)
      (motive := fun x ↦ (w ∘ e_sum) x = Fin.append u (fun _ : Fin (r + 1) ↦ w₀) x)
      (fun j ↦ by simp [e_sum, u, Fin.append_left])
      (fun i ↦ by
        have hi : w (e_eq i).1 = w₀ := not_not.mp (e_eq i).2
        simp [e_sum, Fin.append_right, hi])
      x with hx
    exact hx
  refine ⟨q, r, hn_eq, σ, u, fun j ↦ ⟨(e_ne j).2, (e_ne j).1, rfl⟩, ?_⟩
  ext k
  change (w ∘ e_sum) (finCongr hn_eq.symm k) = _
  rw [hw_std]
  rfl

private lemma not_norm_sub_linear_le_Ioi {a₁ a₀ c : ℂ} (ha₁ : a₁ ≠ 0) (a B' : ℝ)
    (h : ∀ s ∈ Ioi a, ‖c - (a₁ * s + a₀)‖ ≤ B') : False := by
  have ha₁_pos : 0 < ‖a₁‖ := norm_pos_iff.mpr ha₁
  let s₀ : ℝ := max (a + 1) ((max B' 0 + ‖c - a₀‖ + 1) / ‖a₁‖)
  have hs₀_mem : s₀ ∈ Ioi a := by
    simp only [mem_Ioi, s₀]
    linarith [le_max_left (a + 1) ((max B' 0 + ‖c - a₀‖ + 1) / ‖a₁‖)]
  have hs₀_pos : 0 < s₀ :=
    lt_of_lt_of_le (div_pos (by positivity) ha₁_pos) (le_max_right _ _)
  have hs₀_mul : max B' 0 + ‖c - a₀‖ + 1 ≤ ‖a₁‖ * s₀ := by
    have hle : (max B' 0 + ‖c - a₀‖ + 1) / ‖a₁‖ ≤ s₀ := le_max_right _ _
    rwa [div_le_iff₀ ha₁_pos, mul_comm] at hle
  have hnorm_ge : ‖a₁‖ * s₀ - ‖c - a₀‖ ≤ ‖c - (a₁ * s₀ + a₀)‖ := by
    have htri : ‖a₁ * (s₀ : ℂ)‖ - ‖c - a₀‖ ≤ ‖(c - a₀) - a₁ * (s₀ : ℂ)‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le (a₁ * (s₀ : ℂ)) (c - a₀)
    have hrew : c - (a₁ * (s₀ : ℂ) + a₀) = (c - a₀) - a₁ * (s₀ : ℂ) := by ring
    rw [hrew]
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₀_pos.le] using htri
  have hle_B' := h s₀ hs₀_mem
  have hB'_le : B' ≤ max B' 0 := le_max_left B' 0
  linarith

/-- **Hyers–Ulam Resonance Instability on Upper Open Rays**: if at least one characteristic
parameter `w k` has zero real part, then for every `a : ℝ` and `ε > 0` there exists a real-analytic
(`ContDiff ℝ ⊤`) function `X : ℝ → ℂ` with `‖factoredConstOp w X s‖ ≤ ε` everywhere on `ℝ` whose
difference `Y - X` from every `n`-times differentiable homogeneous solution of
`factoredConstOp w Y = 0` on `Set.Ioi a` is unbounded on `Set.Ioi a`. -/
theorem exists_contDiff_unbounded_sub_of_exists_re_eq_zero_Ioi {n : ℕ} (w : Fin n → ℂ)
    (hw : ∃ k : Fin n, (w k).re = 0) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ → ℂ, ContDiff ℝ ⊤ X ∧ (∀ s : ℝ, ‖factoredConstOp w X s‖ ≤ ε) ∧
      ∀ Y : ℝ → ℂ, IsTimesDifferentiableOn n Y (Ioi a) →
        (∀ s ∈ Ioi a, factoredConstOp w Y s = 0) →
        ∀ B : ℝ, ∃ s ∈ Ioi a, B < ‖Y s - X s‖ := by
  rcases hw with ⟨k₀, hk₀⟩
  let w₀ : ℂ := w k₀
  have hw₀_norm : ∀ s : ℝ, ‖Complex.exp (-w₀ * s)‖ = 1 := by
    intro s
    rw [Complex.norm_exp, show (-w₀ * (s : ℂ)).re = 0 by simp [w₀, Complex.mul_re, hk₀],
      Real.exp_zero]
  rcases exists_perm_append_const w k₀ with ⟨q, r, hn_eq, σ, u, hu_spec, hw_perm⟩
  let w_std : Fin (q + (r + 1)) → ℂ := Fin.append u (fun _ : Fin (r + 1) ↦ w₀)
  have hprod_ne : (∏ j : Fin q, (u j - w₀)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hu_spec j).1
  have hfact_ne : ((r + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  let C₀ : ℂ := (ε : ℂ) / ((∏ j : Fin q, (u j - w₀)) * ((r + 1).factorial : ℂ))
  have hC₀_ne : C₀ ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne') (mul_ne_zero hprod_ne hfact_ne)
  let P₀ : Polynomial ℂ := Polynomial.C C₀ * Polynomial.X ^ (r + 1)
  let X : ℝ → ℂ := quasiExp w₀ P₀
  have hX_smooth : ContDiff ℝ ⊤ X := contDiff_quasiExp w₀ P₀
  have hX_op_std : factoredConstOp w_std X = fun s : ℝ ↦ (ε : ℂ) * Complex.exp (-w₀ * s) := by
    rw [show w_std = Fin.append u (fun _ : Fin (r + 1) ↦ w₀) from rfl,
      factoredConstOp_append, factoredConstOp_const_quasiExp]
    have hderiv_P₀ : Polynomial.derivative^[r + 1] P₀ =
        Polynomial.C (C₀ * ((r + 1).factorial : ℂ)) := by
      simp only [P₀, Polynomial.iterate_derivative_C_mul,
        Polynomial.iterate_derivative_X_pow_eq_C_mul, Nat.sub_self, pow_zero, mul_one,
        Nat.descFactorial_self, Polynomial.C_mul]
    rw [hderiv_P₀, factoredConstOp_quasiExp_C]
    have hcancel : (∏ j : Fin q, (u j - w₀)) * (C₀ * ((r + 1).factorial : ℂ)) = (ε : ℂ) := by
      simp only [C₀]
      field_simp [hprod_ne, hfact_ne]
    rw [hcancel]
    ext s
    simp [quasiExp]
  have hX_bound : ∀ s : ℝ, ‖factoredConstOp w X s‖ ≤ ε := by
    intro s
    have hperm := factoredConstOp_comp_equiv w σ isOpen_univ
      (IsTimesDifferentiableOn.of_contDiffOn_top isOpen_univ hX_smooth.contDiffOn) (mem_univ s)
    rw [← hperm, hw_perm, factoredConstOp_finCongr, hX_op_std]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, hw₀_norm s, mul_one, le_rfl]
  refine ⟨X, hX_smooth, hX_bound, fun Y hY_diff hY_ker B ↦ ?_⟩
  by_contra! hB
  let h : ℝ := Real.pi / (1 + ∑ k : Fin n, ‖w k - w₀‖)
  have hsum_nonneg : 0 ≤ ∑ k : Fin n, ‖w k - w₀‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hh_pos : 0 < h := div_pos Real.pi_pos (by linarith)
  have hu_exp : ∀ j : Fin q, Complex.exp (-w₀ * h) ≠ Complex.exp (-u j * h) := by
    intro j
    rcases (hu_spec j).2 with ⟨kj, hkj⟩
    apply exp_neg_mul_ne_of_norm_lt_two_pi (hu_spec j).1 hh_pos
    have hle_sum : ‖u j - w₀‖ ≤ ∑ k : Fin n, ‖w k - w₀‖ := by
      rw [hkj]
      exact Finset.single_le_sum (f := fun k : Fin n ↦ ‖w k - w₀‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ kj)
    have hlt_pi : ‖u j - w₀‖ * h < Real.pi := by
      simp only [h]
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  have hP₀_deg : IsExactDeg (r + 1) P₀ := by
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · simp [P₀, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk.ne']
    · simpa [P₀, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hC₀_ne
  rcases iteratedExpShiftDiff_const_quasiExp w₀ hh_pos.ne' r hP₀_deg with ⟨P₁, hP₁_deg, hP₁_eq⟩
  have hP₁_lin : P₁ = Polynomial.C (P₁.coeff 1) * Polynomial.X + Polynomial.C (P₁.coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · simp [hP₁_deg.1 (k + 2) (by omega)]
  rcases iteratedExpShiftDiff_linear_quasiExp w₀ h u hu_exp hP₁_deg.2 with
    ⟨a₁, a₀, ha₁_ne, hX_shift⟩
  have hcast_std : w_std ∘ Fin.castSucc = Fin.append u (fun _ : Fin r ↦ w₀) := by
    ext x
    rcases Fin.addCases (m := q) (n := r)
      (motive := fun x ↦ (w_std ∘ Fin.castSucc) x = Fin.append u (fun _ : Fin r ↦ w₀) x)
      (fun j ↦ by
        have hj : (Fin.castAdd r j).castSucc = Fin.castAdd (r + 1) j := by ext; simp
        simp [Function.comp_apply, hj, w_std, Fin.append_left])
      (fun i ↦ by
        have hi : (Fin.natAdd q i).castSucc = Fin.natAdd q i.castSucc := by ext; simp
        simp [Function.comp_apply, hi, w_std, Fin.append_right])
      x with hx
    exact hx
  have hlast_std : w_std (Fin.last (q + r)) = w₀ := by
    have hl : Fin.last (q + r) = Fin.natAdd q (Fin.last r) := by ext; simp
    rw [hl]
    exact Fin.append_right u (fun _ : Fin (r + 1) ↦ w₀) (Fin.last r)
  have hX_eval : ∀ s : ℝ, iteratedExpShiftDiff (w_std ∘ Fin.castSucc) h X s =
      (a₁ * s + a₀) * Complex.exp (-w₀ * s) := by
    intro s
    change iteratedExpShiftDiff (w_std ∘ Fin.castSucc) h (quasiExp w₀ P₀) s = _
    rw [hcast_std, iteratedExpShiftDiff_append, hP₁_eq, hP₁_lin, hX_shift]
    simp only [quasiExp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  have hY_std_ker : ∀ s ∈ Ioi a, factoredConstOp w_std Y s = 0 := by
    intro s hs
    have hperm := factoredConstOp_comp_equiv w σ isOpen_Ioi hY_diff hs
    rw [hw_perm, factoredConstOp_finCongr] at hperm
    rw [hperm, hY_ker s hs]
  have hY_std_diff : IsTimesDifferentiableOn ((q + r) + 1) Y (Ioi a) := by
    simpa [Nat.add_assoc, hn_eq] using hY_diff
  rcases exists_iteratedExpShiftDiff_eq_mul_exp_of_factoredConstOp_eq_zero_Ioi (m := q + r)
    w_std hh_pos.le hY_std_diff hY_std_ker with ⟨c, hc⟩
  rcases exists_norm_iteratedExpShiftDiff_le_of_Ioi (w_std ∘ Fin.castSucc) hh_pos.le
    (g := Y - X) hB with ⟨B', hB'⟩
  refine not_norm_sub_linear_le_Ioi (a₀ := a₀) (c := c) ha₁_ne a B' fun s hs ↦ ?_
  have hsub := hB' s hs
  rw [iteratedExpShiftDiff_sub, hc s hs, smul_eq_mul, hlast_std, mul_comm (Complex.exp (-w₀ * s)) c,
    hX_eval s, ← sub_mul, norm_mul, hw₀_norm s, mul_one] at hsub
  exact hsub

/-- **Hyers–Ulam Resonance Instability on Lower Open Rays**: mirror of
`PaperLib.ODE.exists_contDiff_unbounded_sub_of_exists_re_eq_zero_Ioi` on `Set.Iio b`, deduced by
reflection `s ↦ -s` from `Set.Ioi (-b)` applied to `-w`. -/
theorem exists_contDiff_unbounded_sub_of_exists_re_eq_zero_Iio {n : ℕ} (w : Fin n → ℂ)
    (hw : ∃ k : Fin n, (w k).re = 0) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ → ℂ, ContDiff ℝ ⊤ X ∧ (∀ s : ℝ, ‖factoredConstOp w X s‖ ≤ ε) ∧
      ∀ Y : ℝ → ℂ, IsTimesDifferentiableOn n Y (Iio b) →
        (∀ s ∈ Iio b, factoredConstOp w Y s = 0) →
        ∀ B : ℝ, ∃ s ∈ Iio b, B < ‖Y s - X s‖ := by
  rcases hw with ⟨k₀, hk₀⟩
  have hnw : ∃ k : Fin n, ((-w) k).re = 0 := ⟨k₀, by simp [hk₀]⟩
  rcases exists_contDiff_unbounded_sub_of_exists_re_eq_zero_Ioi (-w) hnw (-b) hε with
    ⟨X₀, hX₀_smooth, hX₀_bound, hX₀_unb⟩
  refine ⟨fun s ↦ X₀ (-s), hX₀_smooth.comp contDiff_neg, fun s ↦ ?_, fun Y hY_diff hY_ker B ↦ ?_⟩
  · have hrefl := factoredConstOp_comp_neg w isOpen_univ
      (IsTimesDifferentiableOn.of_contDiffOn_top isOpen_univ hX₀_smooth.contDiffOn) (mem_univ (-s))
    rw [hrefl, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact hX₀_bound (-s)
  · have hmaps : Set.MapsTo (fun u : ℝ ↦ -u) (Ioi (-b)) (Iio b) := fun u hu ↦ by
      simp only [mem_Ioi, mem_Iio] at hu ⊢
      linarith
    have hY₀_diff : IsTimesDifferentiableOn n (fun u ↦ Y (-u)) (Ioi (-b)) :=
      hY_diff.comp_of_contDiffOn_top isOpen_Ioi isOpen_Iio hmaps contDiff_neg.contDiffOn
    have hY₀_ker : ∀ u ∈ Ioi (-b), factoredConstOp (-w) (fun t ↦ Y (-t)) u = 0 := by
      intro u hu
      have hnu : -u ∈ Iio b := hmaps hu
      rw [factoredConstOp_comp_neg (-w) isOpen_Iio hY_diff hnu, neg_neg, hY_ker (-u) hnu, smul_zero]
    rcases hX₀_unb (fun u ↦ Y (-u)) hY₀_diff hY₀_ker B with ⟨u, hu, hBu⟩
    refine ⟨-u, hmaps hu, by simpa using hBu⟩

/-- Failure of Hyers–Ulam stability on `Set.Ioi a` for `factoredConstOp w y = 0` over `ℂ` whenever
at least one characteristic parameter `w k` has zero real part. -/
theorem not_isFactoredConstHyersUlamStableOn_of_exists_re_eq_zero_Ioi {n : ℕ} (w : Fin n → ℂ)
    (hw : ∃ k : Fin n, (w k).re = 0) (a : ℝ) :
    ¬ IsFactoredConstHyersUlamStableOn ℂ w (Ioi a) := by
  rintro ⟨K, hK⟩
  obtain ⟨X, hX_smooth, hX_bound, hX_unb⟩ :=
    exists_contDiff_unbounded_sub_of_exists_re_eq_zero_Ioi w hw a zero_lt_one
  obtain ⟨Y, hY_diff, hY_ker, hY_est⟩ := hK.2 1 zero_lt_one X
    (IsTimesDifferentiableOn.of_contDiffOn_top isOpen_Ioi hX_smooth.contDiffOn)
    (fun s _ ↦ hX_bound s)
  obtain ⟨s, hs, hlt⟩ := hX_unb Y hY_diff hY_ker (K * 1)
  exact not_lt_of_ge (hY_est s hs) hlt

/-- Failure of Hyers–Ulam stability on `Set.Iio b` for `factoredConstOp w y = 0` over `ℂ` whenever
at least one characteristic parameter `w k` has zero real part. -/
theorem not_isFactoredConstHyersUlamStableOn_of_exists_re_eq_zero_Iio {n : ℕ} (w : Fin n → ℂ)
    (hw : ∃ k : Fin n, (w k).re = 0) (b : ℝ) :
    ¬ IsFactoredConstHyersUlamStableOn ℂ w (Iio b) := by
  rintro ⟨K, hK⟩
  obtain ⟨X, hX_smooth, hX_bound, hX_unb⟩ :=
    exists_contDiff_unbounded_sub_of_exists_re_eq_zero_Iio w hw b zero_lt_one
  obtain ⟨Y, hY_diff, hY_ker, hY_est⟩ := hK.2 1 zero_lt_one X
    (IsTimesDifferentiableOn.of_contDiffOn_top isOpen_Iio hX_smooth.contDiffOn)
    (fun s _ ↦ hX_bound s)
  obtain ⟨s, hs, hlt⟩ := hX_unb Y hY_diff hY_ker (K * 1)
  exact not_lt_of_ge (hY_est s hs) hlt

end ResonanceInstability

end PaperLib.ODE
