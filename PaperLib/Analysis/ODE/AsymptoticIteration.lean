module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Iteration Method for Second-Order Linear Differential Equations

This module develops the general theory of the **Asymptotic Iteration Method (AIM)**
(Ciftci--Hall--Saad, 2003) for homogeneous second-order linear differential equations
$$f''(y) = k_0(y) f'(y) + s_0(y) f(y)$$
and the radial Schrödinger gauge/coordinate reduction
$$\left[-\frac{1}{2}\frac{d^2}{dr^2} + V(r)\right]\psi(r) = E \psi(r)$$
under a coordinate change $y = y(r)$ and wavefunction factorization $\psi(r) = g(y(r)) f(y(r))$.

## Main declarations

* `ODE.aimPair`, `ODE.aimK`, `ODE.aimS`, `ODE.aimDelta`: recursive AIM coefficient sequences
  $(k_n, s_n)$ and termination determinant $\Delta_n = k_n s_{n-1} - k_{n-1} s_n$, together with
  unfolding, base-case, step, germ-invariance, and smoothness-propagation theorems.
* `ODE.aim_iteratedDeriv_succ_succ`: exact differentiation theorem showing that every $C^{n+2}$
  solution of $f'' = k_0 f' + s_0 f$ satisfies $f^{(n+2)} = k_n f' + s_n f$.
* `ODE.aimDelta_eq_riccati_residual`, `ODE.aim_termination_riccati`,
  `ODE.aim_exp_neg_integral_sol`, `ODE.aim_termination_exp_neg_integral_sol`,
  `ODE.aimDelta_eq_zero_of_iteratedDeriv_eq_zero`: exact Riccati identity for $\eta_n = s_n / k_n$,
  exact exponential-integral solution $f(y) = \exp\bigl(-\int_{y_0}^y \eta(t)\,dt\bigr)$ under the
  termination condition $\Delta_{n+1} = 0$, and termination vanishing for polynomial solutions.
* `ODE.radialSchrodingerK0`, `ODE.radialSchrodingerS0`,
  `ODE.radialSchrodinger_iff_aim_of_coord_gauge`: exact equivalence between the radial
  Schrödinger equation $-\tfrac{1}{2}\psi'' + V\psi = E\psi$ and the AIM canonical form
  $f'' = k_0 f' + s_0 f$ under $y = y(r)$ and $\psi(r) = g(y(r)) f(y(r))$.
* `ODE.aim_constantCoeff_witness`, `ODE.aim_hermite_termination_witness`: concrete
  non-vacuity witnesses for AIM recursion and exact termination.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology ContDiff

namespace ODE

/-! ### 1. AIM Recursive Coefficient Sequences and Termination Determinant -/

section AimSequences

/-- The AIM recursive coefficient pair `(k_n, s_n)` generated from `(k₀, s₀)` via
`k_{n+1} = k_n' + s_n + k₀ * k_n` and `s_{n+1} = s_n' + s₀ * k_n`. -/
def aimPair (k₀ s₀ : ℝ → ℝ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (k₀, s₀)
  | n + 1 =>
    let p := aimPair k₀ s₀ n
    (fun y ↦ deriv p.1 y + p.2 y + k₀ y * p.1 y,
     fun y ↦ deriv p.2 y + s₀ y * p.1 y)

/-- The `n`-th AIM sequence `k_n(y)` generated from `(k₀, s₀)`. -/
def aimK (k₀ s₀ : ℝ → ℝ) (n : ℕ) : ℝ → ℝ := (aimPair k₀ s₀ n).1

/-- The `n`-th AIM sequence `s_n(y)` generated from `(k₀, s₀)`. -/
def aimS (k₀ s₀ : ℝ → ℝ) (n : ℕ) : ℝ → ℝ := (aimPair k₀ s₀ n).2

/-- The `n`-th AIM termination determinant
`Δ_n(y) = k_n(y) s_{n-1}(y) - k_{n-1}(y) s_n(y)` for `n ≥ 1` (and `0` at `n = 0`). -/
def aimDelta (k₀ s₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 => fun y ↦ aimK k₀ s₀ (n + 1) y * aimS k₀ s₀ n y - aimK k₀ s₀ n y * aimS k₀ s₀ (n + 1) y

/-- Definitional unfolding of `ODE.aimK`. -/
theorem aimK_def (k₀ s₀ : ℝ → ℝ) (n : ℕ) : aimK k₀ s₀ n = (aimPair k₀ s₀ n).1 := rfl

/-- Definitional unfolding of `ODE.aimS`. -/
theorem aimS_def (k₀ s₀ : ℝ → ℝ) (n : ℕ) : aimS k₀ s₀ n = (aimPair k₀ s₀ n).2 := rfl

/-- Definitional unfolding of `ODE.aimDelta` at `n + 1`. -/
theorem aimDelta_succ_def (k₀ s₀ : ℝ → ℝ) (n : ℕ) :
    aimDelta k₀ s₀ (n + 1) =
      fun y ↦ aimK k₀ s₀ (n + 1) y * aimS k₀ s₀ n y - aimK k₀ s₀ n y * aimS k₀ s₀ (n + 1) y := rfl

@[simp, grind =]
theorem aimPair_zero (k₀ s₀ : ℝ → ℝ) : aimPair k₀ s₀ 0 = (k₀, s₀) := rfl

@[simp, grind =]
theorem aimK_zero (k₀ s₀ : ℝ → ℝ) : aimK k₀ s₀ 0 = k₀ := rfl

@[simp, grind =]
theorem aimS_zero (k₀ s₀ : ℝ → ℝ) : aimS k₀ s₀ 0 = s₀ := rfl

@[simp, grind =]
theorem aimK_succ (k₀ s₀ : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    aimK k₀ s₀ (n + 1) y = deriv (aimK k₀ s₀ n) y + aimS k₀ s₀ n y + k₀ y * aimK k₀ s₀ n y := rfl

@[simp, grind =]
theorem aimS_succ (k₀ s₀ : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    aimS k₀ s₀ (n + 1) y = deriv (aimS k₀ s₀ n) y + s₀ y * aimK k₀ s₀ n y := rfl

@[simp, grind =]
theorem aimDelta_zero (k₀ s₀ : ℝ → ℝ) (y : ℝ) : aimDelta k₀ s₀ 0 y = 0 := rfl

@[simp, grind =]
theorem aimDelta_succ (k₀ s₀ : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    aimDelta k₀ s₀ (n + 1) y =
      aimK k₀ s₀ (n + 1) y * aimS k₀ s₀ n y - aimK k₀ s₀ n y * aimS k₀ s₀ (n + 1) y := rfl

/-- Matrix-recurrence form of the AIM step:
`k_{n+1} = (d/dy + k₀) k_n + s_n` and `s_{n+1} = s₀ k_n + (d/dy) s_n`. -/
theorem aimPair_succ_eq (k₀ s₀ : ℝ → ℝ) (n : ℕ) :
    aimPair k₀ s₀ (n + 1) =
      (fun y ↦ deriv (aimK k₀ s₀ n) y + k₀ y * aimK k₀ s₀ n y + aimS k₀ s₀ n y,
       fun y ↦ s₀ y * aimK k₀ s₀ n y + deriv (aimS k₀ s₀ n) y) := by
  ext y <;> simp [aimPair, aimK, aimS] <;> ring

/-- Local germ invariance of `(aimK, aimS)` under `=ᶠ[𝓝 y]`. -/
theorem aimPair_eventuallyEq {k₀ s₀ k₁ s₁ : ℝ → ℝ} {y : ℝ}
    (hk : k₀ =ᶠ[𝓝 y] k₁) (hs : s₀ =ᶠ[𝓝 y] s₁) :
    ∀ n : ℕ, aimK k₀ s₀ n =ᶠ[𝓝 y] aimK k₁ s₁ n ∧ aimS k₀ s₀ n =ᶠ[𝓝 y] aimS k₁ s₁ n
  | 0 => ⟨hk, hs⟩
  | n + 1 => by
    obtain ⟨ihk, ihs⟩ := aimPair_eventuallyEq hk hs n
    refine ⟨?_, ?_⟩
    · filter_upwards [ihk.deriv, ihs, hk, ihk] with t h1 h2 h3 h4
      simp only [aimK_succ, h1, h2, h3, h4]
    · filter_upwards [ihs.deriv, hs, ihk] with t h1 h2 h3
      simp only [aimS_succ, h1, h2, h3]

/-- Local germ invariance of `aimDelta` under `=ᶠ[𝓝 y]`. -/
theorem aimDelta_eventuallyEq {k₀ s₀ k₁ s₁ : ℝ → ℝ} {y : ℝ}
    (hk : k₀ =ᶠ[𝓝 y] k₁) (hs : s₀ =ᶠ[𝓝 y] s₁) :
    ∀ n : ℕ, aimDelta k₀ s₀ n =ᶠ[𝓝 y] aimDelta k₁ s₁ n
  | 0 => Filter.EventuallyEq.rfl
  | n + 1 => by
    obtain ⟨hk0, hs0⟩ := aimPair_eventuallyEq hk hs n
    obtain ⟨hk1, hs1⟩ := aimPair_eventuallyEq hk hs (n + 1)
    filter_upwards [hk0, hs0, hk1, hs1] with t h1 h2 h3 h4
    simp only [aimDelta_succ, h1, h2, h3, h4]

/-- Smoothness propagation for AIM sequences: if `k₀, s₀` are `C^m` on an open set `U`, then
`aimK k₀ s₀ n` and `aimS k₀ s₀ n` are `C^{m - n}` on `U` for `n ≤ m`. -/
theorem contDiffOn_aimK_aimS {k₀ s₀ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {m : ℕ}
    (hk₀ : ContDiffOn ℝ m k₀ U) (hs₀ : ContDiffOn ℝ m s₀ U) :
    ∀ {n : ℕ}, n ≤ m →
      ContDiffOn ℝ (m - n : ℕ) (aimK k₀ s₀ n) U ∧ ContDiffOn ℝ (m - n : ℕ) (aimS k₀ s₀ n) U
  | 0, _ => by simpa using ⟨hk₀, hs₀⟩
  | n + 1, hn => by
    have hn' : n ≤ m := Nat.le_of_succ_le hn
    obtain ⟨ihk, ihs⟩ := contDiffOn_aimK_aimS hU hk₀ hs₀ hn'
    have hsplit : ((m - n : ℕ) : WithTop ℕ∞) = ((m - (n + 1) : ℕ) : WithTop ℕ∞) + 1 := by
      exact_mod_cast (show m - n = m - (n + 1) + 1 by omega)
    have hle : ((m - (n + 1) : ℕ) : WithTop ℕ∞) ≤ ((m : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (show m - (n + 1) ≤ m by omega)
    have hle' : ((m - (n + 1) : ℕ) : WithTop ℕ∞) ≤ ((m - n : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (show m - (n + 1) ≤ m - n by omega)
    have hdk : ContDiffOn ℝ (m - (n + 1) : ℕ) (deriv (aimK k₀ s₀ n)) U := by
      rw [hsplit] at ihk; exact ihk.deriv_of_isOpen hU (by norm_cast)
    have hds : ContDiffOn ℝ (m - (n + 1) : ℕ) (deriv (aimS k₀ s₀ n)) U := by
      rw [hsplit] at ihs; exact ihs.deriv_of_isOpen hU (by norm_cast)
    refine ⟨?_, ?_⟩
    · exact (hdk.add (ihs.of_le hle')).add ((hk₀.of_le hle).mul (ihk.of_le hle'))
    · exact hds.add ((hs₀.of_le hle).mul (ihk.of_le hle'))

/-- Differentiability of `aimK` and `aimS` on an open set `U` when `k₀, s₀` are `C^{n+1}`. -/
theorem differentiableOn_aimK_aimS {k₀ s₀ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {n : ℕ}
    (hk₀ : ContDiffOn ℝ (n + 1) k₀ U) (hs₀ : ContDiffOn ℝ (n + 1) s₀ U) :
    DifferentiableOn ℝ (aimK k₀ s₀ n) U ∧ DifferentiableOn ℝ (aimS k₀ s₀ n) U := by
  obtain ⟨hk, hs⟩ := contDiffOn_aimK_aimS hU hk₀ hs₀ (Nat.le_succ n)
  have h1 : ((n + 1 - n : ℕ) : WithTop ℕ∞) = 1 := by
    have : n + 1 - n = 1 := by omega
    simp [this]
  rw [h1] at hk hs
  exact ⟨hk.differentiableOn one_ne_zero, hs.differentiableOn one_ne_zero⟩

end AimSequences

/-! ### 2. Fundamental Iterated-Derivative Identity and Termination Theorem -/

section AimMainTheorem

/-- **AIM Iterated Derivative Identity**: if `k₀, s₀` are `C^n` on an open set `U`, `f` is
`C^{n+2}` on `U`, and `f''(y) = k₀(y) f'(y) + s₀(y) f(y)` for all `y ∈ U`, then
`f^{(n+2)}(y) = k_n(y) f'(y) + s_n(y) f(y)` for all `y ∈ U`. -/
theorem aim_iteratedDeriv_succ_succ {k₀ s₀ f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (heq : ∀ y ∈ U, iteratedDeriv 2 f y = k₀ y * deriv f y + s₀ y * f y) :
    ∀ n : ℕ, ContDiffOn ℝ n k₀ U → ContDiffOn ℝ n s₀ U → ContDiffOn ℝ (n + 2) f U →
      ∀ y ∈ U, iteratedDeriv (n + 2) f y = aimK k₀ s₀ n y * deriv f y + aimS k₀ s₀ n y * f y
  | 0, _, _, _, y, hy => by simpa [aimK_zero, aimS_zero] using heq y hy
  | n + 1, hk₀, hs₀, hf, y, hy => by
    have hle_n : ((n : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.le_succ n
    have hle_f : ((n + 2 : ℕ) : WithTop ℕ∞) ≤ ((n + 3 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.le_succ (n + 2)
    have ih : ∀ t ∈ U, iteratedDeriv (n + 2) f t =
        aimK k₀ s₀ n t * deriv f t + aimS k₀ s₀ n t * f t :=
      aim_iteratedDeriv_succ_succ hU heq n (hk₀.of_le hle_n) (hs₀.of_le hle_n) (hf.of_le hle_f)
    have hU_nhds : U ∈ 𝓝 y := hU.mem_nhds hy
    have h_ev : iteratedDeriv (n + 2) f =ᶠ[𝓝 y]
        fun t ↦ aimK k₀ s₀ n t * deriv f t + aimS k₀ s₀ n t * f t :=
      Filter.eventually_of_mem hU_nhds ih
    have hdiff_ks := differentiableOn_aimK_aimS hU hk₀ hs₀
    have hdk : HasDerivAt (aimK k₀ s₀ n) (deriv (aimK k₀ s₀ n) y) y :=
      ((hdiff_ks.1 y hy).differentiableAt hU_nhds).hasDerivAt
    have hds : HasDerivAt (aimS k₀ s₀ n) (deriv (aimS k₀ s₀ n) y) y :=
      ((hdiff_ks.2 y hy).differentiableAt hU_nhds).hasDerivAt
    have hf1 : ContDiffOn ℝ 1 f U :=
      hf.of_le (by exact_mod_cast (show 1 ≤ n + 3 by omega))
    have hf2 : ContDiffOn ℝ 2 f U :=
      hf.of_le (by exact_mod_cast (show 2 ≤ n + 3 by omega))
    have hdf : HasDerivAt f (deriv f y) y :=
      (((hf1.differentiableOn one_ne_zero) y hy).differentiableAt hU_nhds).hasDerivAt
    have hddf : HasDerivAt (deriv f) (iteratedDeriv 2 f y) y := by
      have hd1 : ContDiffOn ℝ 1 (deriv f) U := by
        have h21 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by norm_num
        rw [h21] at hf2
        exact hf2.deriv_of_isOpen hU (by norm_num)
      have hd : HasDerivAt (deriv f) (deriv (deriv f) y) y :=
        (((hd1.differentiableOn one_ne_zero) y hy).differentiableAt hU_nhds).hasDerivAt
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd
    have hprod : HasDerivAt (fun t ↦ aimK k₀ s₀ n t * deriv f t + aimS k₀ s₀ n t * f t)
        ((deriv (aimK k₀ s₀ n) y * deriv f y + aimK k₀ s₀ n y * iteratedDeriv 2 f y) +
          (deriv (aimS k₀ s₀ n) y * f y + aimS k₀ s₀ n y * deriv f y)) y :=
      (hdk.mul hddf).add (hds.mul hdf)
    rw [iteratedDeriv_succ, h_ev.deriv_eq, hprod.deriv, heq y hy, aimK_succ, aimS_succ]
    ring

/-- **AIM Termination Riccati Residual Identity**: when `k_n` and `s_n` are differentiable at `y`
with `k_n(y) ≠ 0`, the derivative of the AIM ratio `η_n(y) = s_n(y) / k_n(y)` satisfies
`η_n'(y) = η_n(y)^2 + k₀(y) η_n(y) - s₀(y) - Δ_{n+1}(y) / k_n(y)^2`. -/
theorem aimDelta_eq_riccati_residual {k₀ s₀ : ℝ → ℝ} {n : ℕ} {y : ℝ}
    (hk : DifferentiableAt ℝ (aimK k₀ s₀ n) y) (hs : DifferentiableAt ℝ (aimS k₀ s₀ n) y)
    (hne : aimK k₀ s₀ n y ≠ 0) :
    deriv (fun t ↦ aimS k₀ s₀ n t / aimK k₀ s₀ n t) y =
      (aimS k₀ s₀ n y / aimK k₀ s₀ n y) ^ 2 +
        k₀ y * (aimS k₀ s₀ n y / aimK k₀ s₀ n y) - s₀ y -
        aimDelta k₀ s₀ (n + 1) y / (aimK k₀ s₀ n y) ^ 2 := by
  have hd : HasDerivAt (fun t ↦ aimS k₀ s₀ n t / aimK k₀ s₀ n t)
      ((deriv (aimS k₀ s₀ n) y * aimK k₀ s₀ n y - aimS k₀ s₀ n y * deriv (aimK k₀ s₀ n) y) /
        (aimK k₀ s₀ n y) ^ 2) y :=
    hs.hasDerivAt.div hk.hasDerivAt hne
  rw [hd.deriv, aimDelta_succ, aimK_succ, aimS_succ]
  field_simp [hne]
  ring

/-- **Exact AIM Riccati Equation under Termination**: if `Δ_{n+1}(y) = 0` and `k_n(y) ≠ 0`, then
`η_n(y) = s_n(y) / k_n(y)` satisfies the Riccati equation
`η_n'(y) = η_n(y)^2 + k₀(y) η_n(y) - s₀(y)`. -/
theorem aim_termination_riccati {k₀ s₀ : ℝ → ℝ} {n : ℕ} {y : ℝ}
    (hk : DifferentiableAt ℝ (aimK k₀ s₀ n) y) (hs : DifferentiableAt ℝ (aimS k₀ s₀ n) y)
    (hne : aimK k₀ s₀ n y ≠ 0) (hΔ : aimDelta k₀ s₀ (n + 1) y = 0) :
    deriv (fun t ↦ aimS k₀ s₀ n t / aimK k₀ s₀ n t) y =
      (aimS k₀ s₀ n y / aimK k₀ s₀ n y) ^ 2 +
        k₀ y * (aimS k₀ s₀ n y / aimK k₀ s₀ n y) - s₀ y := by
  rw [aimDelta_eq_riccati_residual hk hs hne, hΔ, zero_div, sub_zero]

/-- **AIM Wavefunction Solution from Riccati Limit**: if `η` is differentiable on a convex open
set `I` containing `y₀` and satisfies the Riccati equation
`η'(y) = η(y)^2 + k₀(y) η(y) - s₀(y)` on `I`, then
`f(y) = exp(- ∫ t in y₀..y, η t)` solves the AIM equation `f''(y) = k₀(y) f'(y) + s₀(y) f(y)`
at every `y ∈ I`. -/
theorem aim_exp_neg_integral_sol {k₀ s₀ η : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hI_conv : Convex ℝ I) {y₀ : ℝ} (hy₀ : y₀ ∈ I)
    (hη_diff : ∀ y ∈ I, DifferentiableAt ℝ η y)
    (hric : ∀ y ∈ I, deriv η y = η y ^ 2 + k₀ y * η y - s₀ y) :
    let f : ℝ → ℝ := fun y ↦ Real.exp (- ∫ t in y₀..y, η t)
    ∀ y ∈ I,
      HasDerivAt f (-η y * f y) y ∧
      HasDerivAt (deriv f) (k₀ y * deriv f y + s₀ y * f y) y ∧
      iteratedDeriv 2 f y = k₀ y * deriv f y + s₀ y * f y := by
  intro f
  have hη_cont : ContinuousOn η I := fun z hz ↦ (hη_diff z hz).continuousAt.continuousWithinAt
  have hderiv_f : ∀ z ∈ I, HasDerivAt f (-η z * f z) z := fun z hz ↦ by
    have hint_at : IntervalIntegrable η volume y₀ z :=
      (hη_cont.mono (hI_conv.ordConnected.uIcc_subset hy₀ hz)).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter η (𝓝 z) volume :=
      hη_cont.stronglyMeasurableAtFilter hI z hz
    have hint : HasDerivAt (fun x ↦ ∫ t in y₀..x, η t) (η z) z :=
      integral_hasDerivAt_right hint_at hsm (hη_cont.continuousAt (hI.mem_nhds hz))
    have hexp : HasDerivAt (fun x ↦ Real.exp (- ∫ t in y₀..x, η t))
        (Real.exp (- ∫ t in y₀..z, η t) * (-η z)) z := hint.neg.exp
    simpa [f, mul_comm] using hexp
  intro y hy
  have hf_y : HasDerivAt f (-η y * f y) y := hderiv_f y hy
  have h_ev : deriv f =ᶠ[𝓝 y] fun z ↦ -η z * f z := by
    filter_upwards [hI.mem_nhds hy] with z hz
    exact (hderiv_f z hz).deriv
  have hprod : HasDerivAt (fun z ↦ -η z * f z)
      (-deriv η y * f y + (-η y) * (-η y * f y)) y :=
    ((hη_diff y hy).hasDerivAt.neg).mul hf_y
  have hdd_val : -deriv η y * f y + (-η y) * (-η y * f y) = k₀ y * deriv f y + s₀ y * f y := by
    rw [hric y hy, hf_y.deriv]; ring
  have hdd : HasDerivAt (deriv f) (k₀ y * deriv f y + s₀ y * f y) y :=
    (hprod.congr_of_eventuallyEq h_ev).congr_deriv hdd_val
  refine ⟨hf_y, hdd, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hdd.deriv]

/-- **AIM Exact Termination Wavefunction Theorem**: if `k₀, s₀` are `C^{n+1}` on a convex open
set `I` containing `y₀`, `k_n(y) ≠ 0` on `I`, and the termination determinant vanishes
(`Δ_{n+1}(y) = 0` on `I`), then `f(y) = exp(- ∫ t in y₀..y, s_n(t) / k_n(t))` is an exact
solution of `f''(y) = k₀(y) f'(y) + s₀(y) f(y)` on `I`. -/
theorem aim_termination_exp_neg_integral_sol {k₀ s₀ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hI_conv : Convex ℝ I) {y₀ : ℝ} (hy₀ : y₀ ∈ I) {n : ℕ}
    (hk₀ : ContDiffOn ℝ (n + 1) k₀ I) (hs₀ : ContDiffOn ℝ (n + 1) s₀ I)
    (hne : ∀ y ∈ I, aimK k₀ s₀ n y ≠ 0)
    (hΔ : ∀ y ∈ I, aimDelta k₀ s₀ (n + 1) y = 0) :
    let η : ℝ → ℝ := fun t ↦ aimS k₀ s₀ n t / aimK k₀ s₀ n t
    let f : ℝ → ℝ := fun y ↦ Real.exp (- ∫ t in y₀..y, η t)
    ∀ y ∈ I,
      HasDerivAt f (-η y * f y) y ∧
      HasDerivAt (deriv f) (k₀ y * deriv f y + s₀ y * f y) y ∧
      iteratedDeriv 2 f y = k₀ y * deriv f y + s₀ y * f y := by
  obtain ⟨hdk, hds⟩ := differentiableOn_aimK_aimS hI hk₀ hs₀
  refine aim_exp_neg_integral_sol hI hI_conv hy₀ ?_ ?_
  · intro y hy
    exact ((hds y hy).differentiableAt (hI.mem_nhds hy)).div
      ((hdk y hy).differentiableAt (hI.mem_nhds hy)) (hne y hy)
  · intro y hy
    exact aim_termination_riccati
      ((hdk y hy).differentiableAt (hI.mem_nhds hy))
      ((hds y hy).differentiableAt (hI.mem_nhds hy)) (hne y hy) (hΔ y hy)

/-- **AIM Polynomial-Termination Criterion**: if `k₀, s₀` are `C^{n+1}` on an open set `U`, `f` is
`C^{n+3}` on `U` and satisfies `f'' = k₀ f' + s₀ f` on `U`, and at a point `y ∈ U` both
`f^{(n+2)}(y) = 0` and `f^{(n+3)}(y) = 0` while `f(y) ≠ 0` or `f'(y) ≠ 0`, then
`Δ_{n+1}(y) = 0`. -/
theorem aimDelta_eq_zero_of_iteratedDeriv_eq_zero {k₀ s₀ f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {n : ℕ} (hk₀ : ContDiffOn ℝ (n + 1) k₀ U) (hs₀ : ContDiffOn ℝ (n + 1) s₀ U)
    (hf : ContDiffOn ℝ (n + 3) f U)
    (heq : ∀ y ∈ U, iteratedDeriv 2 f y = k₀ y * deriv f y + s₀ y * f y)
    {y : ℝ} (hy : y ∈ U)
    (hzero1 : iteratedDeriv (n + 2) f y = 0)
    (hzero2 : iteratedDeriv (n + 3) f y = 0)
    (hnontriv : f y ≠ 0 ∨ deriv f y ≠ 0) :
    aimDelta k₀ s₀ (n + 1) y = 0 := by
  have hle_n : ((n : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_succ n
  have hle_f : ((n + 2 : ℕ) : WithTop ℕ∞) ≤ ((n + 3 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_succ (n + 2)
  have h1 := aim_iteratedDeriv_succ_succ hU heq n (hk₀.of_le hle_n) (hs₀.of_le hle_n)
    (hf.of_le hle_f) y hy
  have h2 := aim_iteratedDeriv_succ_succ hU heq (n + 1) hk₀ hs₀ hf y hy
  rw [hzero1] at h1
  rw [hzero2] at h2
  rcases hnontriv with hf0 | hdf0
  · have hmul : aimDelta k₀ s₀ (n + 1) y * f y = 0 := by
      rw [aimDelta_succ]
      linear_combination aimK k₀ s₀ (n + 1) y * h1.symm - aimK k₀ s₀ n y * h2.symm
    exact (mul_eq_zero.mp hmul).resolve_right hf0
  · have hmul : aimDelta k₀ s₀ (n + 1) y * deriv f y = 0 := by
      rw [aimDelta_succ]
      linear_combination aimS k₀ s₀ n y * h2.symm - aimS k₀ s₀ (n + 1) y * h1.symm
    exact (mul_eq_zero.mp hmul).resolve_right hdf0

end AimMainTheorem

/-! ### 3. Radial Schrödinger Reduction to AIM Canonical Form -/

section SchrodingerReduction

/-- The AIM first-derivative coefficient `k₀` obtained by reducing
`-(1/2) ψ''(r) + V(r) ψ(r) = E ψ(r)` under the coordinate change `y = y(r)` and gauge
factorization `ψ(r) = g(y(r)) f(y(r))`:
`k₀(r) = -2 * (g'(y(r)) / g(y(r)) + y''(r) / (2 * (y'(r))^2))`. -/
def radialSchrodingerK0 (y g : ℝ → ℝ) (r : ℝ) : ℝ :=
  -2 * (deriv g (y r) / g (y r) + deriv (deriv y) r / (2 * deriv y r ^ 2))

/-- The AIM zeroth-order coefficient `s₀` obtained by reducing
`-(1/2) ψ''(r) + V(r) ψ(r) = E ψ(r)` under `y = y(r)` and `ψ(r) = g(y(r)) f(y(r))`:
`s₀(r) = -g''(y)/g(y) - (y''/(y'^2 * g(y))) * g'(y) + (2 V(r) - 2 E) / y'^2`. -/
def radialSchrodingerS0 (V : ℝ → ℝ) (E : ℝ) (y g : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(deriv (deriv g) (y r) / g (y r)) -
    deriv (deriv y) r / (deriv y r ^ 2 * g (y r)) * deriv g (y r) +
    (2 * V r - 2 * E) / deriv y r ^ 2

/-- Definitional unfolding of `ODE.radialSchrodingerK0`. -/
theorem radialSchrodingerK0_def (y g : ℝ → ℝ) (r : ℝ) :
    radialSchrodingerK0 y g r =
      -2 * (deriv g (y r) / g (y r) + deriv (deriv y) r / (2 * deriv y r ^ 2)) := rfl

/-- Definitional unfolding of `ODE.radialSchrodingerS0`. -/
theorem radialSchrodingerS0_def (V : ℝ → ℝ) (E : ℝ) (y g : ℝ → ℝ) (r : ℝ) :
    radialSchrodingerS0 V E y g r =
      -(deriv (deriv g) (y r) / g (y r)) -
        deriv (deriv y) r / (deriv y r ^ 2 * g (y r)) * deriv g (y r) +
        (2 * V r - 2 * E) / deriv y r ^ 2 := rfl

/-- Exact second derivative of a composite gauge wavefunction `ψ(r) = g(y(r)) * f(y(r))`. -/
theorem secondDeriv_gauge_comp {y g f : ℝ → ℝ} {r : ℝ}
    (hy1 : HasDerivAt y (deriv y r) r)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) r) r)
    (hy_ev : ∀ᶠ t in 𝓝 r, HasDerivAt y (deriv y t) t)
    (hg1 : ∀ᶠ z in 𝓝 (y r), HasDerivAt g (deriv g z) z)
    (hg2 : HasDerivAt (deriv g) (deriv (deriv g) (y r)) (y r))
    (hf1 : ∀ᶠ z in 𝓝 (y r), HasDerivAt f (deriv f z) z)
    (hf2 : HasDerivAt (deriv f) (deriv (deriv f) (y r)) (y r)) :
    let ψ : ℝ → ℝ := fun t ↦ g (y t) * f (y t)
    HasDerivAt ψ ((deriv g (y r) * f (y r) + g (y r) * deriv f (y r)) * deriv y r) r ∧
    HasDerivAt (deriv ψ)
      ((deriv (deriv g) (y r) * f (y r) + 2 * deriv g (y r) * deriv f (y r) +
        g (y r) * deriv (deriv f) (y r)) * deriv y r ^ 2 +
        (deriv g (y r) * f (y r) + g (y r) * deriv f (y r)) * deriv (deriv y) r) r := by
  intro ψ
  have hg_ev : ∀ᶠ t in 𝓝 r, HasDerivAt g (deriv g (y t)) (y t) :=
    hy1.continuousAt.eventually hg1
  have hf_ev : ∀ᶠ t in 𝓝 r, HasDerivAt f (deriv f (y t)) (y t) :=
    hy1.continuousAt.eventually hf1
  have hψ1_ev : ∀ᶠ t in 𝓝 r,
      HasDerivAt ψ ((deriv g (y t) * f (y t) + g (y t) * deriv f (y t)) * deriv y t) t := by
    filter_upwards [hy_ev, hg_ev, hf_ev] with t hyt hgt hft
    have hprod := (hgt.comp t hyt).mul (hft.comp t hyt)
    exact hprod.congr_deriv (by simp only [Function.comp_apply]; ring)
  have hψ1_r := hψ1_ev.self_of_nhds
  have hderiv_ev : deriv ψ =ᶠ[𝓝 r]
      fun t ↦ (deriv g (y t) * f (y t) + g (y t) * deriv f (y t)) * deriv y t :=
    hψ1_ev.mono fun _ ht ↦ ht.deriv
  have hg_r : HasDerivAt g (deriv g (y r)) (y r) := hg1.self_of_nhds
  have hf_r : HasDerivAt f (deriv f (y r)) (y r) := hf1.self_of_nhds
  have hA : HasDerivAt (fun t ↦ deriv g (y t) * f (y t) + g (y t) * deriv f (y t))
      ((deriv (deriv g) (y r) * f (y r) + 2 * deriv g (y r) * deriv f (y r) +
        g (y r) * deriv (deriv f) (y r)) * deriv y r) r := by
    have h1 := (hg2.comp r hy1).mul (hf_r.comp r hy1)
    have h2 := (hg_r.comp r hy1).mul (hf2.comp r hy1)
    exact (h1.add h2).congr_deriv (by simp only [Function.comp_apply]; ring)
  have hB : HasDerivAt
      (fun t ↦ (deriv g (y t) * f (y t) + g (y t) * deriv f (y t)) * deriv y t)
      ((deriv (deriv g) (y r) * f (y r) + 2 * deriv g (y r) * deriv f (y r) +
        g (y r) * deriv (deriv f) (y r)) * deriv y r ^ 2 +
        (deriv g (y r) * f (y r) + g (y r) * deriv f (y r)) * deriv (deriv y) r) r := by
    exact (hA.mul hy2).congr_deriv (by ring)
  exact ⟨hψ1_r, hB.congr_of_eventuallyEq hderiv_ev⟩

/-- **Exact Radial Schrödinger-to-AIM Equivalence**: under a $C^2$ coordinate change `y = y(r)`
with `y'(r) ≠ 0` and a $C^2$ gauge factor `g` with `g(y(r)) ≠ 0`, a $C^2$ function `f` makes
`ψ(r) = g(y(r)) * f(y(r))` satisfy the radial Schrödinger equation
`-(1/2) ψ''(r) + V(r) ψ(r) = E ψ(r)` if and only if `f` satisfies the AIM equation
`f''(y(r)) = k₀(r) f'(y(r)) + s₀(r) f(y(r))` with `k₀ = radialSchrodingerK0 y g` and
`s₀ = radialSchrodingerS0 V E y g`. -/
theorem radialSchrodinger_iff_aim_of_coord_gauge {V : ℝ → ℝ} {E : ℝ} {y g f : ℝ → ℝ} {r : ℝ}
    (hy1 : HasDerivAt y (deriv y r) r)
    (hy2 : HasDerivAt (deriv y) (deriv (deriv y) r) r)
    (hy_ev : ∀ᶠ t in 𝓝 r, HasDerivAt y (deriv y t) t)
    (hg1 : ∀ᶠ z in 𝓝 (y r), HasDerivAt g (deriv g z) z)
    (hg2 : HasDerivAt (deriv g) (deriv (deriv g) (y r)) (y r))
    (hf1 : ∀ᶠ z in 𝓝 (y r), HasDerivAt f (deriv f z) z)
    (hf2 : HasDerivAt (deriv f) (deriv (deriv f) (y r)) (y r))
    (hy'_ne : deriv y r ≠ 0) (hg_ne : g (y r) ≠ 0) :
    let ψ : ℝ → ℝ := fun t ↦ g (y t) * f (y t)
    (-(1 / 2 : ℝ) * deriv (deriv ψ) r + V r * ψ r = E * ψ r) ↔
      deriv (deriv f) (y r) =
        radialSchrodingerK0 y g r * deriv f (y r) + radialSchrodingerS0 V E y g r * f (y r) := by
  intro ψ
  have h2 := (secondDeriv_gauge_comp hy1 hy2 hy_ev hg1 hg2 hf1 hf2).2.deriv
  rw [h2]
  simp only [ψ, radialSchrodingerK0_def, radialSchrodingerS0_def]
  have hden : g (y r) * deriv y r ^ 2 ≠ 0 := mul_ne_zero hg_ne (pow_ne_zero 2 hy'_ne)
  constructor
  · intro h
    have hmul : g (y r) * deriv y r ^ 2 *
        (deriv (deriv f) (y r) -
          ((-2 * (deriv g (y r) / g (y r) + deriv (deriv y) r / (2 * deriv y r ^ 2))) *
            deriv f (y r) +
          (-(deriv (deriv g) (y r) / g (y r)) -
            deriv (deriv y) r / (deriv y r ^ 2 * g (y r)) * deriv g (y r) +
            (2 * V r - 2 * E) / deriv y r ^ 2) * f (y r))) = 0 := by
      field_simp [hg_ne, hy'_ne]
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hden)
  · intro h
    have hmul : g (y r) * deriv y r ^ 2 * deriv (deriv f) (y r) =
        g (y r) * deriv y r ^ 2 *
          ((-2 * (deriv g (y r) / g (y r) + deriv (deriv y) r / (2 * deriv y r ^ 2))) *
            deriv f (y r) +
          (-(deriv (deriv g) (y r) / g (y r)) -
            deriv (deriv y) r / (deriv y r ^ 2 * g (y r)) * deriv g (y r) +
            (2 * V r - 2 * E) / deriv y r ^ 2) * f (y r)) :=
      congrArg (g (y r) * deriv y r ^ 2 * ·) h
    field_simp [hg_ne, hy'_ne] at hmul
    linarith

end SchrodingerReduction

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Constant-coefficient witness: for `k₀(y) = 0`, `s₀(y) = 1` (i.e. `f'' = f`), the AIM
sequences satisfy `k₁(y) = 1`, `s₁(y) = 0`, `Δ₁(y) = 1 ≠ 0` (the termination determinant
at `n = 1` does not vanish). -/
theorem aim_constantCoeff_witness (y : ℝ) :
    aimK (fun _ ↦ 0) (fun _ ↦ 1) 1 y = 1 ∧
    aimS (fun _ ↦ 0) (fun _ ↦ 1) 1 y = 0 ∧
    aimDelta (fun _ ↦ 0) (fun _ ↦ 1) 1 y = 1 := by
  simp [aimK_succ, aimS_succ, aimDelta_succ]

/-- Exact termination witness (Hermite equation `f'' = 2 y f' - 2 f` with polynomial solution
`f(y) = y`): `k₁(y) = 4 y²`, `s₁(y) = -4 y`, and `Δ₁(y) = 0` identically. -/
theorem aim_hermite_termination_witness (y : ℝ) :
    aimK (fun t ↦ 2 * t) (fun _ ↦ -2) 1 y = 4 * y ^ 2 ∧
    aimS (fun t ↦ 2 * t) (fun _ ↦ -2) 1 y = -4 * y ∧
    aimDelta (fun t ↦ 2 * t) (fun _ ↦ -2) 1 y = 0 := by
  have hd : deriv (fun t : ℝ ↦ 2 * t) y = 2 := by simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [aimK_succ, aimK_zero, aimS_zero, hd]; ring
  · simp only [aimS_succ, aimK_zero, aimS_zero, deriv_const]; ring
  · simp only [aimDelta_succ, aimK_succ, aimS_succ, aimK_zero, aimS_zero, hd, deriv_const]; ring

end Witnesses

end ODE
