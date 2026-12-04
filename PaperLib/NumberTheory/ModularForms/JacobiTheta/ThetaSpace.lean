module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Jacobi Theta Spaces and Holomorphic Heisenberg Shift Action

Develops the two-variable Jacobi theta function `ϑ(τ, z) = jacobiTheta₂ z τ`, the holomorphic
Heisenberg shift operators `S_a` and `T_b`, the finite-dimensional space `V_d` of `H_d`-invariant
entire functions of level `d`, the characteristic theta functions `ϑ_{a, b} = S_b T_a ϑ`, linear
independence of `{ϑ_{j/d, k/d}}` for `j, k ∈ Fin d`, and the exact dimension theorem
`dim_ℂ(V_d) = d²`.

## Main declarations

* `Complex.holoTheta`, `Complex.holoShiftS`, `Complex.holoShiftT`, `Complex.holoHeisenbergOp`:
  holomorphic Jacobi theta function and Heisenberg-Weyl shift operators `S_a`, `T_b`.
* `Complex.holoThetaSpace`, `Complex.holoThetaChar`: the theta space `V_d` of entire functions
  invariant under `S_d` and `T_d`, and characteristic theta functions `ϑ_{a, b}`.
* `Complex.holoTheta_differentiable`, `Complex.holoTheta_add_one`, `Complex.holoTheta_add_tau`,
  `Complex.holoShiftS_add`, `Complex.holoShiftT_add`, `Complex.holoShiftS_holoShiftT_comm`,
  `Complex.holoHeisenbergOp_eq`, `Complex.holoTheta_mem_holoThetaSpace_one`,
  `Complex.holoThetaChar_shift_int`, `Complex.holoThetaChar_mem_holoThetaSpace`: quasi-periodicity,
  Weyl commutation `S_a T_b = e^{2π i a b} T_b S_a`, and characteristic shift identities.
* `Complex.linearIndependent_holoThetaChar`, `Complex.finrank_holoThetaSpace`: linear
  independence of the `d²` characteristic theta eigenfunctions and
  `finrank ℂ (holoThetaSpace τ d) = d²`.
-/

public section
noncomputable section

namespace Complex

open scoped BigOperators
open MeasureTheory

/-! ### 1. Jacobi Theta, Holomorphic Shift Operators, and Theta Spaces -/

/-- Two-variable Jacobi theta function `ϑ(τ, z) = jacobiTheta₂ z τ`. -/
abbrev holoTheta (τ z : ℂ) : ℂ := jacobiTheta₂ z τ

/-- Holomorphic horizontal translation operator `(S_a f)(z) = f(z + a)`. -/
def holoShiftS (a : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (z + a)

theorem holoShiftS_def (a : ℂ) (f : ℂ → ℂ) :
    holoShiftS a f = fun z ↦ f (z + a) := by rfl

@[simp]
theorem holoShiftS_apply (a : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    holoShiftS a f z = f (z + a) := by rfl

/-- Holomorphic modular shift operator `(T_b f)(z) = exp(iπ b² τ + 2π i b z) f(z + b τ)`. -/
def holoShiftT (τ b : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * b ^ 2 * τ + 2 * Real.pi * Complex.I * b * z) *
    f (z + b * τ)

theorem holoShiftT_def (τ b : ℂ) (f : ℂ → ℂ) :
    holoShiftT τ b f = fun z ↦
      Complex.exp (Real.pi * Complex.I * b ^ 2 * τ + 2 * Real.pi * Complex.I * b * z) *
        f (z + b * τ) := by rfl

@[simp]
theorem holoShiftT_apply (τ b : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    holoShiftT τ b f z =
      Complex.exp (Real.pi * Complex.I * b ^ 2 * τ + 2 * Real.pi * Complex.I * b * z) *
        f (z + b * τ) := by rfl

/-- Holomorphic Heisenberg group action `(U_{(λ,a,b)} f)(z) = λ (S_a (T_b f))(z)`. -/
def holoHeisenbergOp (τ lam a b : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  lam * holoShiftS a (holoShiftT τ b f) z

theorem holoHeisenbergOp_def (τ lam a b : ℂ) (f : ℂ → ℂ) :
    holoHeisenbergOp τ lam a b f = fun z ↦ lam * holoShiftS a (holoShiftT τ b f) z := by rfl

@[simp]
theorem holoHeisenbergOp_apply (τ lam a b : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    holoHeisenbergOp τ lam a b f z = lam * holoShiftS a (holoShiftT τ b f) z := by rfl

/-- Space `V_d(τ)` of entire functions `f : ℂ → ℂ` invariant under `S_d` and `T_d`. -/
def holoThetaSpace (τ : ℂ) (d : ℕ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {f : ℂ → ℂ |
    Differentiable ℂ f ∧ holoShiftS (d : ℂ) f = f ∧ holoShiftT τ (d : ℂ) f = f}
  zero_mem' := ⟨differentiable_const 0, by ext z; simp, by ext z; simp⟩
  add_mem' {f g} hf hg := by
    refine ⟨hf.1.add hg.1, ?_, ?_⟩
    · ext z
      have hf' := congrFun hf.2.1 z
      have hg' := congrFun hg.2.1 z
      simp only [holoShiftS_apply, Pi.add_apply] at hf' hg' ⊢
      rw [hf', hg']
    · ext z
      have hf' := congrFun hf.2.2 z
      have hg' := congrFun hg.2.2 z
      simp only [holoShiftT_apply, Pi.add_apply] at hf' hg' ⊢
      rw [mul_add, hf', hg']
  smul_mem' c f hf := by
    refine ⟨hf.1.const_smul c, ?_, ?_⟩
    · ext z
      have hf' := congrFun hf.2.1 z
      simp only [holoShiftS_apply, Pi.smul_apply, smul_eq_mul] at hf' ⊢
      rw [hf']
    · ext z
      have hf' := congrFun hf.2.2 z
      simp only [holoShiftT_apply, Pi.smul_apply, smul_eq_mul] at hf' ⊢
      calc Complex.exp (Real.pi * Complex.I * (d : ℂ) ^ 2 * τ +
              2 * Real.pi * Complex.I * (d : ℂ) * z) * (c * f (z + (d : ℂ) * τ))
          = c * (Complex.exp (Real.pi * Complex.I * (d : ℂ) ^ 2 * τ +
              2 * Real.pi * Complex.I * (d : ℂ) * z) * f (z + (d : ℂ) * τ)) := by ring
        _ = c * f z := by rw [hf']

theorem holoThetaSpace_def (τ : ℂ) (d : ℕ) :
    (holoThetaSpace τ d : Set (ℂ → ℂ)) = {f : ℂ → ℂ |
      Differentiable ℂ f ∧ holoShiftS (d : ℂ) f = f ∧ holoShiftT τ (d : ℂ) f = f} := by rfl

@[simp]
theorem mem_holoThetaSpace_iff (τ : ℂ) (d : ℕ) (f : ℂ → ℂ) :
    f ∈ holoThetaSpace τ d ↔
      Differentiable ℂ f ∧ holoShiftS (d : ℂ) f = f ∧ holoShiftT τ (d : ℂ) f = f := by rfl

/-- Theta function with rational characteristic `(a, b)`: `ϑ_{a, b}(z) = (S_b T_a ϑ(τ, ·))(z)`. -/
def holoThetaChar (τ a b z : ℂ) : ℂ :=
  holoShiftS b (holoShiftT τ a (holoTheta τ)) z

theorem holoThetaChar_def (τ a b : ℂ) :
    holoThetaChar τ a b = holoShiftS b (holoShiftT τ a (holoTheta τ)) := by rfl

@[simp]
theorem holoThetaChar_apply (τ a b z : ℂ) :
    holoThetaChar τ a b z = holoShiftS b (holoShiftT τ a (holoTheta τ)) z := by rfl

/-! ### 2. Quasi-Periodicity and Holomorphic Weyl Commutation -/

/-- Holomorphicity of `z ↦ ϑ(τ, z)` on `ℂ` for `Im τ > 0`. -/
theorem holoTheta_differentiable {τ : ℂ} (hτ : 0 < τ.im) : Differentiable ℂ (holoTheta τ) :=
  fun z ↦ differentiableAt_jacobiTheta₂_fst z hτ

/-- Unit horizontal periodicity `ϑ(τ, z + 1) = ϑ(τ, z)`. -/
theorem holoTheta_add_one (τ z : ℂ) : holoTheta τ (z + 1) = holoTheta τ z :=
  jacobiTheta₂_add_left z τ

/-- Vertical quasi-periodicity `ϑ(τ, z + τ) = exp(-iπ τ - 2π i z) ϑ(τ, z)`. -/
theorem holoTheta_add_tau (τ z : ℂ) :
    holoTheta τ (z + τ) =
      Complex.exp (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * z) *
        holoTheta τ z := by
  change jacobiTheta₂ (z + τ) τ =
    Complex.exp (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * z) * jacobiTheta₂ z τ
  rw [jacobiTheta₂_add_left']
  congr 2
  ring

/-- Additive composition law `S_{a₁} ∘ S_{a₂} = S_{a₁ + a₂}`. -/
theorem holoShiftS_add (a₁ a₂ : ℂ) (f : ℂ → ℂ) :
    holoShiftS a₁ (holoShiftS a₂ f) = holoShiftS (a₁ + a₂) f := by
  ext z; simp [add_assoc]

/-- Additive composition law `T_{b₁} ∘ T_{b₂} = T_{b₁ + b₂}`. -/
theorem holoShiftT_add (τ b₁ b₂ : ℂ) (f : ℂ → ℂ) :
    holoShiftT τ b₁ (holoShiftT τ b₂ f) = holoShiftT τ (b₁ + b₂) f := by
  ext z
  simp only [holoShiftT_apply, ← mul_assoc, ← Complex.exp_add]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- Holomorphic Heisenberg-Weyl commutation `S_a T_b = e^{2π i a b} T_b S_a`. -/
theorem holoShiftS_holoShiftT_comm (τ a b : ℂ) (f : ℂ → ℂ) :
    holoShiftS a (holoShiftT τ b f) =
      Complex.exp (2 * Real.pi * Complex.I * a * b) • holoShiftT τ b (holoShiftS a f) := by
  ext z
  simp only [holoShiftS_apply, holoShiftT_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    ← Complex.exp_add]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- Coordinate expansion of the holomorphic Heisenberg operator `U_{(λ,a,b)}`. -/
theorem holoHeisenbergOp_eq (τ lam a b : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    holoHeisenbergOp τ lam a b f z =
      lam * Complex.exp (2 * Real.pi * Complex.I * a * b) *
        Complex.exp (Real.pi * Complex.I * b ^ 2 * τ + 2 * Real.pi * Complex.I * b * z) *
        f (z + a + b * τ) := by
  rw [holoHeisenbergOp_apply, holoShiftS_apply, holoShiftT_apply]
  calc lam * (Complex.exp (Real.pi * Complex.I * b ^ 2 * τ +
        2 * Real.pi * Complex.I * b * (z + a)) * f (z + a + b * τ))
      = lam * (Complex.exp (2 * Real.pi * Complex.I * a * b) *
          Complex.exp (Real.pi * Complex.I * b ^ 2 * τ +
            2 * Real.pi * Complex.I * b * z)) * f (z + a + b * τ) := by
          rw [mul_assoc lam, ← Complex.exp_add]
          congr 2
          · congr 1; ring
    _ = _ := by ring

/-- The Jacobi theta function `ϑ(τ, ·)` lies in the level-`1` theta space `V₁(τ)`. -/
theorem holoTheta_mem_holoThetaSpace_one {τ : ℂ} (hτ : 0 < τ.im) :
    holoTheta τ ∈ holoThetaSpace τ 1 := by
  rw [mem_holoThetaSpace_iff]
  refine ⟨holoTheta_differentiable hτ, ?_, ?_⟩
  · ext z; simp [holoTheta_add_one]
  · ext z
    simp only [holoShiftT_apply, Nat.cast_one, one_pow, mul_one, one_mul, holoTheta_add_tau,
      ← mul_assoc, ← Complex.exp_add]
    have h0 : (Real.pi : ℂ) * Complex.I * τ + 2 * Real.pi * Complex.I * z +
        (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * z) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]

/-- Integer characteristic shift law `ϑ_{a + p, b + q}(z) = e^{2π i a q} ϑ_{a, b}(z)`. -/
theorem holoThetaChar_shift_int {τ : ℂ} (hτ : 0 < τ.im) (a b : ℂ) (p q : ℤ) (z : ℂ) :
    holoThetaChar τ (a + p) (b + q) z =
      Complex.exp (2 * Real.pi * Complex.I * a * (q : ℂ)) * holoThetaChar τ a b z := by
  have h1 := holoTheta_mem_holoThetaSpace_one hτ
  rw [mem_holoThetaSpace_iff] at h1
  have hS1 : holoShiftS 1 (holoTheta τ) = holoTheta τ := by simpa using h1.2.1
  have hT1 : holoShiftT τ 1 (holoTheta τ) = holoTheta τ := by simpa using h1.2.2
  have hSz : ∀ k : ℤ, holoShiftS (k : ℂ) (holoTheta τ) = holoTheta τ := fun k ↦ by
    have hS0 : holoShiftS 0 (holoTheta τ) = holoTheta τ := by ext w; simp
    induction k using Int.induction_on with
    | zero => simpa using hS0
    | succ n ih =>
      push_cast at ih ⊢
      rw [add_comm (n : ℂ) 1, ← holoShiftS_add, ih, hS1]
    | pred n ih =>
      have hneg : holoShiftS (-1) (holoTheta τ) = holoTheta τ := by
        have h' := congrArg (holoShiftS (-1)) hS1
        rw [holoShiftS_add, show (-1 : ℂ) + 1 = 0 by ring, hS0] at h'
        exact h'.symm
      push_cast at ih ⊢
      rw [sub_eq_add_neg, add_comm (-(n : ℂ)) (-1), ← holoShiftS_add, ih, hneg]
  have hTz : ∀ k : ℤ, holoShiftT τ (k : ℂ) (holoTheta τ) = holoTheta τ := fun k ↦ by
    have hT0 : holoShiftT τ 0 (holoTheta τ) = holoTheta τ := by ext w; simp
    induction k using Int.induction_on with
    | zero => simpa using hT0
    | succ n ih =>
      push_cast at ih ⊢
      rw [add_comm (n : ℂ) 1, ← holoShiftT_add, ih, hT1]
    | pred n ih =>
      have hneg : holoShiftT τ (-1) (holoTheta τ) = holoTheta τ := by
        have h' := congrArg (holoShiftT τ (-1)) hT1
        rw [holoShiftT_add, show (-1 : ℂ) + 1 = 0 by ring, hT0] at h'
        exact h'.symm
      push_cast at ih ⊢
      rw [sub_eq_add_neg, add_comm (-(n : ℂ)) (-1), ← holoShiftT_add, ih, hneg]
  calc holoThetaChar τ (a + p) (b + q) z
      = holoShiftS b (holoShiftS (q : ℂ)
          (holoShiftT τ a (holoShiftT τ (p : ℂ) (holoTheta τ)))) z := by
          rw [holoThetaChar_apply, ← holoShiftS_add, ← holoShiftT_add]
    _ = holoShiftS b (holoShiftS (q : ℂ) (holoShiftT τ a (holoTheta τ))) z := by rw [hTz p]
    _ = holoShiftS b ((Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * a) •
          holoShiftT τ a (holoShiftS (q : ℂ) (holoTheta τ)))) z := by
          rw [holoShiftS_holoShiftT_comm]
    _ = Complex.exp (2 * Real.pi * Complex.I * a * (q : ℂ)) * holoThetaChar τ a b z := by
          rw [hSz q, holoThetaChar_apply]
          simp [mul_comm, mul_left_comm]

/-- Each characteristic theta function `ϑ_{j/d, k/d}` lies in `V_d(τ)` for `d > 0`. -/
theorem holoThetaChar_mem_holoThetaSpace {τ : ℂ} (hτ : 0 < τ.im) (d : ℕ) (hd : 0 < d)
    (j k : ℕ) :
    holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d) ∈ holoThetaSpace τ d := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [mem_holoThetaSpace_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hTfun : holoShiftT τ ((j : ℂ) / d) (holoTheta τ) =
        fun w ↦ Complex.exp (Real.pi * Complex.I * ((j : ℂ) / d) ^ 2 * τ +
          2 * Real.pi * Complex.I * ((j : ℂ) / d) * w) *
          holoTheta τ (w + ((j : ℂ) / d) * τ) :=
      funext fun w ↦ holoShiftT_apply _ _ _ w
    have hdiff : Differentiable ℂ (holoShiftT τ ((j : ℂ) / d) (holoTheta τ)) := by
      rw [hTfun]
      have harg : Differentiable ℂ (fun w : ℂ ↦
          Real.pi * Complex.I * ((j : ℂ) / d) ^ 2 * τ +
            2 * Real.pi * Complex.I * ((j : ℂ) / d) * w) := by fun_prop
      exact harg.cexp.mul ((holoTheta_differentiable hτ).comp (differentiable_id.add_const _))
    have hfun : holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d) =
        fun w ↦ holoShiftT τ ((j : ℂ) / d) (holoTheta τ) (w + (k : ℂ) / d) :=
      funext fun w ↦ by rw [holoThetaChar_apply, holoShiftS_apply]
    rw [hfun]
    exact hdiff.comp (differentiable_id.add_const ((k : ℂ) / d))
  · ext z
    have hshift : holoShiftS (d : ℂ) (holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d)) z =
        holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d + d) z := by
      simp [add_assoc, add_comm]
    rw [hshift]
    have hshiftInt := holoThetaChar_shift_int hτ ((j : ℂ) / d) ((k : ℂ) / d) 0 (d : ℤ) z
    simp only [Int.cast_zero, add_zero, Int.cast_natCast] at hshiftInt
    rw [hshiftInt]
    have hexp : 2 * Real.pi * Complex.I * ((j : ℂ) / d) * (d : ℂ) =
        (j : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hdC]
    rw [hexp, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  · ext z
    have h1 := holoTheta_mem_holoThetaSpace_one hτ
    rw [mem_holoThetaSpace_iff] at h1
    have hT1 : holoShiftT τ 1 (holoTheta τ) = holoTheta τ := by simpa using h1.2.2
    have hT_int : ∀ n : ℕ, holoShiftT τ (n : ℂ) (holoTheta τ) = holoTheta τ := fun n ↦ by
      induction n with
      | zero => ext w; simp
      | succ n ih => push_cast at ih ⊢; rw [add_comm (n : ℂ) 1, ← holoShiftT_add, ih, hT1]
    have hsc := holoShiftS_holoShiftT_comm τ ((k : ℂ) / d) (d : ℂ)
      (holoShiftT τ ((j : ℂ) / d) (holoTheta τ))
    have hsc_z := congrFun hsc z
    simp only [Pi.smul_apply, smul_eq_mul] at hsc_z
    have hmul : Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) / d) * d) *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / d) * d) = 1 := by
      rw [← Complex.exp_add, show -2 * Real.pi * Complex.I * ((k : ℂ) / d) * d +
        2 * Real.pi * Complex.I * ((k : ℂ) / d) * d = 0 by ring, Complex.exp_zero]
    have hT_swap : holoShiftT τ (d : ℂ) (holoShiftS ((k : ℂ) / d)
        (holoShiftT τ ((j : ℂ) / d) (holoTheta τ))) z =
        Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) / d) * d) *
          holoShiftS ((k : ℂ) / d) (holoShiftT τ (d : ℂ)
            (holoShiftT τ ((j : ℂ) / d) (holoTheta τ))) z := by
      calc holoShiftT τ (d : ℂ) (holoShiftS ((k : ℂ) / d)
            (holoShiftT τ ((j : ℂ) / d) (holoTheta τ))) z
          = (Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) / d) * d) *
              Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / d) * d)) *
              holoShiftT τ (d : ℂ) (holoShiftS ((k : ℂ) / d)
                (holoShiftT τ ((j : ℂ) / d) (holoTheta τ))) z := by rw [hmul, one_mul]
        _ = Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) / d) * d) *
              holoShiftS ((k : ℂ) / d) (holoShiftT τ (d : ℂ)
                (holoShiftT τ ((j : ℂ) / d) (holoTheta τ))) z := by rw [mul_assoc, ← hsc_z]
    have hfun : holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d) =
        holoShiftS ((k : ℂ) / d) (holoShiftT τ ((j : ℂ) / d) (holoTheta τ)) :=
      funext fun w ↦ holoThetaChar_apply _ _ _ w
    rw [hfun, hT_swap, holoShiftT_add, add_comm (d : ℂ), ← holoShiftT_add, hT_int d]
    have hexp : -2 * Real.pi * Complex.I * ((k : ℂ) / d) * d =
        (((-(k : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Int.cast_neg, Int.cast_natCast]
      field_simp [hdC]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-! ### 3. Characteristic Eigenbasis and Exact Dimension `dim(V_d(τ)) = d²` -/

private lemma holoTheta_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : holoTheta τ ≠ 0 := by
  intro h0
  have hint : ∫ t in (0 : ℝ)..1, holoTheta τ (t : ℂ) = 1 := by
    have hterm : ∀ t : ℝ, HasSum (fun n : ℤ ↦ jacobiTheta₂_term n (t : ℂ) τ)
        (holoTheta τ (t : ℂ)) :=
      fun t ↦ hasSum_jacobiTheta₂_term (t : ℂ) hτ
    have hbound : ∀ n : ℤ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖jacobiTheta₂_term n (t : ℂ) τ‖ ≤ Real.exp (-Real.pi * (τ.im * n ^ 2)) := fun n t _ ↦ by
      have him0 : |(t : ℂ).im| = 0 := by simp
      have hle := norm_jacobiTheta₂_term_le hτ him0.le (le_refl τ.im) n
      simpa using hle
    have hsum_norm : Summable (fun n : ℤ ↦ Real.exp (-Real.pi * (τ.im * n ^ 2))) := by
      simpa using summable_pow_mul_jacobiTheta₂_term_bound 0 hτ 0
    have hcont : ∀ n : ℤ, Continuous (fun t : ℝ ↦ jacobiTheta₂_term n (t : ℂ) τ) := fun n ↦ by
      have : (fun t : ℝ ↦ jacobiTheta₂_term n (t : ℂ) τ) =
          fun t : ℝ ↦ Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * τ +
            2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
        ext t; simp [jacobiTheta₂_term, add_comm, mul_assoc]
      rw [this]
      fun_prop
    have heq : (∫ t in (0 : ℝ)..1, holoTheta τ (t : ℂ)) =
        ∑' n : ℤ, ∫ t in (0 : ℝ)..1, jacobiTheta₂_term n (t : ℂ) τ := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      have hfun : (fun t : ℝ ↦ holoTheta τ (t : ℂ)) =
          fun t : ℝ ↦ ∑' n : ℤ, jacobiTheta₂_term n (t : ℂ) τ :=
        funext fun t ↦ (hterm t).tsum_eq.symm
      rw [hfun]
      have hne_top : (∑' n : ℤ, ∫⁻ t : ℝ, ‖jacobiTheta₂_term n (t : ℂ) τ‖ₑ
          ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) ≠ ⊤ := by
        have hle_each : ∀ n : ℤ,
            (∫⁻ t : ℝ, ‖jacobiTheta₂_term n (t : ℂ) τ‖ₑ
              ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) ≤
              ENNReal.ofReal (Real.exp (-Real.pi * (τ.im * n ^ 2))) := fun n ↦ by
          have hle : (∫⁻ t : ℝ in Set.Ioc (0 : ℝ) 1, ‖jacobiTheta₂_term n (t : ℂ) τ‖ₑ) ≤
              ∫⁻ _t : ℝ in Set.Ioc (0 : ℝ) 1,
                ENNReal.ofReal (Real.exp (-Real.pi * (τ.im * n ^ 2))) :=
            setLIntegral_mono' measurableSet_Ioc fun t ht ↦ by
              rw [← eNorm_norm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (hbound n t ⟨ht.1.le, ht.2⟩)
          simpa [Real.volume_Ioc] using hle
        have hsum_le : (∑' n : ℤ, ∫⁻ t : ℝ, ‖jacobiTheta₂_term n (t : ℂ) τ‖ₑ
            ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) ≤
            ∑' n : ℤ, ENNReal.ofReal (Real.exp (-Real.pi * (τ.im * n ^ 2))) :=
          tsum_le_tsum hle_each
        have hfin : (∑' n : ℤ, ENNReal.ofReal (Real.exp (-Real.pi * (τ.im * n ^ 2)))) ≠ ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_norm]
          exact ENNReal.ofReal_ne_top
        exact ne_top_of_le_ne_top hfin hsum_le
      have hint_tsum := MeasureTheory.integral_tsum
        (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
        (f := fun n (t : ℝ) ↦ jacobiTheta₂_term n (t : ℂ) τ)
        (fun n ↦ (hcont n).continuousOn.aestronglyMeasurable measurableSet_Ioc)
        hne_top
      rw [hint_tsum]
      refine tsum_congr fun n ↦ ?_
      exact (intervalIntegral.integral_of_le (by norm_num)).symm
    rw [heq, tsum_eq_single 0]
    · simp [jacobiTheta₂_term]
    · intro n hn
      have hterm_eq : (fun t : ℝ ↦ jacobiTheta₂_term n (t : ℂ) τ) =
          fun t : ℝ ↦ Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * τ) *
            Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
        ext t; simp [jacobiTheta₂_term, ← Complex.exp_add, mul_assoc]; ring_nf
      rw [hterm_eq, intervalIntegral.integral_const_mul]
      have h0 : ∫ t in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) = 0 := by
        have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
        have hpi : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero, hnC]
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦
              Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ)) /
                (2 * Real.pi * Complex.I * (n : ℂ)))
              (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) t := by
          intro t _
          have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
          have h2 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ))
              (2 * Real.pi * Complex.I * (n : ℂ)) t := by
            simpa using h1.const_mul (2 * Real.pi * Complex.I * (n : ℂ))
          have h3 := h2.cexp.div_const (2 * Real.pi * Complex.I * (n : ℂ))
          simpa [mul_div_cancel_right₀ _ hpi] using h3
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun s : ℝ ↦
            Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ))).intervalIntegrable _ _)]
        have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
          rw [Complex.ofReal_one, mul_one, mul_comm (2 * Real.pi * Complex.I) (n : ℂ),
            Complex.exp_int_mul_two_pi_mul_I]
        rw [hexp1]
        simp
      rw [h0, mul_zero]
  rw [h0] at hint
  simp at hint

private lemma holoShiftS_smul (a c : ℂ) (f : ℂ → ℂ) :
    holoShiftS a (c • f) = c • holoShiftS a f := by
  ext z; simp

private lemma holoShiftT_smul (τ b c : ℂ) (f : ℂ → ℂ) :
    holoShiftT τ b (c • f) = c • holoShiftT τ b f := by
  ext z; simp; ring

private lemma holoShiftS_add_fun (a : ℂ) (f g : ℂ → ℂ) :
    holoShiftS a (f + g) = holoShiftS a f + holoShiftS a g := by
  ext z; simp

private lemma holoShiftT_add_fun (τ b : ℂ) (f g : ℂ → ℂ) :
    holoShiftT τ b (f + g) = holoShiftT τ b f + holoShiftT τ b g := by
  ext z; simp [mul_add]

/-- The `d²` characteristic theta functions `{ϑ_{j/d, k/d}}_{j,k ∈ Fin d}` are `ℂ`-linearly
independent in `V_d(τ)`. -/
theorem linearIndependent_holoThetaChar {τ : ℂ} (hτ : 0 < τ.im) (d : ℕ) (hd : 0 < d) :
    LinearIndependent ℂ (fun p : Fin d × Fin d ↦
      (⟨holoThetaChar τ ((p.1 : ℂ) / d) ((p.2 : ℂ) / d),
        holoThetaChar_mem_holoThetaSpace hτ d hd p.1 p.2⟩ : holoThetaSpace τ d)) := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h1 := holoTheta_mem_holoThetaSpace_one hτ
  rw [mem_holoThetaSpace_iff] at h1
  have hS1 : holoShiftS 1 (holoTheta τ) = holoTheta τ := by simpa using h1.2.1
  have hT1 : holoShiftT τ 1 (holoTheta τ) = holoTheta τ := by simpa using h1.2.2
  have hne : ∀ a b : ℂ, holoThetaChar τ a b ≠ 0 := fun a b h ↦ by
    apply holoTheta_ne_zero hτ
    ext z
    have h0 := congrFun h (z - b - a * τ)
    simp only [holoThetaChar_apply, holoShiftS_apply, holoShiftT_apply, Pi.zero_apply,
      mul_eq_zero, Complex.exp_ne_zero, false_or] at h0
    simpa [show z - b - a * τ + b + a * τ = z by ring] using h0
  have heigS : ∀ j k : Fin d,
      holoShiftS 1 (holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d)) =
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / d) •
          holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d) := fun j k ↦ by
    have hfun : holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d) =
        holoShiftS ((k : ℂ) / d) (holoShiftT τ ((j : ℂ) / d) (holoTheta τ)) :=
      funext fun w ↦ holoThetaChar_apply _ _ _ w
    ext z
    rw [hfun, holoShiftS_add, add_comm 1 ((k : ℂ) / d), ← holoShiftS_add,
      holoShiftS_holoShiftT_comm, Pi.smul_apply, smul_eq_mul, hS1]
    simp [mul_div_assoc]
  have heigT : ∀ j k : Fin d,
      holoShiftT τ 1 (holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d)) =
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / d) •
          holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d) := fun j k ↦ by
    have hfun : holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d) =
        holoShiftS ((k : ℂ) / d) (holoShiftT τ ((j : ℂ) / d) (holoTheta τ)) :=
      funext fun w ↦ holoThetaChar_apply _ _ _ w
    ext z
    have hcomm := holoShiftS_holoShiftT_comm τ ((k : ℂ) / d) 1
      (holoShiftT τ ((j : ℂ) / d) (holoTheta τ))
    have hcomm_z := congrFun hcomm z
    simp only [Pi.smul_apply, smul_eq_mul] at hcomm_z
    have hmul : Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) / d)) *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / d)) = 1 := by
      rw [← Complex.exp_add, show -2 * Real.pi * Complex.I * ((k : ℂ) / d) +
        2 * Real.pi * Complex.I * ((k : ℂ) / d) = 0 by ring, Complex.exp_zero]
    have hT_swap : holoShiftT τ 1 (holoShiftS ((k : ℂ) / d)
        (holoShiftT τ ((j : ℂ) / d) (holoTheta τ))) z =
        Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) / d)) *
          holoShiftS ((k : ℂ) / d) (holoShiftT τ 1
            (holoShiftT τ ((j : ℂ) / d) (holoTheta τ))) z := by
      calc holoShiftT τ 1 (holoShiftS ((k : ℂ) / d)
            (holoShiftT τ ((j : ℂ) / d) (holoTheta τ))) z
          = (Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) / d)) *
              Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / d) * 1)) *
              holoShiftT τ 1 (holoShiftS ((k : ℂ) / d)
                (holoShiftT τ ((j : ℂ) / d) (holoTheta τ))) z := by
              rw [mul_one, hmul, one_mul]
        _ = Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) / d)) *
              holoShiftS ((k : ℂ) / d) (holoShiftT τ 1
                (holoShiftT τ ((j : ℂ) / d) (holoTheta τ))) z := by
              rw [mul_assoc, ← hcomm_z]
    rw [hfun, hT_swap, holoShiftT_add, add_comm 1 ((j : ℂ) / d), ← holoShiftT_add, hT1]
    have hexp : -2 * Real.pi * Complex.I * ((k : ℂ) / d) =
        -2 * Real.pi * Complex.I * (k : ℂ) / d := by ring
    rw [hexp]
    rfl
  have heigS_nat : ∀ (j k : Fin d) (r : ℕ),
      holoShiftS (r : ℂ) (holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d)) =
        (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / d)) ^ r •
          holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d) := fun j k r ↦ by
    induction r with
    | zero => ext z; simp
    | succ r ih =>
      push_cast
      rw [add_comm (r : ℂ) 1, ← holoShiftS_add, ih, holoShiftS_smul, heigS, smul_smul,
        pow_succ', mul_comm]
  have heigT_nat : ∀ (j k : Fin d) (t : ℕ),
      holoShiftT τ (t : ℂ) (holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d)) =
        (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / d)) ^ t •
          holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d) := fun j k t ↦ by
    induction t with
    | zero => ext z; simp
    | succ t ih =>
      push_cast
      rw [add_comm (t : ℂ) 1, ← holoShiftT_add, ih, holoShiftT_smul, heigT, smul_smul,
        pow_succ', mul_comm]
  have hgeom : ∀ (a b : Fin d),
      (∑ r : Fin d, (Complex.exp (2 * Real.pi * Complex.I * ((a : ℤ) - (b : ℤ)) / d)) ^ (r : ℕ)) =
        if a = b then (d : ℂ) else 0 := fun a b ↦ by
    let w := Complex.exp (2 * Real.pi * Complex.I * ((a : ℤ) - (b : ℤ)) / d)
    have hpow : w ^ d = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (d : ℂ) * (2 * Real.pi * Complex.I * ((a : ℤ) - (b : ℤ)) / d) =
          ((a : ℤ) - (b : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hdC]
      rw [harg, show (((a : ℤ) - (b : ℤ) : ℂ)) = (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) by push_cast; rfl,
        Complex.exp_int_mul_two_pi_mul_I]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, sub_self, mul_zero, zero_div, Complex.exp_zero, one_pow,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    · simp only [hab, ↓reduceIte]
      have hw1 : w ≠ 1 := by
        intro hw
        rw [Complex.exp_eq_one_iff] at hw
        rcases hw with ⟨m, hm⟩
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
        have hdiff : ((a : ℤ) - (b : ℤ) : ℂ) / d = (m : ℂ) := by
          apply mul_left_cancel₀ hpi
          calc 2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℂ) / d)
              = 2 * Real.pi * Complex.I * ((a : ℤ) - (b : ℤ)) / d := by ring
            _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
            _ = 2 * Real.pi * Complex.I * (m : ℂ) := by ring
        have hZ : ((a : ℤ) - (b : ℤ)) = m * (d : ℤ) := by
          have hC : ((a : ℤ) - (b : ℤ) : ℂ) = (m : ℂ) * (d : ℂ) := by
            calc ((a : ℤ) - (b : ℤ) : ℂ) = (((a : ℤ) - (b : ℤ) : ℂ) / d) * d := by
                  field_simp [hdC]
              _ = (m : ℂ) * (d : ℂ) := by rw [hdiff]
          exact_mod_cast hC
        have hlt1 : (a : ℤ) - (b : ℤ) < (d : ℤ) := by omega
        have hlt2 : -(d : ℤ) < (a : ℤ) - (b : ℤ) := by omega
        have hm0 : m = 0 := by nlinarith
        subst hm0
        exact hab (Fin.ext (by omega))
      have hmul : (w - 1) * ∑ r : Fin d, w ^ (r : ℕ) = 0 := by
        rw [Fin.sum_univ_eq_sum_range]
        have hgeom0 := mul_geom_sum w d
        rw [hpow, sub_self] at hgeom0
        exact hgeom0
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hw1)
  rw [Fintype.linearIndependent_iff]
  intro c hc p₀
  rcases p₀ with ⟨j₀, k₀⟩
  have hfun0 : ∑ p : Fin d × Fin d, c p • holoThetaChar τ ((p.1 : ℂ) / d) ((p.2 : ℂ) / d) = 0 := by
    have hv := congrArg (fun v : holoThetaSpace τ d ↦ (v : ℂ → ℂ)) hc
    simpa [Submodule.coe_sum] using hv
  let PS : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) :=
    ∑ r : Fin d, Complex.exp (-2 * Real.pi * Complex.I * (j₀ : ℂ) * (r : ℂ) / d) •
      ⟨⟨holoShiftS (r : ℂ), holoShiftS_add_fun _⟩, holoShiftS_smul _⟩
  let PT : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) :=
    ∑ t : Fin d, Complex.exp (2 * Real.pi * Complex.I * (k₀ : ℂ) * (t : ℂ) / d) •
      ⟨⟨holoShiftT τ (t : ℂ), holoShiftT_add_fun τ _⟩, holoShiftT_smul τ _⟩
  have hPS_eig : ∀ j k : Fin d,
      PS (holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d)) =
        (if j = j₀ then (d : ℂ) else 0) • holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d) := by
    intro j k
    simp only [PS, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      heigS_nat, smul_smul, ← Finset.sum_smul]
    congr 1
    rw [← hgeom j j₀]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hPT_eig : ∀ j k : Fin d,
      PT (holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d)) =
        (if k = k₀ then (d : ℂ) else 0) • holoThetaChar τ ((j : ℂ) / d) ((k : ℂ) / d) := by
    intro j k
    simp only [PT, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      heigT_nat, smul_smul, ← Finset.sum_smul]
    congr 1
    have hif : (if k = k₀ then (d : ℂ) else 0) = if k₀ = k then (d : ℂ) else 0 := by
      simp only [eq_comm (a := k) (b := k₀)]
    rw [hif, ← hgeom k₀ k]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hzero := congrArg (fun f ↦ PT (PS f)) hfun0
  rw [map_zero, map_zero, map_sum, map_sum] at hzero
  simp only [map_smul, hPS_eig, hPT_eig, smul_smul, mul_assoc] at hzero
  have hsingle : ∑ p : Fin d × Fin d,
      (c p * ((if p.1 = j₀ then (d : ℂ) else 0) * (if p.2 = k₀ then (d : ℂ) else 0))) •
        holoThetaChar τ ((p.1 : ℂ) / d) ((p.2 : ℂ) / d) =
      (c (j₀, k₀) * ((d : ℂ) * d)) • holoThetaChar τ ((j₀ : ℂ) / d) ((k₀ : ℂ) / d) := by
    rw [Finset.sum_eq_single (j₀, k₀)]
    · simp
    · intro p _ hp
      have : p.1 ≠ j₀ ∨ p.2 ≠ k₀ := by
        by_contra h
        push Not at h
        exact hp (Prod.ext h.1 h.2)
      rcases this with h1 | h2
      · simp [h1]
      · simp [h2]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsingle] at hzero
  have hcoef : c (j₀, k₀) * ((d : ℂ) * d) = 0 := by
    by_contra hc0
    exact hne _ _ ((smul_eq_zero.mp hzero).resolve_left hc0)
  exact (mul_eq_zero.mp hcoef).resolve_right (mul_ne_zero hdC hdC)

/-- **Dimension theorem**: for `Im τ > 0` and `d ≥ 1`, `dim_ℂ(V_d(τ)) = d²`. -/
theorem finrank_holoThetaSpace {τ : ℂ} (hτ : 0 < τ.im) (d : ℕ) (hd : 0 < d) :
    Module.finrank ℂ (holoThetaSpace τ d) = d ^ 2 := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have : Fact (0 < (d : ℝ)) := ⟨hdR⟩
  let coeff (f : ℂ → ℂ) (n : ℤ) : ℂ :=
    ((d : ℝ) : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(d : ℝ),
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) / d) * f (t : ℂ)
  let Φ : holoThetaSpace τ d →ₗ[ℂ] (Fin (d ^ 2) → ℂ) :=
    { toFun := fun f m ↦ coeff f.1 (m : ℤ)
      map_add' := fun f g ↦ by
        ext m
        simp only [coeff, Pi.add_apply, Submodule.coe_add, mul_add]
        have hf_diff := ((mem_holoThetaSpace_iff τ d f.1).mp f.2).1
        have hg_diff := ((mem_holoThetaSpace_iff τ d g.1).mp g.2).1
        have hf : Continuous fun t : ℝ ↦
            Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (t : ℂ) / d) *
              f.1 (t : ℂ) :=
          (by fun_prop : Continuous fun t : ℝ ↦
            Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (t : ℂ) / d)).mul
            (hf_diff.continuous.comp Complex.continuous_ofReal)
        have hg : Continuous fun t : ℝ ↦
            Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (t : ℂ) / d) *
              g.1 (t : ℂ) :=
          (by fun_prop : Continuous fun t : ℝ ↦
            Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (t : ℂ) / d)).mul
            (hg_diff.continuous.comp Complex.continuous_ofReal)
        rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
          mul_add]
      map_smul' := fun c f ↦ by
        ext m
        simp only [coeff, Pi.smul_apply, SetLike.val_smul, smul_eq_mul, RingHom.id_apply]
        have hmul : (fun t : ℝ ↦
            Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (t : ℂ) / d) *
              (c * f.1 (t : ℂ))) =
            fun t : ℝ ↦ c * (Complex.exp
              (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (t : ℂ) / d) * f.1 (t : ℂ)) := by
          ext t; ring
        rw [hmul, intervalIntegral.integral_const_mul]
        ring }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf0
    have hmem := f.2
    rw [mem_holoThetaSpace_iff] at hmem
    rcases hmem with ⟨hf_diff, hSd, hTd⟩
    have hper_f : ∀ z : ℂ, f.1 (z + d) = f.1 z := fun z ↦ by
      simpa [holoShiftS_apply] using congrFun hSd z
    have hT_f : ∀ z : ℂ, f.1 (z + (d : ℂ) * τ) =
        Complex.exp (-Real.pi * Complex.I * (d : ℂ) ^ 2 * τ -
          2 * Real.pi * Complex.I * (d : ℂ) * z) * f.1 z := fun z ↦ by
      have htz := congrFun hTd z
      simp only [holoShiftT_apply] at htz
      calc f.1 (z + (d : ℂ) * τ)
          = Complex.exp (-Real.pi * Complex.I * (d : ℂ) ^ 2 * τ -
              2 * Real.pi * Complex.I * (d : ℂ) * z) *
              (Complex.exp (Real.pi * Complex.I * (d : ℂ) ^ 2 * τ +
                2 * Real.pi * Complex.I * (d : ℂ) * z) * f.1 (z + (d : ℂ) * τ)) := by
              rw [← mul_assoc, ← Complex.exp_add,
                show -Real.pi * Complex.I * (d : ℂ) ^ 2 * τ -
                  2 * Real.pi * Complex.I * (d : ℂ) * z +
                  (Real.pi * Complex.I * (d : ℂ) ^ 2 * τ +
                    2 * Real.pi * Complex.I * (d : ℂ) * z) = 0 by ring,
                Complex.exp_zero, one_mul]
        _ = _ := by rw [htz]
    have hshift : ∀ n : ℤ,
        coeff f.1 n =
          Complex.exp (-Real.pi * Complex.I * (d : ℂ) ^ 2 * τ -
            2 * Real.pi * Complex.I * (n : ℂ) * τ) *
            coeff f.1 (n + (d ^ 2 : ℕ)) := fun n ↦ by
      let g : ℂ → ℂ := fun z ↦
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * z / d) * f.1 z
      have hg_diff : Differentiable ℂ g := fun z ↦
        (((differentiableAt_id.const_mul _).div_const _).cexp).mul (hf_diff z)
      have hg_per : ∀ z : ℂ, g (z + d) = g z := fun z ↦ by
        simp only [g, hper_f z]
        congr 1
        have harg : -2 * Real.pi * Complex.I * (n : ℂ) * (z + d) / d =
            (-2 * Real.pi * Complex.I * (n : ℂ) * z / d) +
              ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hdC]; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      let z₁ : ℂ := ((d : ℝ) : ℂ) + ((d : ℝ) * τ.im : ℝ) * Complex.I
      have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g 0 z₁
        (hg_diff.differentiableOn)
      have hz₁_re : z₁.re = (d : ℝ) := by simp [z₁]
      have hz₁_im : z₁.im = (d : ℝ) * τ.im := by simp [z₁]
      rw [hz₁_re, hz₁_im] at hrect
      simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.ofReal_natCast] at hrect
      have hvert : (∫ y : ℝ in (0 : ℝ)..(d : ℝ) * τ.im, g ((d : ℂ) + (y : ℂ) * Complex.I)) =
          ∫ y : ℝ in (0 : ℝ)..(d : ℝ) * τ.im, g (0 + (y : ℂ) * Complex.I) := by
        congr 1; ext y
        rw [add_comm (d : ℂ), hg_per, zero_add]
      rw [hvert, add_sub_cancel_right] at hrect
      have hbot_top : (∫ x : ℝ in (0 : ℝ)..(d : ℝ), g (x : ℂ)) =
          ∫ x : ℝ in (0 : ℝ)..(d : ℝ), g ((x : ℂ) + ((d : ℝ) * τ.im : ℝ) * Complex.I) :=
        sub_eq_zero.mp hrect
      have htop_per : Function.Periodic
          (fun u : ℝ ↦ g ((u : ℂ) + (d : ℂ) * τ)) (d : ℝ) := fun u ↦ by
        simp only [Complex.ofReal_add]
        rw [show (u : ℂ) + ((d : ℝ) : ℂ) + (d : ℂ) * τ = ((u : ℂ) + (d : ℂ) * τ) + d by
          push_cast; ring]
        exact hg_per _
      have htop_eq : (∫ x : ℝ in (0 : ℝ)..(d : ℝ),
            g ((x : ℂ) + ((d : ℝ) * τ.im : ℝ) * Complex.I)) =
          ∫ u : ℝ in (0 : ℝ)..(d : ℝ), g ((u : ℂ) + (d : ℂ) * τ) := by
        have hrewrite : (fun x : ℝ ↦ g ((x : ℂ) + ((d : ℝ) * τ.im : ℝ) * Complex.I)) =
            fun x : ℝ ↦ g (((x - (d : ℝ) * τ.re : ℝ) : ℂ) + (d : ℂ) * τ) := by
          ext x
          congr 1
          apply Complex.ext <;> simp
        rw [hrewrite, intervalIntegral.integral_comp_sub_right
          (fun u : ℝ ↦ g ((u : ℂ) + (d : ℂ) * τ)) ((d : ℝ) * τ.re)]
        simpa [sub_eq_add_neg, add_comm] using
          htop_per.intervalIntegral_add_eq (-(d : ℝ) * τ.re) 0
      have hshift_g : ∀ u : ℝ, g ((u : ℂ) + (d : ℂ) * τ) =
          Complex.exp (-Real.pi * Complex.I * (d : ℂ) ^ 2 * τ -
            2 * Real.pi * Complex.I * (n : ℂ) * τ) *
            (Complex.exp (-2 * Real.pi * Complex.I * ((n + (d ^ 2 : ℕ) : ℤ) : ℂ) * (u : ℂ) / d) *
              f.1 (u : ℂ)) := fun u ↦ by
        simp only [g, hT_f (u : ℂ), ← mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        field_simp [hdC]
        ring
      rw [htop_eq] at hbot_top
      simp_rw [hshift_g] at hbot_top
      rw [intervalIntegral.integral_const_mul] at hbot_top
      simp only [coeff]
      rw [show (∫ t : ℝ in (0 : ℝ)..(d : ℝ),
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) / d) * f.1 (t : ℂ)) =
          ∫ x : ℝ in (0 : ℝ)..(d : ℝ), g (x : ℂ) from rfl, hbot_top]
      ring
    have hcoeff_pos : ∀ m : ℕ, coeff f.1 (m : ℤ) = 0 := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        by_cases hm : m < d ^ 2
        · have hfm := congrFun hf0 ⟨m, hm⟩
          simpa [Φ] using hfm
        · have hd2 : 0 < d ^ 2 := pow_pos hd 2
          have hm' : m - d ^ 2 < m := Nat.sub_lt (by omega) hd2
          have hsh := hshift ((m - d ^ 2 : ℕ) : ℤ)
          rw [ih (m - d ^ 2) hm'] at hsh
          have hsub : ((m - d ^ 2 : ℕ) : ℤ) + (d ^ 2 : ℕ) = (m : ℤ) := by
            norm_cast; omega
          rw [hsub] at hsh
          exact (mul_eq_zero.mp hsh.symm).resolve_left (Complex.exp_ne_zero _)
    have hcoeff_neg : ∀ m : ℕ, coeff f.1 (-(m : ℤ)) = 0 := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simpa using hcoeff_pos 0
        · have hsh := hshift (-(m : ℤ))
          have hpos_or_neg : ∃ k : ℕ, (-(m : ℤ) + (d ^ 2 : ℕ) : ℤ) = (k : ℤ) ∨
              (-(m : ℤ) + (d ^ 2 : ℕ) : ℤ) = -(k : ℤ) ∧ k < m := by
            by_cases hle : m ≤ d ^ 2
            · refine ⟨d ^ 2 - m, Or.inl ?_⟩
              omega
            · refine ⟨m - d ^ 2, Or.inr ⟨?_, ?_⟩⟩
              · omega
              · have hd2 : 0 < d ^ 2 := pow_pos hd 2
                omega
          rcases hpos_or_neg with ⟨k, hk | ⟨hk, hkm⟩⟩
          · rw [hk, hcoeff_pos k, mul_zero] at hsh
            exact hsh
          · rw [hk, ih k hkm, mul_zero] at hsh
            exact hsh
    have hcoeff_all : ∀ n : ℤ, coeff f.1 n = 0 := fun n ↦ by
      rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
      · exact hcoeff_pos m
      · exact hcoeff_neg m
    have hf_perR : Function.Periodic (fun t : ℝ ↦ f.1 (t : ℂ)) (d : ℝ) := fun t ↦ by
      simpa [Complex.ofReal_add] using hper_f (t : ℂ)
    let Ffun : AddCircle (d : ℝ) → ℂ := hf_perR.lift
    have hF_cont : Continuous Ffun :=
      (hf_diff.continuous.comp Complex.continuous_ofReal).quotient_lift _
    let F : C(AddCircle (d : ℝ), ℂ) := ⟨Ffun, hF_cont⟩
    have hF_coeff : ∀ n : ℤ, fourierCoeff (⇑F) n = 0 := fun n ↦ by
      rw [fourierCoeff_eq_intervalIntegral (⇑F) n 0, zero_add]
      have hint_eq : (∫ x : ℝ in (0 : ℝ)..(d : ℝ), (@fourier (d : ℝ) (-n) (x : AddCircle (d : ℝ))) •
            F (x : AddCircle (d : ℝ))) =
          ∫ x : ℝ in (0 : ℝ)..(d : ℝ),
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / d) * f.1 (x : ℂ) := by
        congr 1; ext x
        simp only [F, Ffun, ContinuousMap.coe_mk, Function.Periodic.lift_coe,
          fourier_coe_apply, smul_eq_mul]
        congr 1
        push_cast
        field_simp [hdC]
      have h0 := hcoeff_all n
      simp only [coeff] at h0
      rw [one_div, Complex.real_smul, Complex.ofReal_inv, hint_eq]
      exact h0
    have hF0 : F = 0 := ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero F hF_coeff
    have hfR : ∀ t : ℝ, f.1 (t : ℂ) = 0 := fun t ↦ by
      have hFt := congrArg (fun φ : C(AddCircle (d : ℝ), ℂ) ↦ φ (t : AddCircle (d : ℝ))) hF0
      simpa [F, Ffun] using hFt
    have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, f.1 z = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
      rcases hU with ⟨V, hV, hVU⟩
      rw [Metric.mem_nhds_iff] at hV
      rcases hV with ⟨ε, hε, hVε⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      let t : ℝ := 1 / ((N : ℝ) + 1)
      have ht_pos : 0 < t := by positivity
      have ht_mem : (t : ℂ) ∈ V ∩ {(0 : ℂ)}ᶜ := by
        refine ⟨hVε ?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg ht_pos.le]
          simpa [t, one_div] using hN
        · simp [ht_pos.ne']
      exact ⟨(t : ℂ), hVU ht_mem, hfR t⟩
    have han : AnalyticOnNhd ℂ f.1 Set.univ := fun z _ ↦ hf_diff.analyticAt z
    have hEq := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ 0) hfreq
    ext z
    exact hEq (Set.mem_univ z)
  have : FiniteDimensional ℂ (holoThetaSpace τ d) :=
    FiniteDimensional.of_injective Φ hΦ_inj
  have hle : Module.finrank ℂ (holoThetaSpace τ d) ≤ d ^ 2 := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hΦ_inj
    simpa [Module.finrank_pi] using h1
  have hge : d ^ 2 ≤ Module.finrank ℂ (holoThetaSpace τ d) := by
    have hli := (linearIndependent_holoThetaChar hτ d hd).fintype_card_le_finrank
    simpa [sq] using hli
  exact le_antisymm hle hge

end Complex

end
