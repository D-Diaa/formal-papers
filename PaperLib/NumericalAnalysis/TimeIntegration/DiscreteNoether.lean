/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Higher-Order Discrete Variational Calculus, Discrete Noether's Theorem, and Moving Frames

Reusable theory of arbitrary-order (`n : ℕ`) discrete jet spaces over the whole-line
lattice `ℤ`, proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), extending `namespace VariationalIntegrator` with:

1. Whole-line lattice forward/backward shifts (`shiftFwd`, `shiftBwd`), forward difference
   operators (`fwdDiff`), telescoping conservation on `ℤ`, and arbitrary-order discrete jets
   (`discreteJet`).
2. Order-`n` discrete slot partial derivatives (`discreteSlotPartial`), the discrete
   Euler–Lagrange operator (`discreteEulerOp`), finite-support discrete action sums
   (`discreteJetSum`), finite-support discrete Hamilton's principle
   (`isStationary_discreteJetSum_iff_discreteEulerOp_eq_zero`), and the exact `n = 1, d = 1`
   bridge to `IsScalarDiscreteEulerLagrange`.
3. Discrete variational symmetries (`IsDiscreteVariationalSymmetry`), infinitesimal prolongation
   (`discreteProlongVec`), general-order discrete Noether currents (`discreteNoetherCurrent`),
   the fundamental telescoping identity (`fwdDiff_discreteNoetherCurrent_add`), discrete Noether's
   theorem (`fwdDiff_discreteNoetherCurrent_eq_zero`), differentiation of smooth 1-parameter Lie
   symmetry families (`discreteProlongVec_eq_zero_of_invariant`), and explicit order-`1` and
   order-`2` current specializations.
4. Equivariant discrete right moving frames (`IsRightMovingFrameOn`), single-frame and
   multi-frame invariantization (`invariantize`, `invariantizeAt`, `multiInvariantize`),
   `G`-invariance of invariantized observables, and Jacobian covariance of `discreteEulerOp` under
   `G`-invariant discrete Lagrangians.
5. Non-vacuity and sharpness witnesses for the second-order discrete biharmonic Lagrangian
   `(w 2 0 - 2 * w 1 0 + w 0 0) ^ 2 / 2` versus non-invariant perturbations and moving-frame
   invariantization.

## Main definitions

* `VariationalIntegrator.shiftFwd`, `VariationalIntegrator.shiftBwd`,
  `VariationalIntegrator.fwdDiff`, `VariationalIntegrator.discreteJet`: lattice shifts,
  forward differences, and order-`n` forward discrete jets on `ℤ`.
* `VariationalIntegrator.discreteSlotPartial`, `VariationalIntegrator.discreteEulerOp`,
  `VariationalIntegrator.discreteJetSum`: slot partial derivatives, order-`n` discrete
  Euler–Lagrange operator, and finite-window discrete action sums.
* `VariationalIntegrator.IsDiscreteVariationalSymmetry`,
  `VariationalIntegrator.discreteProlongVec`, `VariationalIntegrator.discreteNoetherCurrent`:
  prolonged diagonal symmetries, infinitesimal prolongation, and discrete Noether currents.
* `VariationalIntegrator.IsRightMovingFrameOn`, `VariationalIntegrator.jetSlice`,
  `VariationalIntegrator.invariantize`, `VariationalIntegrator.invariantizeAt`,
  `VariationalIntegrator.multiInvariantize`: discrete right moving frames and single- and
  multi-frame invariantization operators.

## Main results

* `VariationalIntegrator.sum_fwdDiff_range`, `VariationalIntegrator.eq_const_of_fwdDiff_eq_zero`:
  telescoping difference sums and whole-line conservation on `ℤ`.
* `VariationalIntegrator.hasDerivAt_discreteJetSum`,
  `VariationalIntegrator.isStationary_discreteJetSum_iff_discreteEulerOp_eq_zero`,
  `VariationalIntegrator.isStationary_discreteJetSum_Icc_iff_discreteEulerOp_eq_zero`,
  `VariationalIntegrator.isScalarDiscreteEulerLagrange_iff_discreteEulerOp_eq_zero`:
  higher-order discrete Hamilton's principle and two-point scalar bridge.
* `VariationalIntegrator.fwdDiff_discreteNoetherCurrent_add`,
  `VariationalIntegrator.fwdDiff_discreteNoetherCurrent_eq_zero`,
  `VariationalIntegrator.discreteNoetherCurrent_eq_const`,
  `VariationalIntegrator.discreteProlongVec_eq_zero_of_invariant`,
  `VariationalIntegrator.discreteNoetherCurrent_eq_const_of_invariant`:
  fundamental telescoping identity and arbitrary-order discrete Noether's theorem.
* `VariationalIntegrator.invariantize_smul_eq`, `VariationalIntegrator.multiInvariantize_smul_eq`,
  `VariationalIntegrator.isDiscreteVariationalSymmetry_multiInvariantize`,
  `VariationalIntegrator.discreteEulerOp_eq_sum_fderiv_smul`,
  `VariationalIntegrator.discreteEulerOp_smul_eq_zero_iff`:
  moving-frame invariantization and Jacobian covariance of the discrete Euler–Lagrange operator.

## References

* Jerrold E. Marsden and Matthew West, *Discrete mechanics and variational integrators*,
  Acta Numerica **10** (2001), 357–514, doi:10.1017/S096249290100006X.
* Peter E. Hydon and Elizabeth L. Mansfield, *Extensions of Noether's Second Theorem: from
  continuous to discrete systems*, Proc. R. Soc. A **467** (2011), 3206–3221,
  doi:10.1098/rspa.2011.0158.
* Ernst Hairer, Christian Lubich, and Gerhard Wanner, *Geometric Numerical Integration:
  Structure-Preserving Algorithms for Ordinary Differential Equations*, Springer-Verlag,
  Berlin, 2002, doi:10.1007/978-3-662-05018-7.
* Sergio Blanes and Fernando Casas, *A Concise Introduction to Geometric Numerical Integration*,
  Chapman & Hall/CRC, 2016, doi:10.1201/b21563.

## Tags

discrete variational calculus, discrete Noether theorem, moving frames, variational integrators
-/

public section

namespace VariationalIntegrator

/-! ### 1. Whole-Line Lattice Shifts, Forward Differences, and Discrete Jets -/

section LatticeCalculus

/-- Forward lattice shift `(shiftFwd f) k = f (k + 1)` on `ℤ → α`. -/
@[expose] def shiftFwd {α : Type*} (f : ℤ → α) (k : ℤ) : α := f (k + 1)

lemma shiftFwd_def {α : Type*} (f : ℤ → α) : shiftFwd f = fun k ↦ f (k + 1) := rfl

@[simp, grind =] lemma shiftFwd_apply {α : Type*} (f : ℤ → α) (k : ℤ) :
    shiftFwd f k = f (k + 1) := rfl

/-- Backward lattice shift `(shiftBwd f) k = f (k - 1)` on `ℤ → α`. -/
@[expose] def shiftBwd {α : Type*} (f : ℤ → α) (k : ℤ) : α := f (k - 1)

lemma shiftBwd_def {α : Type*} (f : ℤ → α) : shiftBwd f = fun k ↦ f (k - 1) := rfl

@[simp, grind =] lemma shiftBwd_apply {α : Type*} (f : ℤ → α) (k : ℤ) :
    shiftBwd f k = f (k - 1) := rfl

/-- Lattice forward difference `(fwdDiff f) k = f (k + 1) - f k` on `ℤ → α`. -/
@[expose] def fwdDiff {α : Type*} [Sub α] (f : ℤ → α) (k : ℤ) : α := f (k + 1) - f k

lemma fwdDiff_def {α : Type*} [Sub α] (f : ℤ → α) :
    fwdDiff f = fun k ↦ f (k + 1) - f k := rfl

@[simp, grind =] lemma fwdDiff_apply {α : Type*} [Sub α] (f : ℤ → α) (k : ℤ) :
    fwdDiff f k = f (k + 1) - f k := rfl

/-- Order-`n` forward discrete jet `z_k^{[n]} : Fin (n + 1) → α` sending `ℓ ↦ z (k + ℓ.1)`. -/
@[expose] def discreteJet (n : ℕ) {α : Type*} (z : ℤ → α) (k : ℤ) : Fin (n + 1) → α :=
  fun ℓ ↦ z (k + ℓ.1)

lemma discreteJet_def (n : ℕ) {α : Type*} (z : ℤ → α) (k : ℤ) :
    discreteJet n z k = fun ℓ ↦ z (k + ℓ.1) := rfl

@[simp, grind =] lemma discreteJet_apply (n : ℕ) {α : Type*} (z : ℤ → α) (k : ℤ)
    (ℓ : Fin (n + 1)) : discreteJet n z k ℓ = z (k + ℓ.1) := rfl

/-- Forward shift is a left inverse to backward shift. -/
@[simp, grind =] theorem shiftFwd_shiftBwd {α : Type*} (f : ℤ → α) :
    shiftFwd (shiftBwd f) = f := by ext k; simp

/-- Backward shift is a left inverse to forward shift. -/
@[simp, grind =] theorem shiftBwd_shiftFwd {α : Type*} (f : ℤ → α) :
    shiftBwd (shiftFwd f) = f := by ext k; simp

/-- Composition commutes with the forward lattice shift. -/
theorem shiftFwd_comp {α β : Type*} (g : α → β) (f : ℤ → α) :
    shiftFwd (g ∘ f) = g ∘ shiftFwd f := rfl

/-- Composition commutes with the backward lattice shift. -/
theorem shiftBwd_comp {α β : Type*} (g : α → β) (f : ℤ → α) :
    shiftBwd (g ∘ f) = g ∘ shiftBwd f := rfl

/-- Iterating `shiftFwd` `m` times shifts the lattice index by `+m`. -/
theorem shiftFwd_iterate {α : Type*} (f : ℤ → α) (m : ℕ) (k : ℤ) :
    (shiftFwd^[m] f) k = f (k + m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', shiftFwd_apply, ih]; congr 1; push_cast; ring

/-- Iterating `shiftBwd` `m` times shifts the lattice index by `-m`. -/
theorem shiftBwd_iterate {α : Type*} (f : ℤ → α) (m : ℕ) (k : ℤ) :
    (shiftBwd^[m] f) k = f (k - m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', shiftBwd_apply, ih]; congr 1; push_cast; ring

/-- Expressing `fwdDiff` via `shiftFwd` as `(S^+ - id) f`. -/
theorem fwdDiff_eq_shiftFwd_sub {α : Type*} [Sub α] (f : ℤ → α) (k : ℤ) :
    fwdDiff f k = shiftFwd f k - f k := rfl

/-- The forward difference of any constant lattice function vanishes identically. -/
theorem fwdDiff_const {α : Type*} [AddGroup α] (c : α) : fwdDiff (fun _ ↦ c) = 0 := by
  ext k; simp

/-- Additivity of the forward difference operator. -/
theorem fwdDiff_add {α : Type*} [AddCommGroup α] (f g : ℤ → α) :
    fwdDiff (f + g) = fwdDiff f + fwdDiff g := by
  ext k; simp only [fwdDiff_apply, Pi.add_apply]; abel

/-- Negation commutes with the forward difference operator. -/
theorem fwdDiff_neg {α : Type*} [AddCommGroup α] (f : ℤ → α) :
    fwdDiff (-f) = -fwdDiff f := by
  ext k; simp only [fwdDiff_apply, Pi.neg_apply]; abel

/-- Subtraction commutes with the forward difference operator. -/
theorem fwdDiff_sub {α : Type*} [AddCommGroup α] (f g : ℤ → α) :
    fwdDiff (f - g) = fwdDiff f - fwdDiff g := by
  ext k; simp only [fwdDiff_apply, Pi.sub_apply]; abel

/-- Scalar linearity of the forward difference operator. -/
theorem fwdDiff_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (c : R) (f : ℤ → M) : fwdDiff (c • f) = c • fwdDiff f := by
  ext k; simp [smul_sub]

/-- Discrete Leibniz rule for the forward difference of a pointwise product. -/
theorem fwdDiff_mul {R : Type*} [NonUnitalNonAssocRing R] (f g : ℤ → R) (k : ℤ) :
    fwdDiff (fun i ↦ f i * g i) k = fwdDiff f k * g (k + 1) + f k * fwdDiff g k := by
  simp only [fwdDiff_apply, sub_mul, mul_sub]; abel

/-- Telescoping sum of `fwdDiff f` over `N` consecutive lattice steps starting at `a`. -/
theorem sum_fwdDiff_range {α : Type*} [AddCommGroup α] (f : ℤ → α) (a : ℤ) (N : ℕ) :
    (∑ j ∈ Finset.range N, fwdDiff f (a + j)) = f (a + N) - f a := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, fwdDiff_apply]
    have h1 : a + (N : ℤ) + 1 = a + ((N + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1]; abel

/-- A function with zero forward difference everywhere is invariant under nonnegative integer
shifts. -/
theorem eq_of_fwdDiff_eq_zero_nat_add {α : Type*} [AddGroup α] {f : ℤ → α}
    (hf : ∀ k : ℤ, fwdDiff f k = 0) (a : ℤ) (N : ℕ) : f (a + N) = f a := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep := hf (a + N)
    rw [fwdDiff_apply, sub_eq_zero] at hstep
    have h1 : a + ((N + 1 : ℕ) : ℤ) = a + (N : ℤ) + 1 := by push_cast; ring
    rw [h1, hstep, ih]

/-- Whole-line conservation: a function on `ℤ` with vanishing forward difference everywhere is
globally constant (`f k = f 0`). -/
theorem eq_const_of_fwdDiff_eq_zero {α : Type*} [AddGroup α] {f : ℤ → α}
    (hf : ∀ k : ℤ, fwdDiff f k = 0) (k : ℤ) : f k = f 0 := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using eq_of_fwdDiff_eq_zero_nat_add hf 0 n
  · symm; simpa using eq_of_fwdDiff_eq_zero_nat_add hf (-(n : ℤ)) n

/-- Two lattice evaluations of a function with zero forward difference coincide. -/
theorem eq_of_fwdDiff_eq_zero {α : Type*} [AddGroup α] {f : ℤ → α}
    (hf : ∀ k : ℤ, fwdDiff f k = 0) (k₁ k₂ : ℤ) : f k₁ = f k₂ :=
  (eq_const_of_fwdDiff_eq_zero hf k₁).trans (eq_const_of_fwdDiff_eq_zero hf k₂).symm

/-- Order-`0` discrete jet evaluation recovers `z k`. -/
theorem discreteJet_zero {α : Type*} (z : ℤ → α) (k : ℤ) : discreteJet 0 z k 0 = z k := by simp

/-- Restricting an order-`(n + 1)` discrete jet to `ℓ.castSucc` yields the order-`n` jet at
`k`. -/
theorem discreteJet_castSucc {α : Type*} {n : ℕ} (z : ℤ → α) (k : ℤ) (ℓ : Fin (n + 1)) :
    discreteJet (n + 1) z k ℓ.castSucc = discreteJet n z k ℓ := by simp

/-- Shifting an order-`(n + 1)` discrete jet to `ℓ.succ` yields the order-`n` jet at `k + 1`. -/
theorem discreteJet_succ {α : Type*} {n : ℕ} (z : ℤ → α) (k : ℤ) (ℓ : Fin (n + 1)) :
    discreteJet (n + 1) z k ℓ.succ = discreteJet n z (k + 1) ℓ := by
  simp only [discreteJet_apply, Fin.val_succ, Nat.cast_add, Nat.cast_one]; congr 1; ring

/-- The top slot `Fin.last n` of `discreteJet n z k` equals `z (k + n)`. -/
theorem discreteJet_last {α : Type*} {n : ℕ} (z : ℤ → α) (k : ℤ) :
    discreteJet n z k (Fin.last n) = z (k + n) := by simp

/-- Post-composition commutes with discrete jet prolongation. -/
theorem discreteJet_comp {α β : Type*} (g : α → β) (n : ℕ) (z : ℤ → α) (k : ℤ) :
    discreteJet n (g ∘ z) k = g ∘ discreteJet n z k := by ext ℓ; simp

/-- Discrete jet of `shiftFwd z` at `k` equals the discrete jet of `z` at `k + 1`. -/
theorem discreteJet_shiftFwd {α : Type*} (n : ℕ) (z : ℤ → α) (k : ℤ) :
    discreteJet n (shiftFwd z) k = discreteJet n z (k + 1) := by
  ext ℓ; simp only [discreteJet_apply, shiftFwd_apply]; congr 1; ring

/-- Discrete jet of `shiftBwd z` at `k` equals the discrete jet of `z` at `k - 1`. -/
theorem discreteJet_shiftBwd {α : Type*} (n : ℕ) (z : ℤ → α) (k : ℤ) :
    discreteJet n (shiftBwd z) k = discreteJet n z (k - 1) := by
  ext ℓ; simp only [discreteJet_apply, shiftBwd_apply]; congr 1; ring

/-- Pointwise addition commutes with discrete jet prolongation. -/
theorem discreteJet_add {α : Type*} [Add α] (n : ℕ) (z w : ℤ → α) (k : ℤ) :
    discreteJet n (z + w) k = discreteJet n z k + discreteJet n w k := by ext ℓ; simp

/-- Pointwise scalar multiplication commutes with discrete jet prolongation. -/
theorem discreteJet_smul {R α : Type*} [SMul R α] (n : ℕ) (c : R) (z : ℤ → α) (k : ℤ) :
    discreteJet n (c • z) k = c • discreteJet n z k := by ext ℓ; simp

end LatticeCalculus

/-! ### 2. Higher-Order Discrete Euler–Lagrange Operator and Hamilton's Principle -/

section DiscreteEulerLagrange

private lemma hasDerivAt_update_single {d : ℕ} (x : Fin d → ℝ) (α : Fin d) :
    HasDerivAt (fun s : ℝ ↦ Function.update x α s)
      (Pi.single α (1 : ℝ) : Fin d → ℝ) (x α) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ x + (s - x α) • (Pi.single α (1 : ℝ) : Fin d → ℝ))
      (Pi.single α (1 : ℝ) : Fin d → ℝ) (x α) := by
    simpa using (((hasDerivAt_id (x α)).sub_const (x α)).smul_const
      (Pi.single α (1 : ℝ) : Fin d → ℝ)).const_add x
  have heq : (fun s : ℝ ↦ Function.update x α s) =
      fun s : ℝ ↦ x + (s - x α) • (Pi.single α (1 : ℝ) : Fin d → ℝ) := by
    ext s β; by_cases hβ : β = α <;> simp [hβ]
  rwa [heq]

private lemma update_update_eq_add_smul {n d : ℕ} (w : Fin (n + 1) → Fin d → ℝ)
    (ℓ : Fin (n + 1)) (α : Fin d) (s : ℝ) :
    Function.update w ℓ (Function.update (w ℓ) α s) =
      w + (s - w ℓ α) •
        (Pi.single ℓ (Pi.single α (1 : ℝ) : Fin d → ℝ) : Fin (n + 1) → Fin d → ℝ) := by
  ext r β; by_cases hr : r = ℓ <;> by_cases hβ : β = α <;> simp [hr, hβ]

private lemma hasDerivAt_update_update {n d : ℕ} (w : Fin (n + 1) → Fin d → ℝ)
    (ℓ : Fin (n + 1)) (α : Fin d) :
    HasDerivAt (fun s : ℝ ↦ Function.update w ℓ (Function.update (w ℓ) α s))
      (Pi.single ℓ (Pi.single α (1 : ℝ) : Fin d → ℝ) : Fin (n + 1) → Fin d → ℝ) (w ℓ α) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ w + (s - w ℓ α) •
      (Pi.single ℓ (Pi.single α (1 : ℝ) : Fin d → ℝ) : Fin (n + 1) → Fin d → ℝ))
      (Pi.single ℓ (Pi.single α (1 : ℝ) : Fin d → ℝ) : Fin (n + 1) → Fin d → ℝ) (w ℓ α) := by
    simpa using (((hasDerivAt_id (w ℓ α)).sub_const (w ℓ α)).smul_const
      (Pi.single ℓ (Pi.single α (1 : ℝ) : Fin d → ℝ) : Fin (n + 1) → Fin d → ℝ)).const_add w
  simpa only [← update_update_eq_add_smul] using hlin

private lemma eq_sum_basis_fin_pi {n d : ℕ} (v : Fin (n + 1) → Fin d → ℝ) :
    v = ∑ ℓ : Fin (n + 1), ∑ α : Fin d,
      v ℓ α • (Pi.single ℓ (Pi.single α (1 : ℝ) : Fin d → ℝ) :
        Fin (n + 1) → Fin d → ℝ) := by
  ext r β
  rw [Finset.sum_apply, Finset.sum_eq_single r]
  · simp only [Finset.sum_apply, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single β]
    · simp
    · intro α _ hα; simp [Pi.single_eq_of_ne hα.symm]
    · intro hβ; exact absurd (Finset.mem_univ β) hβ
  · intro ℓ _ hℓ; simp [Pi.single_eq_of_ne hℓ.symm]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Partial derivative of an order-`n` discrete Lagrangian `L k` with respect to coordinate `α` of
jet slot `ℓ` at `w : Fin (n + 1) → Fin d → ℝ`. -/
@[expose] noncomputable def discreteSlotPartial {n d : ℕ}
    (L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (k : ℤ) (w : Fin (n + 1) → Fin d → ℝ) (ℓ : Fin (n + 1)) (α : Fin d) : ℝ :=
  deriv (fun s ↦ L k (Function.update w ℓ (Function.update (w ℓ) α s))) (w ℓ α)

lemma discreteSlotPartial_def {n d : ℕ} (L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (k : ℤ) (w : Fin (n + 1) → Fin d → ℝ) (ℓ : Fin (n + 1)) (α : Fin d) :
    discreteSlotPartial L k w ℓ α =
      deriv (fun s ↦ L k (Function.update w ℓ (Function.update (w ℓ) α s))) (w ℓ α) := rfl

/-- Order-`n` discrete Euler–Lagrange operator
`E_α^d(L)(z)_k = ∑_{ℓ=0}^n ∂_{ℓ, α} L_{k - ℓ}(z_{k - ℓ}^{[n]})`. -/
@[expose] noncomputable def discreteEulerOp {n d : ℕ} (L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (z : ℤ → Fin d → ℝ) (k : ℤ) (α : Fin d) : ℝ :=
  ∑ ℓ : Fin (n + 1), discreteSlotPartial L (k - ℓ.1) (discreteJet n z (k - ℓ.1)) ℓ α

lemma discreteEulerOp_def {n d : ℕ} (L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (z : ℤ → Fin d → ℝ) (k : ℤ) (α : Fin d) :
    discreteEulerOp L z k α =
      ∑ ℓ : Fin (n + 1), discreteSlotPartial L (k - ℓ.1) (discreteJet n z (k - ℓ.1)) ℓ α := rfl

/-- Explicit expansion of the order-`0` discrete Euler–Lagrange operator. -/
@[simp, grind =] theorem discreteEulerOp_zero {d : ℕ}
    (L : ℤ → (Fin 1 → Fin d → ℝ) → ℝ) (z : ℤ → Fin d → ℝ) (k : ℤ) (α : Fin d) :
    discreteEulerOp (n := 0) L z k α = discreteSlotPartial L k (discreteJet 0 z k) 0 α := by
  simp [discreteEulerOp_def]

/-- Explicit expansion of the order-`1` discrete Euler–Lagrange operator. -/
theorem discreteEulerOp_one {d : ℕ} (L : ℤ → (Fin 2 → Fin d → ℝ) → ℝ)
    (z : ℤ → Fin d → ℝ) (k : ℤ) (α : Fin d) :
    discreteEulerOp (n := 1) L z k α =
      discreteSlotPartial L k (discreteJet 1 z k) 0 α +
        discreteSlotPartial L (k - 1) (discreteJet 1 z (k - 1)) 1 α := by
  simp [discreteEulerOp_def, Fin.sum_univ_two]

/-- Explicit expansion of the order-`2` discrete Euler–Lagrange operator. -/
theorem discreteEulerOp_two {d : ℕ} (L : ℤ → (Fin 3 → Fin d → ℝ) → ℝ)
    (z : ℤ → Fin d → ℝ) (k : ℤ) (α : Fin d) :
    discreteEulerOp (n := 2) L z k α =
      discreteSlotPartial L k (discreteJet 2 z k) 0 α +
        discreteSlotPartial L (k - 1) (discreteJet 2 z (k - 1)) 1 α +
        discreteSlotPartial L (k - 2) (discreteJet 2 z (k - 2)) 2 α := by
  simp [discreteEulerOp_def, Fin.sum_univ_three, add_assoc]

/-- Finite-window discrete action sum `∑ m ∈ S, L m (discreteJet n z m)` on `ℤ`. -/
@[expose] def discreteJetSum {n d : ℕ} (L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (S : Finset ℤ) (z : ℤ → Fin d → ℝ) : ℝ :=
  ∑ m ∈ S, L m (discreteJet n z m)

lemma discreteJetSum_def {n d : ℕ} (L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (S : Finset ℤ) (z : ℤ → Fin d → ℝ) :
    discreteJetSum L S z = ∑ m ∈ S, L m (discreteJet n z m) := rfl

/-- The discrete action sum over the empty window vanishes. -/
@[simp, grind =] theorem discreteJetSum_empty {n d : ℕ}
    (L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ) (z : ℤ → Fin d → ℝ) :
    discreteJetSum L ∅ z = 0 := by simp [discreteJetSum_def]

/-- When `L k` is Fréchet differentiable at `w`, `discreteSlotPartial L k w ℓ α` equals the
directional Fréchet derivative along the coordinate basis vector `Pi.single ℓ (Pi.single α 1)`. -/
theorem discreteSlotPartial_eq_fderiv {n d : ℕ} {L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ}
    {k : ℤ} {w : Fin (n + 1) → Fin d → ℝ} (hL : DifferentiableAt ℝ (L k) w)
    (ℓ : Fin (n + 1)) (α : Fin d) :
    discreteSlotPartial L k w ℓ α =
      fderiv ℝ (L k) w (Pi.single ℓ (Pi.single α (1 : ℝ) : Fin d → ℝ)) := by
  have hcurve := hasDerivAt_update_update w ℓ α
  have hL' : HasFDerivAt (L k) (fderiv ℝ (L k) w)
      (Function.update w ℓ (Function.update (w ℓ) α (w ℓ α))) := by
    simpa using hL.hasFDerivAt
  exact (hL'.comp_hasDerivAt (w ℓ α) hcurve).deriv

private lemma fderiv_apply_eq_sum_discreteSlotPartial {n d : ℕ}
    {L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ} {k : ℤ} {w : Fin (n + 1) → Fin d → ℝ}
    (hL : DifferentiableAt ℝ (L k) w) (v : Fin (n + 1) → Fin d → ℝ) :
    fderiv ℝ (L k) w v =
      ∑ ℓ : Fin (n + 1), ∑ α : Fin d, v ℓ α * discreteSlotPartial L k w ℓ α := by
  conv_lhs => rw [eq_sum_basis_fin_pi v]
  simp only [map_sum, map_smul, smul_eq_mul, discreteSlotPartial_eq_fderiv hL]

/-- Raw first variation of `discreteJetSum L S` under an arbitrary perturbation `δz`. -/
theorem hasDerivAt_discreteJetSum_raw {n d : ℕ}
    {L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ} {S : Finset ℤ}
    {z : ℤ → Fin d → ℝ} (δz : ℤ → Fin d → ℝ)
    (hL : ∀ m ∈ S, DifferentiableAt ℝ (L m) (discreteJet n z m)) :
    HasDerivAt (fun ε : ℝ ↦ discreteJetSum L S (fun i ↦ z i + ε • δz i))
      (∑ m ∈ S, ∑ ℓ : Fin (n + 1), ∑ α : Fin d,
        δz (m + ℓ.1) α * discreteSlotPartial L m (discreteJet n z m) ℓ α) 0 := by
  have hsum := HasDerivAt.fun_sum fun (m : ℤ) (hm : m ∈ S) ↦ by
    have hcurve : HasDerivAt
        (fun ε : ℝ ↦ discreteJet n (fun i ↦ z i + ε • δz i) m) (discreteJet n δz m) 0 := by
      have hlin : HasDerivAt (fun ε : ℝ ↦ discreteJet n z m + ε • discreteJet n δz m)
          (discreteJet n δz m) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (discreteJet n δz m)).const_add
          (discreteJet n z m)
      have heq : (fun ε : ℝ ↦ discreteJet n (fun i ↦ z i + ε • δz i) m) =
          (fun ε : ℝ ↦ discreteJet n z m + ε • discreteJet n δz m) := by
        ext ε ℓ α; simp [discreteJet_apply]
      rwa [heq]
    have hL' : HasFDerivAt (L m) (fderiv ℝ (L m) (discreteJet n z m))
        (discreteJet n (fun i ↦ z i + (0 : ℝ) • δz i) m) := by
      simpa using (hL m hm).hasFDerivAt
    have hcomp := hL'.comp_hasDerivAt 0 hcurve
    rwa [fderiv_apply_eq_sum_discreteSlotPartial (hL m hm)] at hcomp
  simpa [discreteJetSum_def, discreteJet_apply] using hsum

/-- First variation of `discreteJetSum L S` for any variation `δz` whose shifted stencils lie
entirely inside `S`. -/
theorem hasDerivAt_discreteJetSum {n d : ℕ}
    {L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ} {S : Finset ℤ}
    {z : ℤ → Fin d → ℝ} (δz : ℤ → Fin d → ℝ)
    (hs : ∀ k : ℤ, δz k ≠ 0 → ∀ ℓ : Fin (n + 1), k - (ℓ.1 : ℤ) ∈ S)
    (hL : ∀ m ∈ S, DifferentiableAt ℝ (L m) (discreteJet n z m)) :
    HasDerivAt (fun ε : ℝ ↦ discreteJetSum L S (fun i ↦ z i + ε • δz i))
      (∑ k ∈ S, ∑ α : Fin d, δz k α * discreteEulerOp L z k α) 0 := by
  have hraw := hasDerivAt_discreteJetSum_raw δz hL
  convert hraw using 1
  -- Step 1: Shift each slot-`ℓ` sum from `m ∈ S` to `k = m + ℓ ∈ S` via stencil containment.
  have hreidx : ∀ ℓ : Fin (n + 1),
      (∑ k ∈ S, ∑ α : Fin d,
        δz k α * discreteSlotPartial L (k - ℓ.1) (discreteJet n z (k - ℓ.1)) ℓ α) =
      (∑ m ∈ S, ∑ α : Fin d,
        δz (m + ℓ.1) α * discreteSlotPartial L m (discreteJet n z m) ℓ α) := by
    intro ℓ
    let g : ℤ → ℝ := fun k ↦
      ∑ α : Fin d, δz k α * discreteSlotPartial L (k - ℓ.1) (discreteJet n z (k - ℓ.1)) ℓ α
    have hg0 : ∀ k, δz k = 0 → g k = 0 := fun k hk ↦ by simp [g, hk]
    have himg : (∑ m ∈ S, ∑ α : Fin d,
        δz (m + ℓ.1) α * discreteSlotPartial L m (discreteJet n z m) ℓ α) =
        ∑ k ∈ S.image (· + (ℓ.1 : ℤ)), g k := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun m _ ↦ by simp [g]
      · exact fun _ _ _ _ hxy ↦ add_right_cancel hxy
    rw [himg]
    let T := S ∪ S.image (· + (ℓ.1 : ℤ))
    have hST : ∑ k ∈ S, g k = ∑ k ∈ T, g k := by
      refine Finset.sum_subset Finset.subset_union_left fun k _ hkS ↦ hg0 k ?_
      by_contra hne; exact hkS (by simpa using hs k hne 0)
    have himgT : ∑ k ∈ S.image (· + (ℓ.1 : ℤ)), g k = ∑ k ∈ T, g k := by
      refine Finset.sum_subset Finset.subset_union_right fun k _ hkimg ↦ hg0 k ?_
      by_contra hne; apply hkimg; rw [Finset.mem_image]
      exact ⟨k - (ℓ.1 : ℤ), hs k hne ℓ, by ring⟩
    exact hST.trans himgT.symm
  -- Step 2: Expand `discreteEulerOp` and exchange finite sums over `k`, `ℓ`, and `α`.
  calc
    (∑ k ∈ S, ∑ α : Fin d, δz k α * discreteEulerOp L z k α)
        = ∑ k ∈ S, ∑ α : Fin d, ∑ ℓ : Fin (n + 1),
            δz k α * discreteSlotPartial L (k - ℓ.1) (discreteJet n z (k - ℓ.1)) ℓ α := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
          rw [discreteEulerOp_def, Finset.mul_sum]
    _ = ∑ k ∈ S, ∑ ℓ : Fin (n + 1), ∑ α : Fin d,
          δz k α * discreteSlotPartial L (k - ℓ.1) (discreteJet n z (k - ℓ.1)) ℓ α :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ ℓ : Fin (n + 1), ∑ k ∈ S, ∑ α : Fin d,
          δz k α * discreteSlotPartial L (k - ℓ.1) (discreteJet n z (k - ℓ.1)) ℓ α :=
        Finset.sum_comm
    _ = ∑ ℓ : Fin (n + 1), ∑ m ∈ S, ∑ α : Fin d,
          δz (m + ℓ.1) α * discreteSlotPartial L m (discreteJet n z m) ℓ α :=
        Finset.sum_congr rfl fun ℓ _ ↦ hreidx ℓ
    _ = ∑ m ∈ S, ∑ ℓ : Fin (n + 1), ∑ α : Fin d,
          δz (m + ℓ.1) α * discreteSlotPartial L m (discreteJet n z m) ℓ α :=
        Finset.sum_comm

/-- Finite-support discrete Hamilton's principle: stationarity of `discreteJetSum L S` under all
finitely supported interior perturbations holds if and only if the order-`n` discrete
Euler–Lagrange equations `discreteEulerOp L z k α = 0` hold for every `k : ℤ` and `α : Fin d`. -/
theorem isStationary_discreteJetSum_iff_discreteEulerOp_eq_zero {n d : ℕ}
    {L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ} {z : ℤ → Fin d → ℝ}
    (hL : ∀ m : ℤ, DifferentiableAt ℝ (L m) (discreteJet n z m)) :
    (∀ (S : Finset ℤ) (δz : ℤ → Fin d → ℝ),
        (∀ k : ℤ, δz k ≠ 0 → ∀ ℓ : Fin (n + 1), k - (ℓ.1 : ℤ) ∈ S) →
        HasDerivAt (fun ε : ℝ ↦ discreteJetSum L S (fun i ↦ z i + ε • δz i)) 0 0) ↔
      (∀ (k : ℤ) (α : Fin d), discreteEulerOp L z k α = 0) := by
  classical
  constructor
  · intro hstat k α
    let S : Finset ℤ := Finset.Icc (k - n) k
    let δz : ℤ → Fin d → ℝ := fun i ↦ if i = k then Pi.single α (1 : ℝ) else 0
    have hs : ∀ j : ℤ, δz j ≠ 0 → ∀ ℓ : Fin (n + 1), j - (ℓ.1 : ℤ) ∈ S := by
      intro j hj ℓ
      have hjk : j = k := by by_contra hne; exact hj (by simp [δz, hne])
      subst hjk; rw [Finset.mem_Icc]
      have := ℓ.isLt
      omega
    have h0 := (hasDerivAt_discreteJetSum δz hs (fun m _ ↦ hL m)).unique (hstat S δz hs)
    have hkS : k ∈ S := by rw [Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single k] at h0
    · simp only [δz, ↓reduceIte] at h0
      rw [Finset.sum_eq_single α] at h0
      · simpa using h0
      · intro β _ hβα; simp [Pi.single_eq_of_ne hβα]
      · intro hα; exact absurd (Finset.mem_univ α) hα
    · intro j _ hjk; simp [δz, hjk]
    · intro hk'; exact absurd hkS hk'
  · intro hEL S δz hs
    have hderiv := hasDerivAt_discreteJetSum δz hs (fun m _ ↦ hL m)
    convert hderiv using 1; symm
    exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun α _ ↦ by simp [hEL k α]

/-- Interval-window version of discrete Hamilton's principle over `Finset.Icc a b` for variations
supported in the interior `Finset.Icc (a + n) b`. -/
theorem isStationary_discreteJetSum_Icc_iff_discreteEulerOp_eq_zero {n d : ℕ}
    {L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ} {z : ℤ → Fin d → ℝ}
    (hL : ∀ m : ℤ, DifferentiableAt ℝ (L m) (discreteJet n z m)) :
    (∀ (a b : ℤ) (δz : ℤ → Fin d → ℝ),
        (∀ k : ℤ, δz k ≠ 0 → a + n ≤ k ∧ k ≤ b) →
        HasDerivAt
          (fun ε : ℝ ↦ discreteJetSum L (Finset.Icc a b) (fun i ↦ z i + ε • δz i)) 0 0) ↔
      (∀ (k : ℤ) (α : Fin d), discreteEulerOp L z k α = 0) := by
  constructor
  · intro hstat
    refine (isStationary_discreteJetSum_iff_discreteEulerOp_eq_zero hL).mp ?_
    intro S δz hs
    classical
    by_cases hne : ∃ k : ℤ, δz k ≠ 0
    · -- Step 1: Enclose `S` in its bounding interval `[kmin, kmax]` and match first variations.
      obtain ⟨k₀, hk₀⟩ := hne
      have hkS : k₀ ∈ S := by simpa using hs k₀ hk₀ 0
      obtain ⟨kmin, _, hmin⟩ := S.exists_min_image id ⟨k₀, hkS⟩
      obtain ⟨kmax, _, hmax⟩ := S.exists_max_image id ⟨k₀, hkS⟩
      have hsub : ∀ k : ℤ, δz k ≠ 0 → kmin + n ≤ k ∧ k ≤ kmax := by
        intro k hk
        have h0 := hmax k (by simpa using hs k hk 0)
        have hn := hmin (k - n) (hs k hk (Fin.last n))
        simp only [id_eq] at h0 hn; omega
      have hderiv := hasDerivAt_discreteJetSum δz hs (fun m _ ↦ hL m)
      have hIcc := hasDerivAt_discreteJetSum (S := Finset.Icc kmin kmax) δz
        (fun k hk ℓ ↦ by
          obtain ⟨hlo, hhi⟩ := hsub k hk; rw [Finset.mem_Icc]
          have := ℓ.isLt; omega)
        (fun m _ ↦ hL m)
      have heq_sum : (∑ k ∈ S, ∑ α : Fin d, δz k α * discreteEulerOp L z k α) =
          ∑ k ∈ Finset.Icc kmin kmax, ∑ α : Fin d, δz k α * discreteEulerOp L z k α := by
        refine Finset.sum_subset (fun k hk ↦ Finset.mem_Icc.mpr ⟨hmin k hk, hmax k hk⟩)
          (fun k _ hkS ↦ Finset.sum_eq_zero fun α _ ↦ ?_)
        have hzero : δz k = 0 := by by_contra hne'; exact hkS (by simpa using hs k hne' 0)
        simp [hzero]
      -- Step 2: Transfer interval stationarity back to `S`.
      have hzero : (∑ k ∈ Finset.Icc kmin kmax,
          ∑ α : Fin d, δz k α * discreteEulerOp L z k α) = 0 :=
        hIcc.unique (hstat kmin kmax δz hsub)
      rw [← heq_sum] at hzero; rwa [hzero] at hderiv
    · push Not at hne
      have hconst : (fun ε : ℝ ↦ discreteJetSum L S (fun i ↦ z i + ε • δz i)) =
          fun _ ↦ discreteJetSum L S z := by ext ε; simp [discreteJetSum_def, hne]
      rw [hconst]; exact hasDerivAt_const 0 _
  · intro hEL a b δz hsupp
    have hs : ∀ k : ℤ, δz k ≠ 0 → ∀ ℓ : Fin (n + 1), k - (ℓ.1 : ℤ) ∈ Finset.Icc a b := by
      intro k hk ℓ; obtain ⟨hlo, hhi⟩ := hsupp k hk; rw [Finset.mem_Icc]
      have := ℓ.isLt; omega
    exact ((isStationary_discreteJetSum_iff_discreteEulerOp_eq_zero hL).mpr hEL)
      (Finset.Icc a b) δz hs

/-- For `n = 1, d = 1` and an autonomous two-point Lagrangian `Ld`, `discreteEulerOp` reduces
explicitly to `∂₂ Ld(q(k - 1), q k) + ∂₁ Ld(q k, q(k + 1))`. -/
theorem discreteEulerOp_one_scalar (Ld : ℝ → ℝ → ℝ) (q : ℤ → ℝ) (k : ℤ) :
    discreteEulerOp (n := 1) (d := 1) (fun _ w ↦ Ld (w 0 0) (w 1 0)) (fun i _ ↦ q i) k 0 =
      deriv (fun y ↦ Ld (q (k - 1)) y) (q k) + deriv (fun x ↦ Ld x (q (k + 1))) (q k) := by
  rw [discreteEulerOp_one, discreteSlotPartial_def, discreteSlotPartial_def, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg₂ deriv (funext fun s ↦ by simp) (by simp)
  · refine congrArg₂ deriv (funext fun s ↦ by simp) (by simp)

/-- Finite-window bridge between `IsScalarDiscreteEulerLagrange` (from `VariationalIntegrator`)
and `discreteEulerOp` at `n = 1, d = 1`. -/
theorem isScalarDiscreteEulerLagrange_iff_discreteEulerOp_eq_zero (Ld : ℝ → ℝ → ℝ)
    (q : ℤ → ℝ) (a : ℤ) (N : ℕ) :
    IsScalarDiscreteEulerLagrange Ld (fun i : Fin (N + 1) ↦ q (a + i.1)) ↔
      ∀ (j : Fin N), j.1 + 1 < N →
        discreteEulerOp (n := 1) (d := 1)
          (fun _ w ↦ Ld (w 0 0) (w 1 0)) (fun i _ ↦ q i) (a + j.1 + 1) 0 = 0 := by
  rw [isScalarDiscreteEulerLagrange_iff]
  refine forall₂_congr fun j hj ↦ ?_
  rw [discreteEulerOp_one_scalar]
  have h1 : a + (j.1 : ℤ) + 1 - 1 = a + (j.castSucc.1 : ℤ) := by simp [Fin.val_castSucc]
  have h2 : a + (j.1 : ℤ) + 1 = a + (j.succ.1 : ℤ) := by
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
  have h3 : a + (j.succ.1 : ℤ) + 1 = a + ((⟨j.1 + 2, by omega⟩ : Fin (N + 1)).1 : ℤ) := by
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; push_cast; ring
  rw [h1, h2, h3]

/-- Whole-line bridge: a sequence `q : ℤ → ℝ` satisfies the `n = 1, d = 1` discrete
Euler–Lagrange equation globally if and only if every finite shifted subwindow satisfies
`IsScalarDiscreteEulerLagrange`. -/
theorem forall_discreteEulerOp_one_scalar_eq_zero_iff (Ld : ℝ → ℝ → ℝ) (q : ℤ → ℝ) :
    (∀ k : ℤ, discreteEulerOp (n := 1) (d := 1)
        (fun _ w ↦ Ld (w 0 0) (w 1 0)) (fun i _ ↦ q i) k 0 = 0) ↔
      ∀ (a : ℤ) (N : ℕ),
        IsScalarDiscreteEulerLagrange Ld (fun i : Fin (N + 1) ↦ q (a + i.1)) := by
  constructor
  · intro h a N
    rw [isScalarDiscreteEulerLagrange_iff_discreteEulerOp_eq_zero]
    intro j _; exact h _
  · intro h k
    have h2 := (isScalarDiscreteEulerLagrange_iff_discreteEulerOp_eq_zero Ld q (k - 1) 2).mp
      (h (k - 1) 2) ⟨0, by decide⟩ (by decide)
    simpa using h2

end DiscreteEulerLagrange

/-! ### 3. Discrete Variational Symmetries and Arbitrary-Order Discrete Noether's Theorem -/

section DiscreteNoether

/-- A group `G` acting on `Fin d → ℝ` is a discrete variational symmetry of `L` if `L k` is
invariant under the diagonal prolonged action `w ↦ fun ℓ ↦ g • w ℓ` for every `k : ℤ`. -/
@[expose] def IsDiscreteVariationalSymmetry {n d : ℕ} (G : Type*) [Monoid G]
    [MulAction G (Fin d → ℝ)] (L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ) : Prop :=
  ∀ (g : G) (k : ℤ) (w : Fin (n + 1) → Fin d → ℝ), L k (fun ℓ ↦ g • w ℓ) = L k w

lemma isDiscreteVariationalSymmetry_def {n d : ℕ} (G : Type*) [Monoid G]
    [MulAction G (Fin d → ℝ)] (L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ) :
    IsDiscreteVariationalSymmetry G L =
      ∀ (g : G) (k : ℤ) (w : Fin (n + 1) → Fin d → ℝ), L k (fun ℓ ↦ g • w ℓ) = L k w := rfl

@[simp, grind =] lemma isDiscreteVariationalSymmetry_iff {n d : ℕ} (G : Type*) [Monoid G]
    [MulAction G (Fin d → ℝ)] {L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ} :
    IsDiscreteVariationalSymmetry G L ↔
      ∀ (g : G) (k : ℤ) (w : Fin (n + 1) → Fin d → ℝ), L k (fun ℓ ↦ g • w ℓ) = L k w := Iff.rfl

/-- Infinitesimal prolongation of a characteristic vector field `Q` applied to `L` along `z` at
lattice index `k`. -/
@[expose] noncomputable def discreteProlongVec {n d : ℕ}
    (L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (Q : ℤ → (Fin d → ℝ) → Fin d → ℝ) (z : ℤ → Fin d → ℝ) (k : ℤ) : ℝ :=
  ∑ ℓ : Fin (n + 1), ∑ α : Fin d,
    Q (k + ℓ.1) (z (k + ℓ.1)) α * discreteSlotPartial L k (discreteJet n z k) ℓ α

lemma discreteProlongVec_def {n d : ℕ} (L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (Q : ℤ → (Fin d → ℝ) → Fin d → ℝ) (z : ℤ → Fin d → ℝ) (k : ℤ) :
    discreteProlongVec L Q z k =
      ∑ ℓ : Fin (n + 1), ∑ α : Fin d,
        Q (k + ℓ.1) (z (k + ℓ.1)) α * discreteSlotPartial L k (discreteJet n z k) ℓ α := rfl

/-- The infinitesimal prolongation of the zero generator vanishes identically. -/
@[simp, grind =] theorem discreteProlongVec_zero_gen {n d : ℕ}
    (L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ) (z : ℤ → Fin d → ℝ) (k : ℤ) :
    discreteProlongVec L 0 z k = 0 := by simp [discreteProlongVec_def]

/-- General order-`n` discrete Noether current `C_k` associated with `L` and generator `Q` along
`z`. -/
@[expose] noncomputable def discreteNoetherCurrent {n d : ℕ}
    (L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (Q : ℤ → (Fin d → ℝ) → Fin d → ℝ) (z : ℤ → Fin d → ℝ) (k : ℤ) : ℝ :=
  ∑ ℓ : Fin n, ∑ j : Fin (ℓ.1 + 1), ∑ α : Fin d,
    Q (k + j.1) (z (k + j.1)) α *
      discreteSlotPartial L (k + j.1 - ℓ.1 - 1) (discreteJet n z (k + j.1 - ℓ.1 - 1)) ℓ.succ α

lemma discreteNoetherCurrent_def {n d : ℕ} (L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (Q : ℤ → (Fin d → ℝ) → Fin d → ℝ) (z : ℤ → Fin d → ℝ) (k : ℤ) :
    discreteNoetherCurrent L Q z k =
      ∑ ℓ : Fin n, ∑ j : Fin (ℓ.1 + 1), ∑ α : Fin d,
        Q (k + j.1) (z (k + j.1)) α *
          discreteSlotPartial L (k + j.1 - ℓ.1 - 1) (discreteJet n z (k + j.1 - ℓ.1 - 1))
            ℓ.succ α := rfl

/-- The order-`0` discrete Noether current vanishes identically. -/
@[simp, grind =] theorem discreteNoetherCurrent_zero {d : ℕ}
    (L : ℤ → (Fin 1 → Fin d → ℝ) → ℝ) (Q : ℤ → (Fin d → ℝ) → Fin d → ℝ)
    (z : ℤ → Fin d → ℝ) (k : ℤ) :
    discreteNoetherCurrent (n := 0) L Q z k = 0 := by simp [discreteNoetherCurrent_def]

/-- First-order (`n = 1`) specialization of the discrete Noether current:
`C_k = ∑ α, Q_k^α ∂_{1, α} L_{k - 1}(z_{k - 1}^{[1]})`. -/
theorem discreteNoetherCurrent_one {d : ℕ} (L : ℤ → (Fin 2 → Fin d → ℝ) → ℝ)
    (Q : ℤ → (Fin d → ℝ) → Fin d → ℝ) (z : ℤ → Fin d → ℝ) (k : ℤ) :
    discreteNoetherCurrent (n := 1) L Q z k =
      ∑ α : Fin d, Q k (z k) α *
        discreteSlotPartial L (k - 1) (discreteJet 1 z (k - 1)) 1 α := by
  simp [discreteNoetherCurrent_def]

/-- Second-order (`n = 2`) specialization of the discrete Noether current:
`C_k = ∑ α, (Q_k^α ∂_{1, α} L_{k-1} + Q_k^α ∂_{2, α} L_{k-2} + Q_{k+1}^α ∂_{2, α} L_{k-1})`. -/
theorem discreteNoetherCurrent_two {d : ℕ} (L : ℤ → (Fin 3 → Fin d → ℝ) → ℝ)
    (Q : ℤ → (Fin d → ℝ) → Fin d → ℝ) (z : ℤ → Fin d → ℝ) (k : ℤ) :
    discreteNoetherCurrent (n := 2) L Q z k =
      ∑ α : Fin d,
        (Q k (z k) α * discreteSlotPartial L (k - 1) (discreteJet 2 z (k - 1)) 1 α +
          Q k (z k) α * discreteSlotPartial L (k - 2) (discreteJet 2 z (k - 2)) 2 α +
          Q (k + 1) (z (k + 1)) α *
            discreteSlotPartial L (k - 1) (discreteJet 2 z (k - 1)) 2 α) := by
  rw [discreteNoetherCurrent_def, Fin.sum_univ_two]
  dsimp only [Fin.isValue, Fin.val_zero, Fin.val_one]
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hkm2 : k - 1 - 1 = k - 2 := by ring
  have hkm1 : k + 1 - 1 - 1 = k - 1 := by ring
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_zero, sub_zero, hkm2, hkm1]
  ring

private lemma sum_fin_succ_sub_sum_fin (g : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    (∑ j : Fin (m + 1), g (k + 1 + j.1)) - (∑ j : Fin (m + 1), g (k + j.1)) =
      g (k + m + 1) - g k := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hcast : ∀ j : Fin m, g (k + 1 + (j.castSucc.1 : ℤ)) = g (k + (j.succ.1 : ℤ)) := fun j ↦ by
    congr 1; simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
  have hlast : g (k + 1 + ((Fin.last m).1 : ℤ)) = g (k + m + 1) := by
    congr 1; simp only [Fin.val_last]; ring
  simp_rw [hcast, hlast]; simp only [Fin.val_zero, Nat.cast_zero, add_zero]; ring

/-- **Fundamental Telescoping Identity** for arbitrary order `n`:
`fwdDiff (discreteNoetherCurrent L Q z) k + ∑ α, Q k (z k) α * discreteEulerOp L z k α =
discreteProlongVec L Q z k`. -/
theorem fwdDiff_discreteNoetherCurrent_add {n d : ℕ}
    (L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ) (Q : ℤ → (Fin d → ℝ) → Fin d → ℝ)
    (z : ℤ → Fin d → ℝ) (k : ℤ) :
    fwdDiff (discreteNoetherCurrent L Q z) k + ∑ α : Fin d, Q k (z k) α * discreteEulerOp L z k α =
      discreteProlongVec L Q z k := by
  let f : Fin n → Fin d → ℤ → ℝ := fun ℓ α m ↦
    Q m (z m) α * discreteSlotPartial L (m - ℓ.1 - 1) (discreteJet n z (m - ℓ.1 - 1)) ℓ.succ α
  -- Step 1: Telescope the forward difference of the discrete Noether current over `j`.
  have hcur : ∀ t : ℤ, discreteNoetherCurrent L Q z t =
      ∑ ℓ : Fin n, ∑ α : Fin d, ∑ j : Fin (ℓ.1 + 1), f ℓ α (t + j.1) := fun t ↦ by
    rw [discreteNoetherCurrent_def]; exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_comm
  have hfwd : fwdDiff (discreteNoetherCurrent L Q z) k =
      ∑ ℓ : Fin n, ∑ α : Fin d, (f ℓ α (k + ℓ.1 + 1) - f ℓ α k) := by
    rw [fwdDiff_apply, hcur (k + 1), hcur k, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ sum_fin_succ_sub_sum_fin (f ℓ α) k ℓ.1
  -- Step 2: Split off the `ℓ = 0` term from the Euler–Lagrange contraction and prolongation.
  have hEL_exp : (∑ α : Fin d, Q k (z k) α * discreteEulerOp L z k α) =
      (∑ α : Fin d, Q k (z k) α * discreteSlotPartial L k (discreteJet n z k) 0 α) +
        ∑ ℓ : Fin n, ∑ α : Fin d, f ℓ α k := by
    have hsplit : ∀ α : Fin d, Q k (z k) α * discreteEulerOp L z k α =
        Q k (z k) α * discreteSlotPartial L k (discreteJet n z k) 0 α +
          ∑ ℓ : Fin n, f ℓ α k := fun α ↦ by
      rw [discreteEulerOp_def, Finset.mul_sum, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.cast_zero, sub_zero]; congr 1
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hind : k - ((ℓ.succ.1 : ℕ) : ℤ) = k - ℓ.1 - 1 := by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
      simp only [f, hind]
    simp_rw [hsplit, Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
  have hpr_exp : discreteProlongVec L Q z k =
      (∑ α : Fin d, Q k (z k) α * discreteSlotPartial L k (discreteJet n z k) 0 α) +
        ∑ ℓ : Fin n, ∑ α : Fin d, f ℓ α (k + ℓ.1 + 1) := by
    rw [discreteProlongVec_def, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero]; congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    have ha : k + ((ℓ.succ.1 : ℕ) : ℤ) = k + ℓ.1 + 1 := by
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
    have hb : k + (ℓ.1 : ℤ) + 1 - ℓ.1 - 1 = k := by ring
    simp only [f, ha, hb]
  -- Step 3: Cancel `f ℓ α k` between `ΔC_k` and the Euler–Lagrange contraction.
  have hcancel : (∑ ℓ : Fin n, ∑ α : Fin d, (f ℓ α (k + ℓ.1 + 1) - f ℓ α k)) +
      ∑ ℓ : Fin n, ∑ α : Fin d, f ℓ α k =
      ∑ ℓ : Fin n, ∑ α : Fin d, f ℓ α (k + ℓ.1 + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ sub_add_cancel _ _
  rw [hfwd, hEL_exp, hpr_exp]; linarith

/-- **Discrete Noether's Theorem** (pointwise at step `k`): if `z` solves the order-`n` discrete
Euler–Lagrange equations at `k` and the infinitesimal prolongation `discreteProlongVec L Q z k`
vanishes, then `fwdDiff (discreteNoetherCurrent L Q z) k = 0`. -/
theorem fwdDiff_discreteNoetherCurrent_eq_zero {n d : ℕ}
    {L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ} {Q : ℤ → (Fin d → ℝ) → Fin d → ℝ}
    {z : ℤ → Fin d → ℝ} {k : ℤ} (hEL : ∀ α : Fin d, discreteEulerOp L z k α = 0)
    (hinv : discreteProlongVec L Q z k = 0) :
    fwdDiff (discreteNoetherCurrent L Q z) k = 0 := by
  have htel := fwdDiff_discreteNoetherCurrent_add L Q z k
  have hsum0 : (∑ α : Fin d, Q k (z k) α * discreteEulerOp L z k α) = 0 :=
    Finset.sum_eq_zero fun α _ ↦ by simp [hEL α]
  linarith

/-- Global conservation of `discreteNoetherCurrent` on `ℤ`: along any global discrete
Euler–Lagrange solution with vanishing infinitesimal prolongation everywhere,
`discreteNoetherCurrent L Q z k = discreteNoetherCurrent L Q z 0` for all `k : ℤ`. -/
theorem discreteNoetherCurrent_eq_const {n d : ℕ}
    {L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ} {Q : ℤ → (Fin d → ℝ) → Fin d → ℝ}
    {z : ℤ → Fin d → ℝ} (hEL : ∀ (k : ℤ) (α : Fin d), discreteEulerOp L z k α = 0)
    (hinv : ∀ k : ℤ, discreteProlongVec L Q z k = 0) (k : ℤ) :
    discreteNoetherCurrent L Q z k = discreteNoetherCurrent L Q z 0 :=
  eq_const_of_fwdDiff_eq_zero
    (fun m ↦ fwdDiff_discreteNoetherCurrent_eq_zero (hEL m) (hinv m)) k

/-- Differentiating a smooth 1-parameter Lie family `γ : ℝ → G` (`γ 0 = 1`) through a
`G`-invariant discrete Lagrangian `L` annihilates the infinitesimal prolongation vector
`discreteProlongVec L Q z k`. -/
theorem discreteProlongVec_eq_zero_of_invariant {n d : ℕ} {G : Type*} [Monoid G]
    [MulAction G (Fin d → ℝ)] {L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ}
    (hsym : IsDiscreteVariationalSymmetry G L) {γ : ℝ → G} (hγ0 : γ 0 = 1)
    {Q : ℤ → (Fin d → ℝ) → Fin d → ℝ} {z : ℤ → Fin d → ℝ} {k : ℤ}
    (hL : DifferentiableAt ℝ (L k) (discreteJet n z k))
    (hQ : ∀ ℓ : Fin (n + 1),
      HasDerivAt (fun t : ℝ ↦ γ t • z (k + ℓ.1)) (Q (k + ℓ.1) (z (k + ℓ.1))) 0) :
    discreteProlongVec L Q z k = 0 := by
  let c : ℝ → Fin (n + 1) → Fin d → ℝ := fun t ℓ ↦ γ t • discreteJet n z k ℓ
  have hc0 : c 0 = discreteJet n z k := by ext ℓ α; simp [c, hγ0]
  have hc_deriv : HasDerivAt c (fun ℓ ↦ Q (k + ℓ.1) (z (k + ℓ.1))) 0 :=
    hasDerivAt_pi.mpr fun ℓ ↦ by simpa [c, discreteJet_apply] using hQ ℓ
  have hL' : HasFDerivAt (L k) (fderiv ℝ (L k) (discreteJet n z k)) (c 0) := by
    rw [hc0]; exact hL.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ L k (c t))
      (fderiv ℝ (L k) (discreteJet n z k) (fun ℓ ↦ Q (k + ℓ.1) (z (k + ℓ.1)))) 0 :=
    hL'.comp_hasDerivAt 0 hc_deriv
  have hconst : (fun t : ℝ ↦ L k (c t)) = fun _ ↦ L k (discreteJet n z k) := by
    ext t; exact hsym (γ t) k (discreteJet n z k)
  rw [hconst] at hcomp
  have hzero := hcomp.unique (hasDerivAt_const 0 (L k (discreteJet n z k)))
  rw [fderiv_apply_eq_sum_discreteSlotPartial hL] at hzero
  simpa [discreteProlongVec_def] using hzero

/-- Group-invariance form of Discrete Noether's Theorem: any `G`-invariant discrete Lagrangian
along a global Euler–Lagrange solution admits a globally conserved discrete Noether current for
every smooth 1-parameter symmetry family `γ : ℝ → G`. -/
theorem discreteNoetherCurrent_eq_const_of_invariant {n d : ℕ} {G : Type*} [Monoid G]
    [MulAction G (Fin d → ℝ)] {L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ}
    (hsym : IsDiscreteVariationalSymmetry G L) {γ : ℝ → G} (hγ0 : γ 0 = 1)
    {Q : ℤ → (Fin d → ℝ) → Fin d → ℝ} {z : ℤ → Fin d → ℝ}
    (hL : ∀ m : ℤ, DifferentiableAt ℝ (L m) (discreteJet n z m))
    (hQ : ∀ m : ℤ, HasDerivAt (fun t : ℝ ↦ γ t • z m) (Q m (z m)) 0)
    (hEL : ∀ (m : ℤ) (α : Fin d), discreteEulerOp L z m α = 0) (k : ℤ) :
    discreteNoetherCurrent L Q z k = discreteNoetherCurrent L Q z 0 :=
  discreteNoetherCurrent_eq_const hEL
    (fun m ↦ discreteProlongVec_eq_zero_of_invariant hsym hγ0 (hL m) (fun ℓ ↦ hQ (m + ℓ.1))) k

end DiscreteNoether

/-! ### 4. Discrete Moving Frames, Invariantization, and Euler–Lagrange Covariance -/

section DiscreteMovingFrames

/-- A map `ρ : ℤ → (Fin (n + 1) → X) → G` is a discrete right moving frame on an invariant domain
family `D : ℤ → Set (Fin (n + 1) → X)` if `D k` is preserved by `G` and `ρ k` is right
equivariant: `ρ k (fun ℓ ↦ g • w ℓ) = ρ k w * g⁻¹` for all `w ∈ D k`. -/
@[expose] def IsRightMovingFrameOn {n : ℕ} {G X : Type*} [Group G] [MulAction G X]
    (D : ℤ → Set (Fin (n + 1) → X)) (ρ : ℤ → (Fin (n + 1) → X) → G) : Prop :=
  (∀ (g : G) (k : ℤ) (w : Fin (n + 1) → X), w ∈ D k → (fun ℓ ↦ g • w ℓ) ∈ D k) ∧
    (∀ (g : G) (k : ℤ) (w : Fin (n + 1) → X), w ∈ D k → ρ k (fun ℓ ↦ g • w ℓ) = ρ k w * g⁻¹)

lemma isRightMovingFrameOn_def {n : ℕ} {G X : Type*} [Group G] [MulAction G X]
    (D : ℤ → Set (Fin (n + 1) → X)) (ρ : ℤ → (Fin (n + 1) → X) → G) :
    IsRightMovingFrameOn D ρ =
      ((∀ (g : G) (k : ℤ) (w : Fin (n + 1) → X), w ∈ D k → (fun ℓ ↦ g • w ℓ) ∈ D k) ∧
        (∀ (g : G) (k : ℤ) (w : Fin (n + 1) → X),
          w ∈ D k → ρ k (fun ℓ ↦ g • w ℓ) = ρ k w * g⁻¹)) := rfl

@[simp, grind =] lemma isRightMovingFrameOn_iff {n : ℕ} {G X : Type*} [Group G] [MulAction G X]
    {D : ℤ → Set (Fin (n + 1) → X)} {ρ : ℤ → (Fin (n + 1) → X) → G} :
    IsRightMovingFrameOn D ρ ↔
      (∀ (g : G) (k : ℤ) (w : Fin (n + 1) → X), w ∈ D k → (fun ℓ ↦ g • w ℓ) ∈ D k) ∧
        (∀ (g : G) (k : ℤ) (w : Fin (n + 1) → X),
          w ∈ D k → ρ k (fun ℓ ↦ g • w ℓ) = ρ k w * g⁻¹) := Iff.rfl

/-- On an invariant moving-frame domain `D`, membership in `D k` is preserved under `G`-action in
both directions. -/
theorem IsRightMovingFrameOn.smul_mem_iff {n : ℕ} {G X : Type*} [Group G] [MulAction G X]
    {D : ℤ → Set (Fin (n + 1) → X)} {ρ : ℤ → (Fin (n + 1) → X) → G}
    (hρ : IsRightMovingFrameOn D ρ) (g : G) {k : ℤ} {w : Fin (n + 1) → X} :
    (fun ℓ ↦ g • w ℓ) ∈ D k ↔ w ∈ D k := by
  refine ⟨fun h ↦ ?_, hρ.1 g k w⟩
  simpa [smul_smul] using hρ.1 g⁻¹ k (fun ℓ ↦ g • w ℓ) h

/-- Normalization property: applying the moving frame element `ρ k w` maps `w` to the identity
fiber `ρ k (fun ℓ ↦ ρ k w • w ℓ) = 1` for every `w ∈ D k`. -/
theorem IsRightMovingFrameOn.frame_smul_self {n : ℕ} {G X : Type*} [Group G] [MulAction G X]
    {D : ℤ → Set (Fin (n + 1) → X)} {ρ : ℤ → (Fin (n + 1) → X) → G}
    (hρ : IsRightMovingFrameOn D ρ) {k : ℤ} {w : Fin (n + 1) → X} (hw : w ∈ D k) :
    ρ k (fun ℓ ↦ ρ k w • w ℓ) = 1 := by
  rw [hρ.2 (ρ k w) k w hw, mul_inv_cancel]

/-- Extract a contiguous sub-jet of order `m` starting at offset `s` (`s + m ≤ n`) from an
order-`n` discrete jet. -/
@[expose] def jetSlice {n m : ℕ} {X : Type*} (s : ℕ) (hs : s + m ≤ n) (w : Fin (n + 1) → X) :
    Fin (m + 1) → X := fun ℓ ↦ w ⟨s + ℓ.1, by omega⟩

lemma jetSlice_def {n m : ℕ} {X : Type*} (s : ℕ) (hs : s + m ≤ n) (w : Fin (n + 1) → X) :
    jetSlice s hs w = fun ℓ ↦ w ⟨s + ℓ.1, by omega⟩ := rfl

@[simp, grind =] lemma jetSlice_apply {n m : ℕ} {X : Type*} (s : ℕ) (hs : s + m ≤ n)
    (w : Fin (n + 1) → X) (ℓ : Fin (m + 1)) : jetSlice s hs w ℓ = w ⟨s + ℓ.1, by omega⟩ := rfl

/-- Slicing commutes with diagonal `G`-action on discrete jets. -/
theorem jetSlice_smul {n m : ℕ} {G X : Type*} [SMul G X] (s : ℕ) (hs : s + m ≤ n) (g : G)
    (w : Fin (n + 1) → X) :
    jetSlice s hs (fun ℓ ↦ g • w ℓ) = fun ℓ ↦ g • jetSlice s hs w ℓ := rfl

/-- Slicing a trajectory jet `discreteJet n z k` at offset `s` produces
`discreteJet m z (k + s)`. -/
theorem jetSlice_discreteJet {n m : ℕ} {X : Type*} (s : ℕ) (hs : s + m ≤ n) (z : ℤ → X)
    (k : ℤ) : jetSlice s hs (discreteJet n z k) = discreteJet m z (k + s) := by
  ext ℓ; simp [add_assoc]

/-- Single-frame invariantization `invariantize ρ F k w = F k (fun ℓ ↦ ρ k w • w ℓ)`. -/
@[expose] def invariantize {n : ℕ} {G X β : Type*} [SMul G X]
    (ρ : ℤ → (Fin (n + 1) → X) → G) (F : ℤ → (Fin (n + 1) → X) → β)
    (k : ℤ) (w : Fin (n + 1) → X) : β := F k (fun ℓ ↦ ρ k w • w ℓ)

lemma invariantize_def {n : ℕ} {G X β : Type*} [SMul G X]
    (ρ : ℤ → (Fin (n + 1) → X) → G) (F : ℤ → (Fin (n + 1) → X) → β)
    (k : ℤ) (w : Fin (n + 1) → X) : invariantize ρ F k w = F k (fun ℓ ↦ ρ k w • w ℓ) := rfl

/-- Single-frame invariantization with a right moving frame is `G`-invariant on `D k`. -/
theorem invariantize_smul_eq {n : ℕ} {G X β : Type*} [Group G] [MulAction G X]
    {D : ℤ → Set (Fin (n + 1) → X)} {ρ : ℤ → (Fin (n + 1) → X) → G}
    (hρ : IsRightMovingFrameOn D ρ) (F : ℤ → (Fin (n + 1) → X) → β)
    {k : ℤ} {w : Fin (n + 1) → X} (hw : w ∈ D k) (g : G) :
    invariantize ρ F k (fun ℓ ↦ g • w ℓ) = invariantize ρ F k w := by
  simp only [invariantize_def, hρ.2 g k w hw, smul_smul, inv_mul_cancel_right]

/-- Global `G`-invariance of `invariantize ρ L` when `ρ` is a global right moving frame. -/
theorem isDiscreteVariationalSymmetry_invariantize {n d : ℕ} {G : Type*} [Group G]
    [MulAction G (Fin d → ℝ)] {ρ : ℤ → (Fin (n + 1) → Fin d → ℝ) → G}
    (hρ : IsRightMovingFrameOn (fun _ ↦ Set.univ) ρ)
    (L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ) :
    IsDiscreteVariationalSymmetry G (invariantize ρ L) :=
  fun g _ w ↦ invariantize_smul_eq hρ L (Set.mem_univ w) g

/-- Shifted-frame invariantization of an order-`n` function `F` using an order-`m` moving frame `ρ`
evaluated on the sub-jet at offset `s` (`s + m ≤ n`) and lattice time `k + s`. -/
@[expose] def invariantizeAt {n m : ℕ} {G X β : Type*} [SMul G X]
    (ρ : ℤ → (Fin (m + 1) → X) → G) (s : ℕ) (hs : s + m ≤ n)
    (F : ℤ → (Fin (n + 1) → X) → β) (k : ℤ) (w : Fin (n + 1) → X) : β :=
  F k (fun ℓ ↦ ρ (k + s) (jetSlice s hs w) • w ℓ)

lemma invariantizeAt_def {n m : ℕ} {G X β : Type*} [SMul G X]
    (ρ : ℤ → (Fin (m + 1) → X) → G) (s : ℕ) (hs : s + m ≤ n)
    (F : ℤ → (Fin (n + 1) → X) → β) (k : ℤ) (w : Fin (n + 1) → X) :
    invariantizeAt ρ s hs F k w = F k (fun ℓ ↦ ρ (k + s) (jetSlice s hs w) • w ℓ) := rfl

/-- Shifted-frame invariantization is `G`-invariant whenever `jetSlice s hs w ∈ D (k + s)`. -/
theorem invariantizeAt_smul_eq {n m : ℕ} {G X β : Type*} [Group G] [MulAction G X]
    {D : ℤ → Set (Fin (m + 1) → X)} {ρ : ℤ → (Fin (m + 1) → X) → G}
    (hρ : IsRightMovingFrameOn D ρ) (s : ℕ) (hs : s + m ≤ n)
    (F : ℤ → (Fin (n + 1) → X) → β) {k : ℤ} {w : Fin (n + 1) → X}
    (hw : jetSlice s hs w ∈ D (k + s)) (g : G) :
    invariantizeAt ρ s hs F k (fun ℓ ↦ g • w ℓ) = invariantizeAt ρ s hs F k w := by
  simp only [invariantizeAt_def, jetSlice_smul, hρ.2 g (k + s) (jetSlice s hs w) hw,
    smul_smul, inv_mul_cancel_right]

/-- Multi-frame invariantization combining `I`-indexed shifted moving-frame invariants under an
arbitrary combiner `Φ : ℤ → (I → γ) → β`. -/
@[expose] def multiInvariantize {n m : ℕ} {I G X γ β : Type*} [SMul G X]
    (ρ : ℤ → (Fin (m + 1) → X) → G) (s : I → ℕ) (hs : ∀ i, s i + m ≤ n)
    (F : I → ℤ → (Fin (n + 1) → X) → γ) (Φ : ℤ → (I → γ) → β)
    (k : ℤ) (w : Fin (n + 1) → X) : β :=
  Φ k (fun i ↦ invariantizeAt ρ (s i) (hs i) (F i) k w)

lemma multiInvariantize_def {n m : ℕ} {I G X γ β : Type*} [SMul G X]
    (ρ : ℤ → (Fin (m + 1) → X) → G) (s : I → ℕ) (hs : ∀ i, s i + m ≤ n)
    (F : I → ℤ → (Fin (n + 1) → X) → γ) (Φ : ℤ → (I → γ) → β)
    (k : ℤ) (w : Fin (n + 1) → X) :
    multiInvariantize ρ s hs F Φ k w =
      Φ k (fun i ↦ invariantizeAt ρ (s i) (hs i) (F i) k w) := rfl

/-- Multi-frame invariantization is `G`-invariant whenever every shifted sub-jet `jetSlice (s i)`
belongs to `D (k + s i)`. -/
theorem multiInvariantize_smul_eq {n m : ℕ} {I G X γ β : Type*} [Group G] [MulAction G X]
    {D : ℤ → Set (Fin (m + 1) → X)} {ρ : ℤ → (Fin (m + 1) → X) → G}
    (hρ : IsRightMovingFrameOn D ρ) (s : I → ℕ) (hs : ∀ i, s i + m ≤ n)
    (F : I → ℤ → (Fin (n + 1) → X) → γ) (Φ : ℤ → (I → γ) → β)
    {k : ℤ} {w : Fin (n + 1) → X} (hw : ∀ i, jetSlice (s i) (hs i) w ∈ D (k + s i)) (g : G) :
    multiInvariantize ρ s hs F Φ k (fun ℓ ↦ g • w ℓ) = multiInvariantize ρ s hs F Φ k w := by
  simp only [multiInvariantize_def]; congr 1; ext i
  exact invariantizeAt_smul_eq hρ (s i) (hs i) (F i) (hw i) g

/-- Global `G`-invariance of a multi-frame invariantized discrete Lagrangian on `D = univ`. -/
theorem isDiscreteVariationalSymmetry_multiInvariantize {n m d : ℕ} {I G γ : Type*}
    [Group G] [MulAction G (Fin d → ℝ)] {ρ : ℤ → (Fin (m + 1) → Fin d → ℝ) → G}
    (hρ : IsRightMovingFrameOn (fun _ ↦ Set.univ) ρ) (s : I → ℕ) (hs : ∀ i, s i + m ≤ n)
    (F : I → ℤ → (Fin (n + 1) → Fin d → ℝ) → γ) (Φ : ℤ → (I → γ) → ℝ) :
    IsDiscreteVariationalSymmetry G (multiInvariantize ρ s hs F Φ) :=
  fun g _ _ ↦ multiInvariantize_smul_eq hρ s hs F Φ (fun _ ↦ Set.mem_univ _) g

private lemma discreteSlotPartial_smul_nhds {n d : ℕ} {G : Type*} [SMul G (Fin d → ℝ)]
    {L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ} {m : ℤ} {w : Fin (n + 1) → Fin d → ℝ}
    (g : G) (ℓ : Fin (n + 1)) (α : Fin d)
    (hinv_nhds : ∀ᶠ w' in nhds w, L m (fun r ↦ g • w' r) = L m w')
    (hL : DifferentiableAt ℝ (L m) (fun r ↦ g • w r))
    (hg : DifferentiableAt ℝ (fun x : Fin d → ℝ ↦ g • x) (w ℓ)) :
    discreteSlotPartial L m w ℓ α =
      ∑ β : Fin d, (fderiv ℝ (fun x : Fin d → ℝ ↦ g • x) (w ℓ) (Pi.single α 1) β) *
        discreteSlotPartial L m (fun r ↦ g • w r) ℓ β := by
  -- Step 1: Restrict local `G`-invariance to the univariate coordinate slice at `(ℓ, α)`.
  have hcont_at : Filter.Tendsto (fun s : ℝ ↦ Function.update w ℓ (Function.update (w ℓ) α s))
      (nhds (w ℓ α)) (nhds w) := by
    simpa [ContinuousAt] using (hasDerivAt_update_update w ℓ α).continuousAt
  have heq_nhds : (fun s : ℝ ↦ L m (fun r ↦ g • Function.update w ℓ (Function.update (w ℓ) α s) r))
      =ᶠ[nhds (w ℓ α)]
      (fun s : ℝ ↦ L m (Function.update w ℓ (Function.update (w ℓ) α s))) :=
    hcont_at.eventually hinv_nhds
  -- Step 2: Differentiate the acted slice via the chain rule through `x ↦ g • x` and `L m`.
  have hg_curve : HasDerivAt (fun s : ℝ ↦ g • Function.update (w ℓ) α s)
      (fderiv ℝ (fun x : Fin d → ℝ ↦ g • x) (w ℓ) (Pi.single α 1)) (w ℓ α) := by
    have hg' : HasFDerivAt (fun x : Fin d → ℝ ↦ g • x)
        (fderiv ℝ (fun x : Fin d → ℝ ↦ g • x) (w ℓ)) (Function.update (w ℓ) α (w ℓ α)) := by
      simpa using hg.hasFDerivAt
    exact hg'.comp_hasDerivAt (w ℓ α) (hasDerivAt_update_single (w ℓ) α)
  have hupd_curve : HasDerivAt
      (fun s : ℝ ↦ Function.update (fun r ↦ g • w r) ℓ (g • Function.update (w ℓ) α s))
      (Pi.single ℓ (fderiv ℝ (fun x : Fin d → ℝ ↦ g • x) (w ℓ) (Pi.single α 1))) (w ℓ α) := by
    rw [hasDerivAt_pi]; intro r
    by_cases hr : r = ℓ
    · subst hr; simpa [Function.update_self] using hg_curve
    · simp only [Function.update_of_ne hr, Pi.single_eq_of_ne hr]
      exact hasDerivAt_const (w ℓ α) (g • w r)
  have hL' : HasFDerivAt (L m) (fderiv ℝ (L m) (fun r ↦ g • w r))
      (Function.update (fun r ↦ g • w r) ℓ (g • Function.update (w ℓ) α (w ℓ α))) := by
    simpa using hL.hasFDerivAt
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ L m (Function.update (fun r ↦ g • w r) ℓ (g • Function.update (w ℓ) α s)))
      (fderiv ℝ (L m) (fun r ↦ g • w r)
        (Pi.single ℓ (fderiv ℝ (fun x : Fin d → ℝ ↦ g • x) (w ℓ) (Pi.single α 1)))) (w ℓ α) :=
    hL'.comp_hasDerivAt (w ℓ α) hupd_curve
  -- Step 3: Expand `fderiv (L m)` in slot partials and collapse the `r`-sum to `r = ℓ`.
  have hfun_eq : (fun s : ℝ ↦ L m (fun r ↦ g • Function.update w ℓ (Function.update (w ℓ) α s) r)) =
      (fun s : ℝ ↦ L m (Function.update (fun r ↦ g • w r) ℓ (g • Function.update (w ℓ) α s))) := by
    ext s; congr 1; ext r; by_cases hr : r = ℓ <;> simp [hr]
  rw [discreteSlotPartial_def, ← heq_nhds.deriv_eq, hfun_eq, hcomp.deriv,
    fderiv_apply_eq_sum_discreteSlotPartial hL, Finset.sum_eq_single ℓ]
  · simp [Pi.single_eq_same]
  · intro r _ hr; simp [Pi.single_eq_of_ne hr]
  · intro hℓ; exact absurd (Finset.mem_univ ℓ) hℓ

/-- **Jacobian covariance of the discrete Euler–Lagrange operator** on an open `G`-invariant domain
family `D`: if `L` is `G`-invariant on `D`, `D (k - ℓ.1)` is open and contains
`discreteJet n z (k - ℓ.1)`, then `discreteEulerOp L z k α` is the Jacobian pullback of
`discreteEulerOp L (fun i ↦ g • z i) k`. -/
theorem discreteEulerOp_eq_sum_fderiv_smul_on {n d : ℕ} {G : Type*} [SMul G (Fin d → ℝ)]
    {D : ℤ → Set (Fin (n + 1) → Fin d → ℝ)} {L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ}
    (hsym : ∀ (g : G) (m : ℤ) (w : Fin (n + 1) → Fin d → ℝ),
      w ∈ D m → L m (fun ℓ ↦ g • w ℓ) = L m w)
    (hD_open : ∀ m : ℤ, IsOpen (D m)) {z : ℤ → Fin d → ℝ} {k : ℤ} (g : G)
    (hzD : ∀ ℓ : Fin (n + 1), discreteJet n z (k - ℓ.1) ∈ D (k - ℓ.1))
    (hL : ∀ ℓ : Fin (n + 1),
      DifferentiableAt ℝ (L (k - ℓ.1)) (discreteJet n (fun i ↦ g • z i) (k - ℓ.1)))
    (hg : DifferentiableAt ℝ (fun x : Fin d → ℝ ↦ g • x) (z k)) (α : Fin d) :
    discreteEulerOp L z k α =
      ∑ β : Fin d, (fderiv ℝ (fun x : Fin d → ℝ ↦ g • x) (z k) (Pi.single α 1) β) *
        discreteEulerOp L (fun i ↦ g • z i) k β := by
  rw [discreteEulerOp_def]
  have hslot : ∀ ℓ : Fin (n + 1),
      discreteSlotPartial L (k - ℓ.1) (discreteJet n z (k - ℓ.1)) ℓ α =
        ∑ β : Fin d, (fderiv ℝ (fun x : Fin d → ℝ ↦ g • x) (z k) (Pi.single α 1) β) *
          discreteSlotPartial L (k - ℓ.1) (discreteJet n (fun i ↦ g • z i) (k - ℓ.1)) ℓ β := by
    intro ℓ
    have hnhds : ∀ᶠ w' in nhds (discreteJet n z (k - ℓ.1)),
        L (k - ℓ.1) (fun r ↦ g • w' r) = L (k - ℓ.1) w' :=
      Filter.Eventually.mono ((hD_open (k - ℓ.1)).mem_nhds (hzD ℓ))
        (fun w' hw' ↦ hsym g (k - ℓ.1) w' hw')
    have hjet : (fun r ↦ g • discreteJet n z (k - ℓ.1) r) =
        discreteJet n (fun i ↦ g • z i) (k - ℓ.1) := by ext r β; simp [discreteJet_apply]
    have hL' : DifferentiableAt ℝ (L (k - ℓ.1)) (fun r ↦ g • discreteJet n z (k - ℓ.1) r) := by
      rw [hjet]; exact hL ℓ
    have hg' : DifferentiableAt ℝ (fun x : Fin d → ℝ ↦ g • x) (discreteJet n z (k - ℓ.1) ℓ) := by
      simpa [discreteJet_apply] using hg
    have hpart := discreteSlotPartial_smul_nhds g ℓ α hnhds hL' hg'
    rwa [hjet, discreteJet_apply, sub_add_cancel] at hpart
  simp_rw [hslot]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [discreteEulerOp_def, Finset.mul_sum]

/-- **Jacobian covariance of the discrete Euler–Lagrange operator** under a globally `G`-invariant
discrete Lagrangian `L`. -/
theorem discreteEulerOp_eq_sum_fderiv_smul {n d : ℕ} {G : Type*} [Monoid G]
    [MulAction G (Fin d → ℝ)] {L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ}
    (hsym : IsDiscreteVariationalSymmetry G L) {z : ℤ → Fin d → ℝ} {k : ℤ} (g : G)
    (hL : ∀ ℓ : Fin (n + 1),
      DifferentiableAt ℝ (L (k - ℓ.1)) (discreteJet n (fun i ↦ g • z i) (k - ℓ.1)))
    (hg : DifferentiableAt ℝ (fun x : Fin d → ℝ ↦ g • x) (z k)) (α : Fin d) :
    discreteEulerOp L z k α =
      ∑ β : Fin d, (fderiv ℝ (fun x : Fin d → ℝ ↦ g • x) (z k) (Pi.single α 1) β) *
        discreteEulerOp L (fun i ↦ g • z i) k β :=
  discreteEulerOp_eq_sum_fderiv_smul_on (D := fun _ ↦ Set.univ) (fun g m w _ ↦ hsym g m w)
    (fun _ ↦ isOpen_univ) g (fun _ ↦ Set.mem_univ _) hL hg α

/-- **Euler–Lagrange solution invariance** on an open `G`-invariant domain family `D`:
`fun i ↦ g • z i` solves the discrete Euler–Lagrange equations at `k` if and only if `z` does. -/
theorem discreteEulerOp_smul_eq_zero_iff_on {n d : ℕ} {G : Type*} [Group G]
    [MulAction G (Fin d → ℝ)] {D : ℤ → Set (Fin (n + 1) → Fin d → ℝ)}
    {L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ}
    (hsym : ∀ (g : G) (m : ℤ) (w : Fin (n + 1) → Fin d → ℝ),
      w ∈ D m → L m (fun ℓ ↦ g • w ℓ) = L m w)
    (hD_mem : ∀ (g : G) (m : ℤ) (w : Fin (n + 1) → Fin d → ℝ),
      w ∈ D m → (fun ℓ ↦ g • w ℓ) ∈ D m)
    (hD_open : ∀ m : ℤ, IsOpen (D m)) {z : ℤ → Fin d → ℝ} {k : ℤ} (g : G)
    (hzD : ∀ ℓ : Fin (n + 1), discreteJet n z (k - ℓ.1) ∈ D (k - ℓ.1))
    (hLz : ∀ ℓ : Fin (n + 1), DifferentiableAt ℝ (L (k - ℓ.1)) (discreteJet n z (k - ℓ.1)))
    (hLgz : ∀ ℓ : Fin (n + 1),
      DifferentiableAt ℝ (L (k - ℓ.1)) (discreteJet n (fun i ↦ g • z i) (k - ℓ.1)))
    (hg : DifferentiableAt ℝ (fun x : Fin d → ℝ ↦ g • x) (z k))
    (hginv : DifferentiableAt ℝ (fun x : Fin d → ℝ ↦ g⁻¹ • x) (g • z k)) :
    (∀ α : Fin d, discreteEulerOp L (fun i ↦ g • z i) k α = 0) ↔
      (∀ α : Fin d, discreteEulerOp L z k α = 0) := by
  constructor
  · intro hgz α
    rw [discreteEulerOp_eq_sum_fderiv_smul_on hsym hD_open g hzD hLgz hg α]
    exact Finset.sum_eq_zero fun β _ ↦ by simp [hgz β]
  · intro hz α
    have hgzD : ∀ ℓ : Fin (n + 1),
        discreteJet n (fun i ↦ g • z i) (k - ℓ.1) ∈ D (k - ℓ.1) := fun ℓ ↦ by
      have hmem := hD_mem g (k - ℓ.1) (discreteJet n z (k - ℓ.1)) (hzD ℓ)
      have hjet : (fun r ↦ g • discreteJet n z (k - ℓ.1) r) =
          discreteJet n (fun i ↦ g • z i) (k - ℓ.1) := by ext r β; simp [discreteJet_apply]
      rwa [← hjet]
    have hL_back : ∀ ℓ : Fin (n + 1),
        DifferentiableAt ℝ (L (k - ℓ.1))
          (discreteJet n (fun i ↦ g⁻¹ • (g • z i)) (k - ℓ.1)) := by simpa [smul_smul] using hLz
    rw [discreteEulerOp_eq_sum_fderiv_smul_on hsym hD_open g⁻¹ hgzD hL_back hginv α]
    exact Finset.sum_eq_zero fun β _ ↦ by simp [smul_smul, hz β]

/-- **Euler–Lagrange solution invariance** for a globally `G`-invariant discrete Lagrangian `L`:
`fun i ↦ g • z i` satisfies `discreteEulerOp L · k α = 0` for all `α` if and only if `z` does. -/
theorem discreteEulerOp_smul_eq_zero_iff {n d : ℕ} {G : Type*} [Group G]
    [MulAction G (Fin d → ℝ)] {L : ℤ → (Fin (n + 1) → Fin d → ℝ) → ℝ}
    (hsym : IsDiscreteVariationalSymmetry G L) {z : ℤ → Fin d → ℝ} {k : ℤ} (g : G)
    (hLz : ∀ ℓ : Fin (n + 1), DifferentiableAt ℝ (L (k - ℓ.1)) (discreteJet n z (k - ℓ.1)))
    (hLgz : ∀ ℓ : Fin (n + 1),
      DifferentiableAt ℝ (L (k - ℓ.1)) (discreteJet n (fun i ↦ g • z i) (k - ℓ.1)))
    (hg : DifferentiableAt ℝ (fun x : Fin d → ℝ ↦ g • x) (z k))
    (hginv : DifferentiableAt ℝ (fun x : Fin d → ℝ ↦ g⁻¹ • x) (g • z k)) :
    (∀ α : Fin d, discreteEulerOp L (fun i ↦ g • z i) k α = 0) ↔
      (∀ α : Fin d, discreteEulerOp L z k α = 0) :=
  discreteEulerOp_smul_eq_zero_iff_on (D := fun _ ↦ Set.univ) (fun g m w _ ↦ hsym g m w)
    (fun _ _ _ _ ↦ Set.mem_univ _) (fun _ ↦ isOpen_univ) g (fun _ ↦ Set.mem_univ _)
    hLz hLgz hg hginv

end DiscreteMovingFrames

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

private lemma slotPartial_secondDiff_zero (c : ℝ) (k : ℤ) (w : Fin 3 → Fin 1 → ℝ) :
    discreteSlotPartial (fun _ w ↦ (w 2 0 - 2 * w 1 0 + w 0 0) ^ 2 / 2 + c * w 0 0)
      k w 0 0 = (w 2 0 - 2 * w 1 0 + w 0 0) + c := by
  rw [discreteSlotPartial_def]
  have hfun : (fun s : ℝ ↦
      (Function.update w 0 (Function.update (w 0) 0 s) 2 0 -
        2 * Function.update w 0 (Function.update (w 0) 0 s) 1 0 +
        Function.update w 0 (Function.update (w 0) 0 s) 0 0) ^ 2 / 2 +
        c * Function.update w 0 (Function.update (w 0) 0 s) 0 0) =
      fun s ↦ (w 2 0 - 2 * w 1 0 + s) ^ 2 / 2 + c * s := by ext s; simp
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ ↦ (w 2 0 - 2 * w 1 0 + s) ^ 2 / 2 + c * s)
      ((2 * (w 2 0 - 2 * w 1 0 + w 0 0) ^ 1 * 1) / 2 + c * 1) (w 0 0) :=
    ((((hasDerivAt_id (w 0 0)).const_add (w 2 0 - 2 * w 1 0)).fun_pow 2).div_const 2).add
      ((hasDerivAt_id (w 0 0)).const_mul c)
  simpa [pow_one] using hd.deriv

private lemma slotPartial_secondDiff_one (c : ℝ) (k : ℤ) (w : Fin 3 → Fin 1 → ℝ) :
    discreteSlotPartial (fun _ w ↦ (w 2 0 - 2 * w 1 0 + w 0 0) ^ 2 / 2 + c * w 0 0)
      k w 1 0 = -2 * (w 2 0 - 2 * w 1 0 + w 0 0) := by
  rw [discreteSlotPartial_def]
  have hfun : (fun s : ℝ ↦
      (Function.update w 1 (Function.update (w 1) 0 s) 2 0 -
        2 * Function.update w 1 (Function.update (w 1) 0 s) 1 0 +
        Function.update w 1 (Function.update (w 1) 0 s) 0 0) ^ 2 / 2 +
        c * Function.update w 1 (Function.update (w 1) 0 s) 0 0) =
      fun s ↦ (w 2 0 - 2 * s + w 0 0) ^ 2 / 2 + c * w 0 0 := by ext s; simp
  rw [hfun]
  have hd_inner : HasDerivAt (fun s : ℝ ↦ w 2 0 - 2 * s + w 0 0) (-2) (w 1 0) := by
    simpa using (((hasDerivAt_id (w 1 0)).const_mul (2 : ℝ)).const_sub (w 2 0)).add_const (w 0 0)
  have hd : HasDerivAt (fun s : ℝ ↦ (w 2 0 - 2 * s + w 0 0) ^ 2 / 2 + c * w 0 0)
      ((2 * (w 2 0 - 2 * w 1 0 + w 0 0) ^ 1 * (-2)) / 2) (w 1 0) := by
    simpa using ((hd_inner.fun_pow 2).div_const 2).add_const (c * w 0 0)
  rw [hd.deriv]; ring

private lemma slotPartial_secondDiff_two (c : ℝ) (k : ℤ) (w : Fin 3 → Fin 1 → ℝ) :
    discreteSlotPartial (fun _ w ↦ (w 2 0 - 2 * w 1 0 + w 0 0) ^ 2 / 2 + c * w 0 0)
      k w 2 0 = w 2 0 - 2 * w 1 0 + w 0 0 := by
  rw [discreteSlotPartial_def]
  have hfun : (fun s : ℝ ↦
      (Function.update w 2 (Function.update (w 2) 0 s) 2 0 -
        2 * Function.update w 2 (Function.update (w 2) 0 s) 1 0 +
        Function.update w 2 (Function.update (w 2) 0 s) 0 0) ^ 2 / 2 +
        c * Function.update w 2 (Function.update (w 2) 0 s) 0 0) =
      fun s ↦ (s - 2 * w 1 0 + w 0 0) ^ 2 / 2 + c * w 0 0 := by ext s; simp
  rw [hfun]
  have hd_inner : HasDerivAt (fun s : ℝ ↦ s - 2 * w 1 0 + w 0 0) 1 (w 2 0) := by
    simpa using ((hasDerivAt_id (w 2 0)).sub_const (2 * w 1 0)).add_const (w 0 0)
  have hd : HasDerivAt (fun s : ℝ ↦ (s - 2 * w 1 0 + w 0 0) ^ 2 / 2 + c * w 0 0)
      ((2 * (w 2 0 - 2 * w 1 0 + w 0 0) ^ 1 * 1) / 2) (w 2 0) := by
    simpa using ((hd_inner.fun_pow 2).div_const 2).add_const (c * w 0 0)
  rw [hd.deriv]; ring

private lemma discreteEulerOp_secondDiff (c : ℝ) (z : ℤ → Fin 1 → ℝ) (k : ℤ) (α : Fin 1) :
    discreteEulerOp (n := 2) (d := 1)
        (fun _ w ↦ (w 2 0 - 2 * w 1 0 + w 0 0) ^ 2 / 2 + c * w 0 0) z k α =
      (z (k + 2) 0 - 2 * z (k + 1) 0 + z k 0) + c -
        2 * (z (k + 1) 0 - 2 * z k 0 + z (k - 1) 0) +
        (z k 0 - 2 * z (k - 1) 0 + z (k - 2) 0) := by
  have hα : α = 0 := Fin.eq_zero α
  subst hα
  rw [discreteEulerOp_two, slotPartial_secondDiff_zero, slotPartial_secondDiff_one,
    slotPartial_secondDiff_two]
  simp only [discreteJet_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, add_zero,
    Nat.one_mod, Nat.cast_one, Nat.mod_succ, Nat.cast_ofNat]
  ring_nf

private lemma differentiableAt_secondDiff (c : ℝ) (w : Fin 3 → Fin 1 → ℝ) :
    DifferentiableAt ℝ
      (fun w : Fin 3 → Fin 1 → ℝ ↦ (w 2 0 - 2 * w 1 0 + w 0 0) ^ 2 / 2 + c * w 0 0) w := by
  have hev : ∀ i : Fin 3, DifferentiableAt ℝ (fun u : Fin 3 → Fin 1 → ℝ ↦ u i 0) w := fun i ↦
    differentiableAt_pi.mp (differentiableAt_pi.mp (differentiableAt_id (𝕜 := ℝ)) i) 0
  have hlin : DifferentiableAt ℝ (fun u : Fin 3 → Fin 1 → ℝ ↦ u 2 0 - 2 * u 1 0 + u 0 0) w :=
    ((hev 2).sub ((hev 1).const_mul (2 : ℝ))).add (hev 0)
  have hfun : (fun u : Fin 3 → Fin 1 → ℝ ↦ (u 2 0 - 2 * u 1 0 + u 0 0) ^ 2 / 2 + c * u 0 0) =
      fun u ↦ (u 2 0 - 2 * u 1 0 + u 0 0) ^ 2 * (2 : ℝ)⁻¹ + c * u 0 0 := by
    ext u; simp [div_eq_mul_inv]
  rw [hfun]
  exact ((hlin.fun_pow 2).mul_const (2 : ℝ)⁻¹).add ((hev 0).const_mul c)

/-- Positive symmetry witness: the second-order discrete Lagrangian
`L(k, w) = (w 2 0 - 2 * w 1 0 + w 0 0)^2 / 2` is invariant under the translation action of
`Multiplicative (Fin 1 → ℝ)`. -/
theorem isDiscreteVariationalSymmetry_secondDiff :
    IsDiscreteVariationalSymmetry (Multiplicative (Fin 1 → ℝ))
      (fun (_ : ℤ) (w : Fin 3 → Fin 1 → ℝ) ↦ (w 2 0 - 2 * w 1 0 + w 0 0) ^ 2 / 2) := by
  intro g k w; simp only [← toAdd_vadd, vadd_eq_add, Pi.add_apply]; ring

/-- Positive Noether conservation witness: for `L(k, w) = (w 2 0 - 2 * w 1 0 + w 0 0)^2 / 2` and
the unit translation generator `Q ≡ 1`, any global Euler–Lagrange solution `z` has vanishing forward
difference and globally constant Noether current `discreteNoetherCurrent L Q z k`. -/
theorem discreteNoetherCurrent_secondDiff_conserved {z : ℤ → Fin 1 → ℝ}
    (hEL : ∀ (k : ℤ) (α : Fin 1),
      discreteEulerOp (n := 2) (d := 1)
        (fun _ w ↦ (w 2 0 - 2 * w 1 0 + w 0 0) ^ 2 / 2) z k α = 0) :
    let L : ℤ → (Fin 3 → Fin 1 → ℝ) → ℝ := fun _ w ↦ (w 2 0 - 2 * w 1 0 + w 0 0) ^ 2 / 2
    let Q : ℤ → (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 1
    (∀ k : ℤ, fwdDiff (discreteNoetherCurrent L Q z) k = 0) ∧
      (∀ k : ℤ, discreteNoetherCurrent L Q z k = discreteNoetherCurrent L Q z 0) := by
  intro L Q
  let γ : ℝ → Multiplicative (Fin 1 → ℝ) := fun t ↦ Multiplicative.ofAdd (fun _ ↦ t)
  have hγ0 : γ 0 = 1 := rfl
  have hQ : ∀ m : ℤ, HasDerivAt (fun t : ℝ ↦ γ t • z m) (Q m (z m)) 0 := fun m ↦ by
    rw [hasDerivAt_pi]; intro α
    have heq : (fun t : ℝ ↦ (γ t • z m) α) = fun t : ℝ ↦ t + z m α := by ext t; simp [γ]
    rw [heq]; simpa [Q] using (hasDerivAt_id (0 : ℝ)).add_const (z m α)
  have hL : ∀ m : ℤ, DifferentiableAt ℝ (L m) (discreteJet 2 z m) := fun m ↦ by
    simpa [L] using differentiableAt_secondDiff 0 (discreteJet 2 z m)
  refine ⟨fun k ↦ fwdDiff_discreteNoetherCurrent_eq_zero (hEL k)
      (discreteProlongVec_eq_zero_of_invariant isDiscreteVariationalSymmetry_secondDiff hγ0
        (hL k) (fun ℓ ↦ hQ (k + ℓ.1))),
    discreteNoetherCurrent_eq_const_of_invariant isDiscreteVariationalSymmetry_secondDiff hγ0
      hL hQ hEL⟩

/-- Concrete non-vacuity witness on a cubic solution: `z k 0 = (k : ℝ)^3` solves the fourth-order
discrete Euler–Lagrange equation of `(w 2 0 - 2 * w 1 0 + w 0 0)^2 / 2` and attains constant
discrete Noether current `-6`. -/
theorem discreteNoetherCurrent_secondDiff_cubic :
    let L : ℤ → (Fin 3 → Fin 1 → ℝ) → ℝ := fun _ w ↦ (w 2 0 - 2 * w 1 0 + w 0 0) ^ 2 / 2
    let Q : ℤ → (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let z : ℤ → Fin 1 → ℝ := fun k _ ↦ (k : ℝ) ^ 3
    (∀ (k : ℤ) (α : Fin 1), discreteEulerOp L z k α = 0) ∧
      (∀ k : ℤ, discreteNoetherCurrent L Q z k = -6) := by
  intro L Q z
  have hL_eq : L = fun _ w ↦ (w 2 0 - 2 * w 1 0 + w 0 0) ^ 2 / 2 + 0 * w 0 0 := by ext k w; ring
  have hEL : ∀ (k : ℤ) (α : Fin 1), discreteEulerOp L z k α = 0 := fun k α ↦ by
    rw [hL_eq, discreteEulerOp_secondDiff]; simp only [z]; push_cast; ring
  refine ⟨hEL, fun k ↦ ?_⟩
  rw [discreteNoetherCurrent_two, hL_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    slotPartial_secondDiff_one, slotPartial_secondDiff_two, Q, one_mul, discreteJet_apply, z,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, add_zero, Nat.one_mod, Nat.cast_one,
    Nat.mod_succ, Nat.cast_ofNat]
  push_cast; ring

/-- Negative sharpness witness: adding the non-invariant linear potential `w 0 0` breaks
`Multiplicative (Fin 1 → ℝ)` symmetry; the quartic trajectory `z k 0 = -(k : ℝ)^4 / 24` solves
the perturbed discrete Euler–Lagrange equations everywhere yet suffers unit Noether-current drift
`fwdDiff (discreteNoetherCurrent L_pert Q z) k = 1` and fails conservation. -/
theorem not_isDiscreteVariationalSymmetry_secondDiff_pert :
    let L_pert : ℤ → (Fin 3 → Fin 1 → ℝ) → ℝ :=
      fun _ w ↦ (w 2 0 - 2 * w 1 0 + w 0 0) ^ 2 / 2 + w 0 0
    let Q : ℤ → (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let z : ℤ → Fin 1 → ℝ := fun k _ ↦ -((k : ℝ) ^ 4) / 24
    ¬ IsDiscreteVariationalSymmetry (Multiplicative (Fin 1 → ℝ)) L_pert ∧
      (∀ (k : ℤ) (α : Fin 1), discreteEulerOp L_pert z k α = 0) ∧
      (∀ k : ℤ, fwdDiff (discreteNoetherCurrent L_pert Q z) k = 1) ∧
      discreteNoetherCurrent L_pert Q z 1 ≠ discreteNoetherCurrent L_pert Q z 0 := by
  intro L_pert Q z
  have hnotSym : ¬ IsDiscreteVariationalSymmetry (Multiplicative (Fin 1 → ℝ)) L_pert := by
    intro hsym; have h0 := hsym (Multiplicative.ofAdd (fun _ ↦ 1)) 0 0; norm_num [L_pert] at h0
  have hL_eq : L_pert = fun _ w ↦ (w 2 0 - 2 * w 1 0 + w 0 0) ^ 2 / 2 + 1 * w 0 0 := by
    ext k w; ring
  have hEL : ∀ (k : ℤ) (α : Fin 1), discreteEulerOp L_pert z k α = 0 := fun k α ↦ by
    rw [hL_eq, discreteEulerOp_secondDiff]; simp only [z]; push_cast; ring
  have hfwd : ∀ k : ℤ, fwdDiff (discreteNoetherCurrent L_pert Q z) k = 1 := by
    intro k
    have htel := fwdDiff_discreteNoetherCurrent_add L_pert Q z k
    have hsum0 : (∑ α : Fin 1, Q k (z k) α * discreteEulerOp L_pert z k α) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by simp [hEL k α]
    have hpr : discreteProlongVec L_pert Q z k = 1 := by
      rw [discreteProlongVec_def, Fin.sum_univ_three]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [hL_eq, slotPartial_secondDiff_zero, slotPartial_secondDiff_one,
        slotPartial_secondDiff_two]
      simp only [Q, one_mul]; ring
    linarith
  have hneq : discreteNoetherCurrent L_pert Q z 1 ≠ discreteNoetherCurrent L_pert Q z 0 := by
    have h1 := hfwd 0; rw [fwdDiff_apply, zero_add] at h1
    intro heq; rw [heq, sub_self] at h1; norm_num at h1
  exact ⟨hnotSym, hEL, hfwd, hneq⟩

/-- Moving-frame invariantization witness: for the translation action of
`Multiplicative (Fin 1 → ℝ)` on `Fin 3 → Fin 1 → ℝ`, `ρ k w := Multiplicative.ofAdd (-w 0)` is
a global discrete right moving frame that turns the non-invariant Lagrangian
`(w 2 0 - 2 * w 1 0 + w 0 0)^2 / 2 + (w 0 0)^2 / 2` into
`(w 2 0 - 2 * w 1 0 + w 0 0)^2 / 2`. -/
theorem invariantize_secondDiff_pert_witness :
    let L_quad : ℤ → (Fin 3 → Fin 1 → ℝ) → ℝ :=
      fun _ w ↦ (w 2 0 - 2 * w 1 0 + w 0 0) ^ 2 / 2 + (w 0 0) ^ 2 / 2
    let ρ : ℤ → (Fin 3 → Fin 1 → ℝ) → Multiplicative (Fin 1 → ℝ) :=
      fun _ w ↦ Multiplicative.ofAdd (-w 0)
    ¬ IsDiscreteVariationalSymmetry (Multiplicative (Fin 1 → ℝ)) L_quad ∧
      IsRightMovingFrameOn (fun _ ↦ Set.univ) ρ ∧
      invariantize ρ L_quad =
        (fun (_ : ℤ) (w : Fin 3 → Fin 1 → ℝ) ↦ (w 2 0 - 2 * w 1 0 + w 0 0) ^ 2 / 2) ∧
      IsDiscreteVariationalSymmetry (Multiplicative (Fin 1 → ℝ))
        (invariantize ρ L_quad) := by
  intro L_quad ρ
  have hnotSym : ¬ IsDiscreteVariationalSymmetry (Multiplicative (Fin 1 → ℝ)) L_quad := by
    intro hsym
    have h0 := hsym (Multiplicative.ofAdd (fun _ ↦ 1)) 0 0
    norm_num [L_quad] at h0
  have hframe : IsRightMovingFrameOn (fun _ ↦ Set.univ) ρ := by
    refine ⟨fun _ _ _ _ ↦ Set.mem_univ _, fun g k w _ ↦ ?_⟩
    apply Multiplicative.toAdd.injective; ext i; simp [ρ, ← toAdd_vadd, add_comm]
  have hinv_eq : invariantize ρ L_quad = fun _ w ↦ (w 2 0 - 2 * w 1 0 + w 0 0) ^ 2 / 2 := by
    ext k w
    simp only [invariantize_def, L_quad, ρ, ofAdd_smul, vadd_eq_add, Pi.add_apply, Pi.neg_apply,
      neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
    ring
  exact ⟨hnotSym, hframe, hinv_eq, isDiscreteVariationalSymmetry_invariantize hframe L_quad⟩

end Witnesses

end VariationalIntegrator
