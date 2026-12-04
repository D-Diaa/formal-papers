/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Variational.SmoothCutoffTrace
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Curve Jet Spaces, Higher-Order Euler–Lagrange Equations, and Noether's Theorem

Reusable arbitrary-order (`n : ℕ`) calculus of variations on 1D curve jet spaces
`J^{(n)}(ℝ^q, 1)` (`ℝ × (Fin (n + 1) → Fin q → ℝ)`): curve jet prolongations, independent- and
jet-coordinate partial derivatives, the total derivative operator `D_x` and chain rule, the
higher-order Euler–Lagrange operator `E_α(L)`, smooth extremal equations, and prolonged point
infinitesimal generators `(ξ, φ)` with Noether's conservation theorem for divergence symmetries.

Local diffeomorphism invariance of the Euler–Lagrange equations and Bessel-Hagen lifting of
divergence symmetries into strict variational symmetries are developed in
`PaperLib.Analysis.Variational.BesselHagen`.

## Main declarations

* `Variational.jetProlong`, `Variational.jetTimeDeriv`, `Variational.jetCoordDeriv`,
  `Variational.totalDerivJet`, `Variational.hasDerivAt_comp_jetProlong`: curve jet prolongations,
  partial derivatives on `J^{(n)}(ℝ^q, 1)`, total derivative, and chain rule.
* `Variational.jetEulerOp`, `Variational.jetEulerOp_one`, `Variational.jetEulerOp_two`,
  `Variational.jetAction`, `Variational.IsStationary`,
  `Variational.jetEulerOp_eq_zero_of_isStationary`,
  `Variational.isStationary_iff_jetEulerOp_eq_zero`: higher-order Euler–Lagrange operator, action
  functional, first variation along families, and smooth extremal equations.
* `Variational.jetChar`, `Variational.jetProlongCoeff`, `Variational.prolongVar`,
  `Variational.noetherBoundary`, `Variational.noetherCurrent`,
  `Variational.hasDerivAt_noetherBoundary_add_mul`,
  `Variational.noetherCurrent_const_of_divergenceSymmetry`, `Variational.noetherCurrent_one`,
  `Variational.noetherCurrent_two_scalar`: prolonged point generators, fundamental Noether
  differential identity, and Noether's theorem for divergence symmetries.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Variational

/-! ### Curve jets, partial derivatives, and total derivative -/

section CurveJets

/-- Elementary jet basis vector `e_{k, α}` in `Fin (n + 1) → Fin q → ℝ` equal to `1` at
`(k, α)` and `0` elsewhere. -/
def jetBasis {q n : ℕ} (k : Fin (n + 1)) (α : Fin q) : Fin (n + 1) → Fin q → ℝ :=
  Pi.single k (Pi.single α 1)

/-- Definitional formula for `Variational.jetBasis`. -/
theorem jetBasis_def {q n : ℕ} (k : Fin (n + 1)) (α : Fin q) :
    jetBasis k α = Pi.single k (Pi.single α 1) := rfl

@[simp, grind =]
theorem jetBasis_apply {q n : ℕ} (k j : Fin (n + 1)) (α β : Fin q) :
    jetBasis k α j β = if j = k then if β = α then 1 else 0 else 0 := by
  simp only [jetBasis, Pi.single_apply]
  split_ifs with hjk hβα
  · subst hjk hβα; simp
  · subst hjk; simp [hβα]
  · simp

/-- Decomposition of any jet vector into the elementary basis `Variational.jetBasis`. -/
theorem jet_eq_sum_smul_jetBasis {q n : ℕ} (v : Fin (n + 1) → Fin q → ℝ) :
    v = ∑ k : Fin (n + 1), ∑ α : Fin q, v k α • jetBasis k α := by
  ext j β
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, jetBasis_apply]

/-- The `n`-th order **curve jet prolongation** `j^n u(x)` sending `k : Fin (n + 1)` to the
`k`-th iterated derivative of `u : ℝ → Fin q → ℝ` at `x`. -/
def jetProlong {q : ℕ} (n : ℕ) (u : ℝ → Fin q → ℝ) (x : ℝ) : Fin (n + 1) → Fin q → ℝ :=
  fun k ↦ iteratedDeriv k.1 u x

/-- Definitional formula for `Variational.jetProlong`. -/
theorem jetProlong_def {q : ℕ} (n : ℕ) (u : ℝ → Fin q → ℝ) (x : ℝ) :
    jetProlong n u x = fun k ↦ iteratedDeriv k.1 u x := rfl

@[simp, grind =]
theorem jetProlong_apply {q : ℕ} (n : ℕ) (u : ℝ → Fin q → ℝ) (x : ℝ) (k : Fin (n + 1)) :
    jetProlong n u x k = iteratedDeriv k.1 u x := rfl

@[grind =]
theorem jetProlong_zero {q : ℕ} (n : ℕ) (u : ℝ → Fin q → ℝ) (x : ℝ) :
    jetProlong n u x 0 = u x := by
  simp [jetProlong]

/-- Coordinatewise `iteratedDeriv` of `u : ℝ → Fin q → ℝ` when `u` is `C^m` at `x`. -/
theorem iteratedDeriv_coord_eq {q : ℕ} {m : ℕ} {u : ℝ → Fin q → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ m u x) (α : Fin q) :
    iteratedDeriv m (fun t ↦ u t α) x = iteratedDeriv m u x α := by
  let π : (Fin q → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) α
  change iteratedDeriv m (π ∘ u) x = π (iteratedDeriv m u x)
  simp only [iteratedDeriv, π.iteratedFDeriv_comp_left hu le_rfl]
  rfl

/-- At a point `x` where `u` is `C^{k}`, the `(k, α)`-coordinate of `jetProlong n u x` agrees with
the scalar `k`-th iterated derivative of `t ↦ u t α`. -/
theorem jetProlong_apply_coord {q : ℕ} (n : ℕ) {u : ℝ → Fin q → ℝ} {x : ℝ} {k : Fin (n + 1)}
    (hu : ContDiffAt ℝ k.1 u x) (α : Fin q) :
    jetProlong n u x k α = iteratedDeriv k.1 (fun t ↦ u t α) x :=
  (iteratedDeriv_coord_eq hu α).symm

/-- If two curves agree on a neighborhood of `x`, their jet prolongations agree at `x`. -/
theorem jetProlong_congr_of_eventuallyEq {q : ℕ} (n : ℕ) {u v : ℝ → Fin q → ℝ} {x : ℝ}
    (huv : u =ᶠ[𝓝 x] v) : jetProlong n u x = jetProlong n v x := by
  ext k α
  exact congrFun ((huv.iteratedDeriv k.1).eq_of_nhds) α

/-- Regularity of `iteratedDeriv k f` from `ContDiffAt ℝ (m + k) f x`. -/
theorem contDiffAt_iteratedDeriv_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ} {m k : ℕ} (hf : ContDiffAt ℝ (m + k : ℕ) f x) :
    ContDiffAt ℝ m (iteratedDeriv k f) x := by
  have h1 : ContDiffAt ℝ m (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).symm
      (iteratedFDeriv ℝ k f x) :=
    ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).symm.contDiff).contDiffAt
  have h2 : ContDiffAt ℝ m (iteratedFDeriv ℝ k f) x :=
    hf.iteratedFDeriv_right (by exact_mod_cast le_rfl)
  simpa only [iteratedDeriv_eq_equiv_comp] using h1.comp x h2

/-- If `u` is `C^{m + n}` at `x`, then `t ↦ jetProlong n u t` is `C^m` at `x`. -/
theorem contDiffAt_jetProlong {q : ℕ} (n : ℕ) {u : ℝ → Fin q → ℝ} {x : ℝ} {m : ℕ}
    (hu : ContDiffAt ℝ (m + n : ℕ) u x) :
    ContDiffAt ℝ m (fun t ↦ jetProlong n u t) x := by
  rw [contDiffAt_pi]
  intro k
  refine contDiffAt_iteratedDeriv_of_contDiffAt (hf := hu.of_le ?_)
  exact_mod_cast Nat.add_le_add_left (Nat.le_of_lt_succ k.2) m

/-- If `u` is `C^n` at `x`, then `t ↦ jetProlong n u t` is continuous at `x`. -/
theorem continuousAt_jetProlong {q : ℕ} (n : ℕ) {u : ℝ → Fin q → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ n u x) :
    ContinuousAt (fun t ↦ jetProlong n u t) x :=
  (contDiffAt_jetProlong n (m := 0) (by simpa using hu)).continuousAt

/-- If `u` is `C^{n + 1}` at `x`, then `t ↦ jetProlong n u t` has derivative
`fun k ↦ iteratedDeriv (k.1 + 1) u x` at `x`. -/
theorem hasDerivAt_jetProlong {q : ℕ} (n : ℕ) {u : ℝ → Fin q → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) u x) :
    HasDerivAt (fun t ↦ jetProlong n u t) (fun k ↦ iteratedDeriv (k.1 + 1) u x) x := by
  rw [hasDerivAt_pi]
  intro k
  have hk1 : ContDiffAt ℝ (1 + k.1 : ℕ) u x :=
    hu.of_le (by exact_mod_cast show 1 + k.1 ≤ n + 1 by omega)
  have hd : DifferentiableAt ℝ (iteratedDeriv k.1 u) x :=
    (contDiffAt_iteratedDeriv_of_contDiffAt (m := 1) hk1).differentiableAt one_ne_zero
  simpa only [jetProlong_apply, ← iteratedDeriv_succ] using hd.hasDerivAt

/-- Partial derivative `∂F/∂x (x, z)` of `F : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ` with respect
to the independent variable `x`. -/
def jetTimeDeriv {q n : ℕ} (F : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ) (x : ℝ)
    (z : Fin (n + 1) → Fin q → ℝ) : ℝ :=
  deriv (fun t ↦ F (t, z)) x

/-- Definitional formula for `Variational.jetTimeDeriv`. -/
theorem jetTimeDeriv_def {q n : ℕ} (F : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ) (x : ℝ)
    (z : Fin (n + 1) → Fin q → ℝ) :
    jetTimeDeriv F x z = deriv (fun t ↦ F (t, z)) x := rfl

/-- Constant functions have zero `jetTimeDeriv`. -/
theorem jetTimeDeriv_const {q n : ℕ} (c x : ℝ) (z : Fin (n + 1) → Fin q → ℝ) :
    jetTimeDeriv (fun _ : ℝ × (Fin (n + 1) → Fin q → ℝ) ↦ c) x z = 0 := by
  simp [jetTimeDeriv]

@[simp, grind =]
theorem jetTimeDeriv_zero {q n : ℕ} (x : ℝ) (z : Fin (n + 1) → Fin q → ℝ) :
    jetTimeDeriv (0 : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ) x z = 0 := by
  simp [jetTimeDeriv]

/-- At a point of Fréchet differentiability of `F`, `jetTimeDeriv F x z = fderiv ℝ F (x, z) (1, 0)`.
-/
theorem jetTimeDeriv_eq_fderiv {q n : ℕ} {F : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {x : ℝ}
    {z : Fin (n + 1) → Fin q → ℝ} (hF : DifferentiableAt ℝ F (x, z)) :
    jetTimeDeriv F x z = fderiv ℝ F (x, z) (1, 0) :=
  (hF.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x z))).deriv

/-- Partial derivative `∂F/∂u^α_{x^k} (x, z)` of `F : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ` with
respect to the `(k, α)`-jet coordinate. -/
def jetCoordDeriv {q n : ℕ} (F : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ) (x : ℝ)
    (z : Fin (n + 1) → Fin q → ℝ) (k : Fin (n + 1)) (α : Fin q) : ℝ :=
  fderiv ℝ (fun w ↦ F (x, w)) z (jetBasis k α)

/-- Definitional formula for `Variational.jetCoordDeriv`. -/
theorem jetCoordDeriv_def {q n : ℕ} (F : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ) (x : ℝ)
    (z : Fin (n + 1) → Fin q → ℝ) (k : Fin (n + 1)) (α : Fin q) :
    jetCoordDeriv F x z k α = fderiv ℝ (fun w ↦ F (x, w)) z (jetBasis k α) := rfl

/-- Constant functions have zero `jetCoordDeriv`. -/
theorem jetCoordDeriv_const {q n : ℕ} (c x : ℝ) (z : Fin (n + 1) → Fin q → ℝ)
    (k : Fin (n + 1)) (α : Fin q) :
    jetCoordDeriv (fun _ : ℝ × (Fin (n + 1) → Fin q → ℝ) ↦ c) x z k α = 0 := by
  simp [jetCoordDeriv]

@[simp, grind =]
theorem jetCoordDeriv_zero {q n : ℕ} (x : ℝ) (z : Fin (n + 1) → Fin q → ℝ)
    (k : Fin (n + 1)) (α : Fin q) :
    jetCoordDeriv (0 : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ) x z k α = 0 := by
  simp [jetCoordDeriv]

/-- At a point of Fréchet differentiability of `F`,
`jetCoordDeriv F x z k α = fderiv ℝ F (x, z) (0, jetBasis k α)`. -/
theorem jetCoordDeriv_eq_fderiv {q n : ℕ} {F : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {x : ℝ}
    {z : Fin (n + 1) → Fin q → ℝ} (k : Fin (n + 1)) (α : Fin q)
    (hF : DifferentiableAt ℝ F (x, z)) :
    jetCoordDeriv F x z k α = fderiv ℝ F (x, z) (0, jetBasis k α) := by
  have h := (hF.hasFDerivAt.comp z ((hasFDerivAt_const x z).prodMk (hasFDerivAt_id z))).fderiv
  have h' : fderiv ℝ (fun w ↦ F (x, w)) z =
      (fderiv ℝ F (x, z)).comp ((0 : (Fin (n + 1) → Fin q → ℝ) →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ (Fin (n + 1) → Fin q → ℝ))) := h
  simp [jetCoordDeriv, h']

/-- If `F` is `C^{m + 1}` at `(x, g x)` and `g` is `C^m` at `x`, then
`t ↦ jetCoordDeriv F t (g t) k α` is `C^m` at `x`. -/
theorem contDiffAt_jetCoordDeriv_comp {q n m : ℕ}
    {F : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {g : ℝ → Fin (n + 1) → Fin q → ℝ} {x : ℝ}
    (hF : ContDiffAt ℝ (m + 1 : ℕ) F (x, g x)) (hg : ContDiffAt ℝ m g x)
    (k : Fin (n + 1)) (α : Fin q) :
    ContDiffAt ℝ m (fun t ↦ jetCoordDeriv F t (g t) k α) x := by
  have hf : ContDiffAt ℝ (m + 1 : ℕ) (Function.uncurry fun t w ↦ F (t, w)) (x, g x) := hF
  exact (hf.fderiv hg le_rfl).clm_apply contDiffAt_const

/-- The **total derivative operator** `D_x F` on `J^{(n + 1)}(ℝ^q, 1)` evaluated at
`(x, z) : ℝ × (Fin (n + 2) → Fin q → ℝ)`. -/
def totalDerivJet {q n : ℕ} (F : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ) (x : ℝ)
    (z : Fin (n + 2) → Fin q → ℝ) : ℝ :=
  jetTimeDeriv F x (fun k ↦ z k.castSucc) +
    ∑ k : Fin (n + 1), ∑ α : Fin q,
      z k.succ α * jetCoordDeriv F x (fun k ↦ z k.castSucc) k α

/-- Definitional formula for `Variational.totalDerivJet`. -/
theorem totalDerivJet_def {q n : ℕ} (F : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ) (x : ℝ)
    (z : Fin (n + 2) → Fin q → ℝ) :
    totalDerivJet F x z =
      jetTimeDeriv F x (fun k ↦ z k.castSucc) +
        ∑ k : Fin (n + 1), ∑ α : Fin q,
          z k.succ α * jetCoordDeriv F x (fun k ↦ z k.castSucc) k α := rfl

/-- **Total derivative chain rule along a prolonged curve.** If `u` is `C^{n + 1}` at `x` and `F`
is differentiable at `(x, jetProlong n u x)`, then `t ↦ F (t, jetProlong n u t)` has derivative
`totalDerivJet F x (jetProlong (n + 1) u x)` at `x`. -/
theorem hasDerivAt_comp_jetProlong {q n : ℕ}
    {F : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {u : ℝ → Fin q → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) u x) (hF : DifferentiableAt ℝ F (x, jetProlong n u x)) :
    HasDerivAt (fun t ↦ F (t, jetProlong n u t))
      (totalDerivJet F x (jetProlong (n + 1) u x)) x := by
  have hγ : HasDerivAt (fun t ↦ (t, jetProlong n u t))
      (1, fun k : Fin (n + 1) ↦ iteratedDeriv (k.1 + 1) u x) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_jetProlong n hu)
  refine (hF.hasFDerivAt.comp_hasDerivAt x hγ).congr_deriv ?_
  have hsplit : (1, fun k : Fin (n + 1) ↦ iteratedDeriv (k.1 + 1) u x) =
      ((1 : ℝ), (0 : Fin (n + 1) → Fin q → ℝ)) +
        ((0 : ℝ), fun k : Fin (n + 1) ↦ iteratedDeriv (k.1 + 1) u x) := by ext <;> simp
  rw [hsplit, map_add, ← jetTimeDeriv_eq_fderiv hF, totalDerivJet_def]
  congr 1
  rw [jet_eq_sum_smul_jetBasis (fun k : Fin (n + 1) ↦ iteratedDeriv (k.1 + 1) u x)]
  have hpair : ((0 : ℝ), ∑ k : Fin (n + 1), ∑ α : Fin q,
        iteratedDeriv (k.1 + 1) u x α • jetBasis k α) =
      ∑ k : Fin (n + 1), ∑ α : Fin q,
        iteratedDeriv (k.1 + 1) u x α • ((0 : ℝ), jetBasis k α) := by
    ext <;> simp [Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
  rw [hpair, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← jetCoordDeriv_eq_fderiv _ _ hF]
  have hcast : (fun j : Fin (n + 1) ↦ jetProlong (n + 1) u x j.castSucc) = jetProlong n u x := by
    ext j β; simp [jetProlong_apply, Fin.val_castSucc]
  rw [hcast, jetProlong_apply, Fin.val_succ]

/-- Derivative formula corresponding to `Variational.hasDerivAt_comp_jetProlong`. -/
theorem deriv_comp_jetProlong {q n : ℕ}
    {F : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {u : ℝ → Fin q → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) u x) (hF : DifferentiableAt ℝ F (x, jetProlong n u x)) :
    deriv (fun t ↦ F (t, jetProlong n u t)) x = totalDerivJet F x (jetProlong (n + 1) u x) :=
  (hasDerivAt_comp_jetProlong hu hF).deriv

end CurveJets

/-! ### Higher-order Euler–Lagrange operator and smooth extremals -/

section EulerLagrange

/-- The `α`-th **Euler–Lagrange expression** `E_α(L)[u](x)` of an `n`-th order Lagrangian
`L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ` along `u` at `x`. -/
def jetEulerOp {q n : ℕ} (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ) (u : ℝ → Fin q → ℝ)
    (x : ℝ) (α : Fin q) : ℝ :=
  ∑ k : Fin (n + 1),
    (-1 : ℝ) ^ k.1 * iteratedDeriv k.1 (fun t ↦ jetCoordDeriv L t (jetProlong n u t) k α) x

/-- Definitional formula for `Variational.jetEulerOp`. -/
theorem jetEulerOp_def {q n : ℕ} (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ) (u : ℝ → Fin q → ℝ)
    (x : ℝ) (α : Fin q) :
    jetEulerOp L u x α = ∑ k : Fin (n + 1),
      (-1 : ℝ) ^ k.1 * iteratedDeriv k.1 (fun t ↦ jetCoordDeriv L t (jetProlong n u t) k α) x :=
  rfl

/-- Closed form of `Variational.jetEulerOp` at order `n = 0`. -/
@[simp, grind =]
theorem jetEulerOp_zero {q : ℕ} (L : ℝ × (Fin 1 → Fin q → ℝ) → ℝ) (u : ℝ → Fin q → ℝ)
    (x : ℝ) (α : Fin q) :
    jetEulerOp L u x α = jetCoordDeriv L x (jetProlong 0 u x) 0 α := by
  simp [jetEulerOp]

/-- Closed form of `Variational.jetEulerOp` at order `n = 1`. -/
theorem jetEulerOp_one {q : ℕ} (L : ℝ × (Fin 2 → Fin q → ℝ) → ℝ) (u : ℝ → Fin q → ℝ)
    (x : ℝ) (α : Fin q) :
    jetEulerOp L u x α =
      jetCoordDeriv L x (jetProlong 1 u x) 0 α -
        deriv (fun t ↦ jetCoordDeriv L t (jetProlong 1 u t) 1 α) x := by
  simp [jetEulerOp, Fin.sum_univ_two, sub_eq_add_neg]

/-- Closed form of `Variational.jetEulerOp` at order `n = 2`. -/
theorem jetEulerOp_two {q : ℕ} (L : ℝ × (Fin 3 → Fin q → ℝ) → ℝ) (u : ℝ → Fin q → ℝ)
    (x : ℝ) (α : Fin q) :
    jetEulerOp L u x α =
      jetCoordDeriv L x (jetProlong 2 u x) 0 α -
        deriv (fun t ↦ jetCoordDeriv L t (jetProlong 2 u t) 1 α) x +
        deriv (deriv (fun t ↦ jetCoordDeriv L t (jetProlong 2 u t) 2 α)) x := by
  rw [jetEulerOp_def, Fin.sum_univ_three]
  simp [iteratedDeriv_succ, sub_eq_add_neg]

/-- Continuity of `t ↦ jetEulerOp L u t α` at `x` when `u` is `C^{2n}` at `x` and `L` is
`C^{n + 1}` at `(x, jetProlong n u x)`. -/
theorem continuousAt_jetEulerOp {q n : ℕ} {L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ}
    {u : ℝ → Fin q → ℝ} {x : ℝ} (hu : ContDiffAt ℝ (2 * n : ℕ) u x)
    (hL : ContDiffAt ℝ (n + 1 : ℕ) L (x, jetProlong n u x)) (α : Fin q) :
    ContinuousAt (fun t ↦ jetEulerOp L u t α) x := by
  have hsum : ∀ s : Finset (Fin (n + 1)),
      ContinuousAt (fun t ↦ ∑ k ∈ s, (-1 : ℝ) ^ k.1 *
        iteratedDeriv k.1 (fun r ↦ jetCoordDeriv L r (jetProlong n u r) k α) t) x := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuousAt_const]
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      refine ContinuousAt.fun_add (continuousAt_const.mul ?_) ih
      have hjet : ContDiffAt ℝ k.1 (fun t ↦ jetProlong n u t) x :=
        contDiffAt_jetProlong n (hu.of_le (by exact_mod_cast show k.1 + n ≤ 2 * n by omega))
      have hL_k : ContDiffAt ℝ (k.1 + 1 : ℕ) L (x, jetProlong n u x) :=
        hL.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ k.2))
      exact (contDiffAt_iteratedDeriv_of_contDiffAt (m := 0)
        (by simpa using contDiffAt_jetCoordDeriv_comp hL_k hjet k α)).continuousAt
  exact hsum Finset.univ

/-- The **jet Lagrangian action** `∫ t in a..b, L (t, jetProlong n u t)`. -/
def jetAction {q n : ℕ} (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ) (u : ℝ → Fin q → ℝ)
    (a b : ℝ) : ℝ :=
  ∫ t in a..b, L (t, jetProlong n u t)

/-- Definitional formula for `Variational.jetAction`. -/
theorem jetAction_def {q n : ℕ} (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ) (u : ℝ → Fin q → ℝ)
    (a b : ℝ) :
    jetAction L u a b = ∫ t in a..b, L (t, jetProlong n u t) := rfl

@[simp, grind =]
theorem jetAction_same {q n : ℕ} (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ) (u : ℝ → Fin q → ℝ)
    (a : ℝ) : jetAction L u a a = 0 :=
  intervalIntegral.integral_same

theorem jetAction_symm {q n : ℕ} (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ) (u : ℝ → Fin q → ℝ)
    (a b : ℝ) : jetAction L u b a = -jetAction L u a b :=
  intervalIntegral.integral_symm a b

@[simp, grind =]
theorem jetAction_zero_left {q n : ℕ} (u : ℝ → Fin q → ℝ) (a b : ℝ) :
    jetAction (0 : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ) u a b = 0 :=
  intervalIntegral.integral_zero

/-- A curve `u : ℝ → Fin q → ℝ` is **stationary** for an `n`-th order Lagrangian `L` on
`(a, b)` if for every smooth compactly supported variation `η` with `tsupport η ⊆ Ioo a b`,
`ε ↦ jetAction L (fun t ↦ u t + ε • η t) a b` has derivative `0` at `ε = 0`. -/
def IsStationary {q n : ℕ} (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ) (u : ℝ → Fin q → ℝ)
    (a b : ℝ) : Prop :=
  ∀ η : ℝ → Fin q → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo a b →
    HasDerivAt (fun ε : ℝ ↦ jetAction L (fun t ↦ u t + ε • η t) a b) 0 0

/-- Unfolding characterization of `Variational.IsStationary`. -/
theorem isStationary_iff {q n : ℕ} (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ)
    (u : ℝ → Fin q → ℝ) (a b : ℝ) :
    IsStationary L u a b ↔
      ∀ η : ℝ → Fin q → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo a b →
        HasDerivAt (fun ε : ℝ ↦ jetAction L (fun t ↦ u t + ε • η t) a b) 0 0 :=
  Iff.rfl

/-- A two-parameter `C^{m + k}` family `F` has `C^m` `k`-th spatial derivative
`(ε, s) ↦ iteratedDeriv k (F ε) s`. -/
theorem contDiffAt_iteratedDeriv_family {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k m : ℕ) {F : ℝ → ℝ → E} {ε s : ℝ}
    (hF : ContDiffAt ℝ ↑(m + k) F.uncurry (ε, s)) :
    ContDiffAt ℝ m (fun p : ℝ × ℝ ↦ iteratedDeriv k (F p.1) p.2) (ε, s) := by
  induction k generalizing F m ε s with
  | zero => exact hF
  | succ k ih =>
    let G : ℝ → ℝ → E := fun a b ↦ deriv (F a) b
    have hF' : ContDiffAt ℝ ↑(m + k + 1) F.uncurry (ε, s) := by
      simpa [Nat.add_assoc] using hF
    have hne : ((m + k + 1 : ℕ) : ℕ∞ω) ≠ ∞ := fun h ↦
      ENat.natCast_ne_top _ (WithTop.coe_inj.1 h)
    have hG_eq : G.uncurry =ᶠ[𝓝 (ε, s)] fun p : ℝ × ℝ ↦ fderiv ℝ F.uncurry p (0, 1) := by
      filter_upwards [hF'.eventually hne] with p hp
      have hpd := hp.differentiableAt (by exact_mod_cast Nat.succ_ne_zero (m + k))
      exact (hpd.hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
    have hG_cd : ContDiffAt ℝ ↑(m + k) G.uncurry (ε, s) := by
      have hfderiv : ContDiffAt ℝ ↑(m + k)
          (fun p : ℝ × ℝ ↦ fderiv ℝ F.uncurry p (0, 1)) (ε, s) :=
        (hF'.fderiv_right (by norm_cast)).clm_apply contDiffAt_const
      exact hfderiv.congr_of_eventuallyEq hG_eq
    have hEq : (fun p : ℝ × ℝ ↦ iteratedDeriv (k + 1) (F p.1) p.2) =
        fun p : ℝ × ℝ ↦ iteratedDeriv k (G p.1) p.2 := by
      ext p; simp [G, iteratedDeriv_succ']
    rw [hEq]
    exact ih m hG_cd

private theorem hasDerivAt_iteratedDeriv_family {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) {F : ℝ → ℝ → E} {ε₀ s₀ : ℝ}
    (hF : ContDiffAt ℝ ↑(k + 1) F.uncurry (ε₀, s₀)) :
    HasDerivAt (fun ε ↦ iteratedDeriv k (F ε) s₀)
      (iteratedDeriv k (fun s ↦ deriv (fun ε ↦ F ε s) ε₀) s₀) ε₀ := by
  induction k generalizing F s₀ with
  | zero =>
    have hFd : DifferentiableAt ℝ (fun ε ↦ F ε s₀) ε₀ :=
      (hF.comp ε₀ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
    simpa [iteratedDeriv_zero] using hFd.hasDerivAt
  | succ k ih =>
    let G : ℝ → ℝ → E := fun ε s ↦ deriv (F ε) s
    have hF' : ContDiffAt ℝ ↑(k + 2) F.uncurry (ε₀, s₀) := hF
    have hne : ((k + 2 : ℕ) : ℕ∞ω) ≠ ∞ := fun h ↦
      ENat.natCast_ne_top _ (WithTop.coe_inj.1 h)
    have hG_eq : G.uncurry =ᶠ[𝓝 (ε₀, s₀)] fun p : ℝ × ℝ ↦ fderiv ℝ F.uncurry p (0, 1) := by
      filter_upwards [hF'.eventually hne] with p hp
      have hpd := hp.differentiableAt (by exact_mod_cast Nat.succ_ne_zero (k + 1))
      exact (hpd.hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
    have hG_cd : ContDiffAt ℝ ↑(k + 1) G.uncurry (ε₀, s₀) := by
      have hfderiv : ContDiffAt ℝ ↑(k + 1)
          (fun p : ℝ × ℝ ↦ fderiv ℝ F.uncurry p (0, 1)) (ε₀, s₀) :=
        (hF'.fderiv_right (by norm_cast)).clm_apply contDiffAt_const
      exact hfderiv.congr_of_eventuallyEq hG_eq
    have hsym : (fun s ↦ deriv (fun ε ↦ G ε s) ε₀) =ᶠ[𝓝 s₀]
        deriv (fun s ↦ deriv (fun ε ↦ F ε s) ε₀) := by
      have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (ε₀, s₀), ContDiffAt ℝ 2 F.uncurry p :=
        (hF'.of_le (by exact_mod_cast (by omega : 2 ≤ k + 2))).eventually (by simp)
      have hs_nhds : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ 2 F.uncurry (ε₀, s) :=
        (continuousAt_const.prodMk continuousAt_id).eventually h2
      have hfderiv_1 : ∀ᶠ s in 𝓝 s₀,
          deriv (fun ε ↦ F ε s) ε₀ = fderiv ℝ F.uncurry (ε₀, s) (1, 0) := by
        filter_upwards [hs_nhds] with s hs
        exact ((hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt ε₀
          ((hasDerivAt_id ε₀).prodMk (hasDerivAt_const ε₀ s))).deriv
      have hfderiv_G : ∀ᶠ s in 𝓝 s₀,
          deriv (fun ε ↦ G ε s) ε₀ =
            fderiv ℝ (fderiv ℝ F.uncurry) (ε₀, s) (1, 0) (0, 1) := by
        have hG_line : ∀ᶠ s in 𝓝 s₀,
            (fun ε ↦ G ε s) =ᶠ[𝓝 ε₀] (fun ε ↦ fderiv ℝ F.uncurry (ε, s) (0, 1)) := by
          filter_upwards [hs_nhds] with s hs
          have hsub : G.uncurry =ᶠ[𝓝 (ε₀, s)] fun p : ℝ × ℝ ↦ fderiv ℝ F.uncurry p (0, 1) := by
            filter_upwards [hs.eventually (by simp)] with p hp
            exact ((hp.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt p.2
              ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
          exact (continuousAt_id.prodMk continuousAt_const).eventually hsub
        filter_upwards [hs_nhds, hG_line] with s hs hline
        rw [hline.deriv_eq]
        have hd1 : DifferentiableAt ℝ (fderiv ℝ F.uncurry) (ε₀, s) :=
          (hs.fderiv_right (by norm_num)).differentiableAt one_ne_zero
        have hd2 : HasDerivAt (fun ε ↦ fderiv ℝ F.uncurry (ε, s))
            (fderiv ℝ (fderiv ℝ F.uncurry) (ε₀, s) (1, 0)) ε₀ :=
          hd1.hasFDerivAt.comp_hasDerivAt ε₀ ((hasDerivAt_id ε₀).prodMk (hasDerivAt_const ε₀ s))
        simpa using (hd2.clm_apply (hasDerivAt_const ε₀ ((0 : ℝ), (1 : ℝ)))).deriv
      filter_upwards [hs_nhds, hfderiv_G, EventuallyEq.deriv hfderiv_1] with s hs hG_s hF_s
      rw [hG_s, hF_s]
      have hd1 : DifferentiableAt ℝ (fderiv ℝ F.uncurry) (ε₀, s) :=
        (hs.fderiv_right (by norm_num)).differentiableAt one_ne_zero
      have hd2 : HasDerivAt (fun r ↦ fderiv ℝ F.uncurry (ε₀, r))
          (fderiv ℝ (fderiv ℝ F.uncurry) (ε₀, s) (0, 1)) s :=
        hd1.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s ε₀).prodMk (hasDerivAt_id s))
      have hR : deriv (fun r ↦ fderiv ℝ F.uncurry (ε₀, r) (1, 0)) s =
          fderiv ℝ (fderiv ℝ F.uncurry) (ε₀, s) (0, 1) (1, 0) := by
        simpa using (hd2.clm_apply (hasDerivAt_const s ((1 : ℝ), (0 : ℝ)))).deriv
      rw [hR]
      exact (hs.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)
    have hEqF : (fun ε ↦ iteratedDeriv (k + 1) (F ε) s₀) =
        fun ε ↦ iteratedDeriv k (G ε) s₀ := by
      ext ε; exact congrFun iteratedDeriv_succ' s₀
    rw [hEqF]
    refine (ih hG_cd).congr_deriv ?_
    rw [iteratedDeriv_succ']
    exact hsym.iteratedDeriv_eq k

private theorem iteratedDeriv_eq_zero_of_eqOn_Iic {m : ℕ} {a : ℝ} {η : ℝ → ℝ}
    (hη_cd : ContDiffAt ℝ (m : ℕ) η a) (hη0 : ∀ t ≤ a, η t = 0) :
    iteratedDeriv m η a = 0 := by
  have h1 : iteratedDerivWithin m η (Iic a) a = iteratedDeriv m η a :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic a) hη_cd (mem_Iic.2 le_rfl)
  have h2 : iteratedDerivWithin m η (Iic a) a = iteratedDerivWithin m (0 : ℝ → ℝ) (Iic a) a :=
    iteratedDerivWithin_congr (fun t ht ↦ hη0 t ht) (mem_Iic.2 le_rfl)
  simpa using h1.symm.trans h2

private theorem iteratedDeriv_eq_zero_of_eqOn_Ici {m : ℕ} {b : ℝ} {η : ℝ → ℝ}
    (hη_cd : ContDiffAt ℝ (m : ℕ) η b) (hη0 : ∀ t ≥ b, η t = 0) :
    iteratedDeriv m η b = 0 := by
  have h1 : iteratedDerivWithin m η (Ici b) b = iteratedDeriv m η b :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici b) hη_cd (mem_Ici.2 le_rfl)
  have h2 : iteratedDerivWithin m η (Ici b) b = iteratedDerivWithin m (0 : ℝ → ℝ) (Ici b) b :=
    iteratedDerivWithin_congr (fun t ht ↦ hη0 t ht) (mem_Ici.2 le_rfl)
  simpa using h1.symm.trans h2

private theorem integral_mul_iteratedDeriv_eq_of_eqOn_Iic_Ici {a b : ℝ} (hab : a ≤ b)
    (k : ℕ) {g η : ℝ → ℝ} (hg : ∀ t ∈ Icc a b, ContDiffAt ℝ (k : ℕ) g t)
    (hη_cd : ∀ t ∈ Icc a b, ContDiffAt ℝ (k : ℕ) η t) (hη_out : ∀ t ∉ Ioo a b, η t = 0) :
    (∫ t in a..b, g t * iteratedDeriv k η t) =
      (-1 : ℝ) ^ k * ∫ t in a..b, iteratedDeriv k g t * η t := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    have hgd : ∀ t ∈ uIcc a b, HasDerivAt g (deriv g t) t := fun t ht ↦ by
      rw [uIcc_of_le hab] at ht
      exact ((hg t ht).differentiableAt (by exact_mod_cast Nat.succ_ne_zero k)).hasDerivAt
    have hg'_cd : ∀ t ∈ Icc a b, ContDiffAt ℝ (k : ℕ) (deriv g) t := fun t ht ↦
      (hg t ht).derivWithin (m := k) le_rfl
    have hg'_cont : ContinuousOn (deriv g) (uIcc a b) := fun t ht ↦ by
      rw [uIcc_of_le hab] at ht
      exact (hg'_cd t ht).continuousAt.continuousWithinAt
    have hη_k_cd : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (iteratedDeriv k η) t := fun t ht ↦
      contDiffAt_iteratedDeriv_of_contDiffAt (m := 1) (k := k)
        (by simpa [Nat.add_comm] using hη_cd t ht)
    have hηd : ∀ t ∈ uIcc a b, HasDerivAt (iteratedDeriv k η) (iteratedDeriv (k + 1) η t) t :=
      fun t ht ↦ by
        rw [uIcc_of_le hab] at ht
        exact ((hη_k_cd t ht).differentiableAt one_ne_zero).hasDerivAt.congr_deriv
          (congrFun iteratedDeriv_succ t).symm
    have hη'_cont : ContinuousOn (iteratedDeriv (k + 1) η) (uIcc a b) := fun t ht ↦ by
      rw [uIcc_of_le hab] at ht
      exact (contDiffAt_iteratedDeriv_of_contDiffAt (m := 0) (k := k + 1)
        (by simpa using hη_cd t ht)).continuousAt.continuousWithinAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hgd hηd
      hg'_cont.intervalIntegrable hη'_cont.intervalIntegrable
    have hη_a : iteratedDeriv k η a = 0 :=
      iteratedDeriv_eq_zero_of_eqOn_Iic
        ((hη_cd a (left_mem_Icc.2 hab)).of_le (by exact_mod_cast Nat.le_succ k))
        fun t ht ↦ hη_out t fun hm ↦ ht.not_gt hm.1
    have hη_b : iteratedDeriv k η b = 0 :=
      iteratedDeriv_eq_zero_of_eqOn_Ici
        ((hη_cd b (right_mem_Icc.2 hab)).of_le (by exact_mod_cast Nat.le_succ k))
        fun t ht ↦ hη_out t fun hm ↦ ht.not_gt hm.2
    rw [hη_a, hη_b, mul_zero, mul_zero, sub_self, zero_sub] at hibp
    rw [hibp, ih hg'_cd fun t ht ↦ (hη_cd t ht).of_le (by exact_mod_cast Nat.le_succ k)]
    have hsucc : (fun t ↦ iteratedDeriv k (deriv g) t * η t) =
        fun t ↦ iteratedDeriv (k + 1) g t * η t := by
      ext t; rw [iteratedDeriv_succ']
    rw [hsucc, pow_succ']
    ring

/-- If a family `F ε` agrees with `u` outside `Ioo a' b'` (`a < a' < b' < b`) and its Lagrangian
integrand is interval-integrable on `a'..b'` for `ε` near `0`, then `jetAction L (F ε) a b`
equals `∫ t in a'..b', L (t, jetProlong n (F ε) t)` up to an `ε`-independent constant near `0`. -/
theorem jetAction_eventuallyEq_subinterval {q n : ℕ}
    {L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {F : ℝ → ℝ → Fin q → ℝ} {u : ℝ → Fin q → ℝ}
    {a a' b' b : ℝ} (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    (hF_eq : ∀ ε, ∀ t ∉ Ioo a' b', F ε t = u t)
    (hLint : IntervalIntegrable (fun t ↦ L (t, jetProlong n u t)) volume a b)
    {s : Set ℝ} (hs : s ∈ 𝓝 (0 : ℝ))
    (hInt_mid : ∀ ε ∈ s, IntervalIntegrable (fun t ↦ L (t, jetProlong n (F ε) t)) volume a' b') :
    (fun ε : ℝ ↦ jetAction L (F ε) a b) =ᶠ[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ (∫ t in a'..b', L (t, jetProlong n (F ε) t)) +
        ((∫ t in a..a', L (t, jetProlong n u t)) + ∫ t in b'..b, L (t, jetProlong n u t)) := by
  filter_upwards [hs] with ε hε
  have hL_a' : IntervalIntegrable (fun t ↦ L (t, jetProlong n u t)) volume a a' :=
    hLint.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (mem_uIcc_of_le haa'.le (ha'b'.trans hb'b).le))
  have hL_b' : IntervalIntegrable (fun t ↦ L (t, jetProlong n u t)) volume b' b :=
    hLint.mono_set (uIcc_subset_uIcc
      (mem_uIcc_of_le (haa'.trans ha'b').le hb'b.le) right_mem_uIcc)
  have h_ae_out : ∀ {c d : ℝ}, c < d → (∀ t ∈ Ioo c d, t ∉ Icc a' b') →
      (fun t ↦ L (t, jetProlong n (F ε) t)) =ᵐ[volume.restrict (Ι c d)]
        fun t ↦ L (t, jetProlong n u t) := fun {c d} hcd hout ↦ by
    have hae : (Ioo c d : Set ℝ) =ᵐ[volume] Ι c d := by
      rw [uIoc_of_le hcd.le]; exact Ioo_ae_eq_Ioc
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae.mem_iff] with t ht htI
    have hfeq : F ε =ᶠ[𝓝 t] u := by
      rw [Filter.EventuallyEq, eventually_nhds_iff]
      exact ⟨(Icc a' b')ᶜ, fun s hs ↦ hF_eq ε s fun hm ↦ hs (Ioo_subset_Icc_self hm),
        isClosed_Icc.isOpen_compl, hout t (ht.2 htI)⟩
    rw [jetProlong_congr_of_eventuallyEq n hfeq]
  have h_ae_aa' := h_ae_out haa' fun t ht hmem ↦ ht.2.not_ge hmem.1
  have h_ae_b'b := h_ae_out hb'b fun t ht hmem ↦ ht.1.not_ge hmem.2
  have hInt_aa' : IntervalIntegrable (fun t ↦ L (t, jetProlong n (F ε) t)) volume a a' :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le haa'.le).2
      (hL_a'.1.congr_fun_ae (by simpa [uIoc_of_le haa'.le] using h_ae_aa'.symm))
  have hInt_b'b : IntervalIntegrable (fun t ↦ L (t, jetProlong n (F ε) t)) volume b' b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb'b.le).2
      (hL_b'.1.congr_fun_ae (by simpa [uIoc_of_le hb'b.le] using h_ae_b'b.symm))
  have hEq_aa' : (∫ t in a..a', L (t, jetProlong n (F ε) t)) =
      ∫ t in a..a', L (t, jetProlong n u t) :=
    intervalIntegral.integral_congr_ae (ae_restrict_iff' measurableSet_uIoc |>.1 h_ae_aa')
  have hEq_b'b : (∫ t in b'..b, L (t, jetProlong n (F ε) t)) =
      ∫ t in b'..b, L (t, jetProlong n u t) :=
    intervalIntegral.integral_congr_ae (ae_restrict_iff' measurableSet_uIoc |>.1 h_ae_b'b)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hInt_aa'.trans (hInt_mid ε hε)) hInt_b'b
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt_aa' (hInt_mid ε hε)] at hsplit
  rw [jetAction_def, ← hsplit, hEq_aa', hEq_b'b]
  ring

private theorem intervalIntegral_eq_subinterval_of_eq_zero {a a' b' b : ℝ}
    (haa' : a ≤ a') (hb'b : b' ≤ b) {g : ℝ → ℝ}
    (hmid : IntervalIntegrable g volume a' b') (hout : ∀ t ∉ Ioo a' b', g t = 0) :
    (∫ t in a..b, g t) = ∫ t in a'..b', g t := by
  have hint_sub : ∀ {c d : ℝ}, c ≤ d → (∀ t ∈ Ioc c d, t ∉ Ioo a' b') →
      IntervalIntegrable g volume c d ∧ (∫ t in c..d, g t) = 0 := fun {c d} hcd hc ↦ by
    have hae : g =ᵐ[volume.restrict (Ι c d)] 0 := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hcd]
      exact Eventually.of_forall fun t ht ↦ hout t (hc t ht)
    have hint : IntervalIntegrable g volume c d :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae.symm
    have heq : (∫ t in c..d, g t) = 0 := by
      rw [intervalIntegral.integral_congr_ae (ae_restrict_iff' measurableSet_uIoc |>.1 hae)]
      simp
    exact ⟨hint, heq⟩
  have hL := hint_sub haa' fun t ht hm ↦ ht.2.not_gt hm.1
  have hR := hint_sub hb'b fun t ht hm ↦ hm.2.not_gt ht.1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hL.1.trans hmid) hR.1
  rw [← intervalIntegral.integral_add_adjacent_intervals hL.1 hmid] at hsplit
  linarith [hL.2, hR.2]

/-- **First variation formula along a compactly supported family.** If `F : ℝ → ℝ → Fin q → ℝ`
equals `u` at `ε = 0` and outside `Ioo a' b'` (`a < a' < b' < b`), `F.uncurry` is `C^{n + 1}`
near `{0} × Icc a' b'`, `u` is `C^{2n}` on `Icc a' b'`, `L` is `C^{n + 1}` along `(t, j^n u t)` on
`Icc a' b'`, and `t ↦ L (t, j^n u t)` is interval-integrable on `a..b`, then
`ε ↦ jetAction L (F ε) a b` has derivative
`∫ t in a'..b', ∑ α, jetEulerOp L u t α * deriv (fun ε ↦ F ε t) 0 α` at `ε = 0`. -/
theorem hasDerivAt_jetAction_family {q n : ℕ}
    {L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {F : ℝ → ℝ → Fin q → ℝ} {u : ℝ → Fin q → ℝ}
    {a a' b' b : ℝ} (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    (hF0 : ∀ t, F 0 t = u t) (hF_eq : ∀ ε, ∀ t ∉ Ioo a' b', F ε t = u t)
    (hF_cd : ∀ t ∈ Icc a' b', ContDiffAt ℝ (n + 1 : ℕ) F.uncurry (0, t))
    (hu_cd : ∀ t ∈ Icc a' b', ContDiffAt ℝ (2 * n : ℕ) u t)
    (hL_cd : ∀ t ∈ Icc a' b', ContDiffAt ℝ (n + 1 : ℕ) L (t, jetProlong n u t))
    (hLint : IntervalIntegrable (fun t ↦ L (t, jetProlong n u t)) volume a b) :
    HasDerivAt (fun ε : ℝ ↦ jetAction L (F ε) a b)
      (∫ t in a'..b', ∑ α : Fin q, jetEulerOp L u t α * deriv (fun ε ↦ F ε t) 0 α) 0 := by
  have hF0_eq : F 0 = u := funext hF0
  let G : ℝ × ℝ → ℝ := fun p ↦ L (p.2, jetProlong n (F p.1) p.2)
  have hG_cd : ∀ t ∈ Icc a' b', ContDiffAt ℝ 1 G (0, t) := fun t ht ↦ by
    have hjet : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ jetProlong n (F p.1) p.2) (0, t) := by
      rw [contDiffAt_pi]
      intro k
      exact contDiffAt_iteratedDeriv_family k.1 1
        ((hF_cd t ht).of_le (by exact_mod_cast show 1 + k.1 ≤ n + 1 by omega))
    have hL1 : ContDiffAt ℝ 1 L (t, jetProlong n (F 0) t) := by
      rw [hF0_eq]
      exact (hL_cd t ht).of_le (show (1 : ℕ∞ω) ≤ (n + 1 : ℕ) by norm_cast; omega)
    exact hL1.comp (0, t) (contDiffAt_snd.prodMk hjet)
  let U : Set (ℝ × ℝ) := interior {p : ℝ × ℝ | ContDiffAt ℝ 1 G p}
  have hsub : {(0 : ℝ)} ×ˢ uIcc a' b' ⊆ U := by
    intro p hp
    rcases hp with ⟨hp0, ht⟩
    rw [Set.mem_singleton_iff] at hp0
    rw [uIcc_of_le ha'b'.le] at ht
    rw [show p = (0, p.2) from Prod.ext hp0 rfl]
    exact mem_interior.2 ⟨{q : ℝ × ℝ | ContDiffAt ℝ 1 G q}, Subset.rfl,
      isOpen_iff_mem_nhds.2 fun q hq ↦ hq.eventually (by simp), hG_cd p.2 ht⟩
  have hG_on : ContDiffOn ℝ 1 G U := fun p hp ↦ (interior_subset hp).contDiffWithinAt
  have hparam := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_interior hG_on hsub
  obtain ⟨uε, _, huo, _, h0u, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc isOpen_interior hsub
  have haction_eq := jetAction_eventuallyEq_subinterval (L := L) haa' ha'b' hb'b hF_eq hLint
    (huo.mem_nhds (h0u rfl)) fun ε hε ↦ ContinuousOn.intervalIntegrable fun t ht ↦ by
      have hG1 : ContDiffAt ℝ 1 G (ε, t) := interior_subset (huv ⟨hε, hv ht⟩)
      exact (hG1.continuousAt.comp (f := fun s : ℝ ↦ (ε, s))
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  refine ((hparam.2.add_const _).congr_of_eventuallyEq haction_eq).congr_deriv ?_
  let η : ℝ → Fin q → ℝ := fun s ↦ deriv (fun ε ↦ F ε s) 0
  have hη_cd_n : ∀ t ∈ Icc a' b', ContDiffAt ℝ (n : ℕ) η t := fun t ht ↦ by
    have hη_eq : η =ᶠ[𝓝 t] fun s ↦ fderiv ℝ F.uncurry (0, s) (1, 0) := by
      have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, t), ContDiffAt ℝ (n + 1 : ℕ) F.uncurry p :=
        (hF_cd t ht).eventually (by simp)
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually h1] with s hs
      have hsd : DifferentiableAt ℝ F.uncurry (0, s) :=
        hs.differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)
      exact (hsd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s))).deriv
    exact (((hF_cd t ht).fderiv_right (by exact_mod_cast le_rfl)).comp t
      (contDiffAt_const.prodMk contDiffAt_id) |>.clm_apply
        contDiffAt_const).congr_of_eventuallyEq hη_eq
  have hfderiv_eq : ∀ t ∈ Icc a' b', fderiv ℝ G (0, t) (1, 0) =
      ∑ k : Fin (n + 1), ∑ α : Fin q,
        jetCoordDeriv L t (jetProlong n u t) k α * iteratedDeriv k.1 η t α := fun t ht ↦ by
    have hd_line : HasDerivAt (fun ε ↦ G (ε, t)) (fderiv ℝ G (0, t) (1, 0)) 0 := by
      convert ((hG_cd t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t)); rfl
    have hL_diff : DifferentiableAt ℝ L (t, jetProlong n u t) :=
      ((hL_cd t ht).of_le (show (1 : ℕ∞ω) ≤ (n + 1 : ℕ) by norm_cast; omega)).differentiableAt
        one_ne_zero
    have hjet_deriv : HasDerivAt (fun ε ↦ jetProlong n (F ε) t)
        (fun k ↦ iteratedDeriv k.1 η t) 0 := by
      rw [hasDerivAt_pi]
      intro k
      exact hasDerivAt_iteratedDeriv_family k.1
        ((hF_cd t ht).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ k.2)))
    have hd_comp : HasDerivAt (fun ε ↦ G (ε, t))
        (fderiv ℝ L (t, jetProlong n u t) (0, fun k ↦ iteratedDeriv k.1 η t)) 0 := by
      have hL_diff' : DifferentiableAt ℝ L (t, jetProlong n (F 0) t) := by
        rw [hF0_eq]; exact hL_diff
      have h1 := hL_diff'.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) t).prodMk hjet_deriv)
      rw [hF0_eq] at h1
      convert h1; rfl
    rw [hd_line.unique hd_comp, jet_eq_sum_smul_jetBasis (fun k ↦ iteratedDeriv k.1 η t)]
    have hpair : ((0 : ℝ), ∑ k : Fin (n + 1), ∑ α : Fin q,
          iteratedDeriv k.1 η t α • jetBasis k α) =
        ∑ k : Fin (n + 1), ∑ α : Fin q,
          iteratedDeriv k.1 η t α • ((0 : ℝ), jetBasis k α) := by
      ext <;> simp [Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
    rw [hpair, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← jetCoordDeriv_eq_fderiv _ _ hL_diff, mul_comm,
      (iteratedDeriv_coord_eq ((hη_cd_n t ht).of_le
        (by exact_mod_cast Nat.le_of_lt_succ k.2)) α).symm]
  rw [intervalIntegral.integral_congr (uIcc_of_le ha'b'.le ▸ hfderiv_eq)]
  have hg_cd : ∀ (k : Fin (n + 1)) (α : Fin q), ∀ t ∈ Icc a' b',
      ContDiffAt ℝ (k.1 : ℕ) (fun s ↦ jetCoordDeriv L s (jetProlong n u s) k α) t :=
    fun k α t ht ↦ contDiffAt_jetCoordDeriv_comp
      ((hL_cd t ht).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ k.2)))
      (contDiffAt_jetProlong n ((hu_cd t ht).of_le
        (by exact_mod_cast show k.1 + n ≤ 2 * n by omega))) k α
  have hint_term : ∀ (k : Fin (n + 1)) (α : Fin q), IntervalIntegrable
      (fun t ↦ jetCoordDeriv L t (jetProlong n u t) k α * iteratedDeriv k.1 η t α) volume a' b' :=
    fun k α ↦ ContinuousOn.intervalIntegrable fun t ht ↦ by
      rw [uIcc_of_le ha'b'.le] at ht
      have hηk_cd : ContDiffAt ℝ (k.1 : ℕ) η t :=
        (hη_cd_n t ht).of_le (by exact_mod_cast Nat.le_of_lt_succ k.2)
      have hcd := (contDiffAt_iteratedDeriv_of_contDiffAt (m := 0) (k := k.1)
        (by simpa using hηk_cd)).continuousAt
      exact (hg_cd k α t ht).continuousAt.continuousWithinAt.mul
        ((continuousAt_pi.1 hcd) α).continuousWithinAt
  have hint_el : ∀ (k : Fin (n + 1)) (α : Fin q), IntervalIntegrable
      (fun t ↦ (-1 : ℝ) ^ k.1 * iteratedDeriv k.1
        (fun s ↦ jetCoordDeriv L s (jetProlong n u s) k α) t * η t α) volume a' b' :=
    fun k α ↦ ContinuousOn.intervalIntegrable fun t ht ↦ by
      rw [uIcc_of_le ha'b'.le] at ht
      have hg : ContinuousWithinAt
          (iteratedDeriv k.1 fun s ↦ jetCoordDeriv L s (jetProlong n u s) k α)
          (uIcc a' b') t :=
        (contDiffAt_iteratedDeriv_of_contDiffAt (m := 0) (k := k.1)
          (by simpa using hg_cd k α t ht)).continuousAt.continuousWithinAt
      have hηc : ContinuousWithinAt (fun y ↦ η y α) (uIcc a' b') t :=
        ((continuousAt_pi.1 (hη_cd_n t ht).continuousAt) α).continuousWithinAt
      exact ((continuousWithinAt_const (b := (-1 : ℝ) ^ k.1)).fun_mul hg).fun_mul hηc
  have hswap1 : (∫ t in a'..b', ∑ k : Fin (n + 1), ∑ α : Fin q,
      jetCoordDeriv L t (jetProlong n u t) k α * iteratedDeriv k.1 η t α) =
      ∑ k : Fin (n + 1), ∑ α : Fin q, ∫ t in a'..b',
        jetCoordDeriv L t (jetProlong n u t) k α * iteratedDeriv k.1 η t α := by
    have hi : ∀ k : Fin (n + 1), IntervalIntegrable
        (fun t ↦ ∑ α : Fin q, jetCoordDeriv L t (jetProlong n u t) k α * iteratedDeriv k.1 η t α)
        volume a' b' := fun k ↦ by
      convert IntervalIntegrable.sum Finset.univ fun α _ ↦ hint_term k α
      simp [Finset.sum_apply]
    rw [intervalIntegral.integral_finsetSum (f := fun k t ↦ ∑ α : Fin q,
      jetCoordDeriv L t (jetProlong n u t) k α * iteratedDeriv k.1 η t α) fun k _ ↦ hi k]
    exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_finsetSum
      (f := fun α t ↦ jetCoordDeriv L t (jetProlong n u t) k α * iteratedDeriv k.1 η t α)
      fun α _ ↦ hint_term k α
  have hswap2 : (∫ t in a'..b', ∑ α : Fin q, jetEulerOp L u t α * η t α) =
      ∑ k : Fin (n + 1), ∑ α : Fin q, ∫ t in a'..b',
        (-1 : ℝ) ^ k.1 * iteratedDeriv k.1
          (fun s ↦ jetCoordDeriv L s (jetProlong n u s) k α) t * η t α := by
    simp only [jetEulerOp_def, Finset.sum_mul]
    have hi : ∀ α : Fin q, IntervalIntegrable (fun t ↦ ∑ k : Fin (n + 1), (-1 : ℝ) ^ k.1 *
        iteratedDeriv k.1 (fun s ↦ jetCoordDeriv L s (jetProlong n u s) k α) t * η t α)
        volume a' b' := fun α ↦ by
      convert IntervalIntegrable.sum Finset.univ fun k _ ↦ hint_el k α
      simp [Finset.sum_apply]
    rw [intervalIntegral.integral_finsetSum (f := fun α t ↦ ∑ k : Fin (n + 1),
      (-1 : ℝ) ^ k.1 * iteratedDeriv k.1 (fun s ↦ jetCoordDeriv L s (jetProlong n u s) k α) t *
        η t α) fun α _ ↦ hi α]
    rw [Finset.sum_congr rfl fun α _ ↦ intervalIntegral.integral_finsetSum
      (f := fun k t ↦ (-1 : ℝ) ^ k.1 * iteratedDeriv k.1
        (fun s ↦ jetCoordDeriv L s (jetProlong n u s) k α) t * η t α) fun k _ ↦ hint_el k α]
    exact Finset.sum_comm
  change (∫ t in a'..b', ∑ k : Fin (n + 1), ∑ α : Fin q,
      jetCoordDeriv L t (jetProlong n u t) k α * iteratedDeriv k.1 η t α) =
    ∫ t in a'..b', ∑ α : Fin q, jetEulerOp L u t α * η t α
  rw [hswap1, hswap2]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  have hηα_cd : ∀ t ∈ Icc a' b', ContDiffAt ℝ (k.1 : ℕ) (fun s ↦ η s α) t := fun t ht ↦
    (contDiffAt_pi.1 (hη_cd_n t ht) α).of_le (by exact_mod_cast Nat.le_of_lt_succ k.2)
  have hηα_out : ∀ t ∉ Ioo a' b', η t α = 0 := fun t ht ↦ by
    have hline : (fun ε ↦ F ε t) = fun _ ↦ u t := funext fun ε ↦ hF_eq ε t ht
    simp [η, hline]
  have hibp := integral_mul_iteratedDeriv_eq_of_eqOn_Iic_Ici ha'b'.le k.1 (hg_cd k α) hηα_cd
    hηα_out
  have hderiv_s : ∀ t ∈ uIcc a' b', iteratedDeriv k.1 (fun s ↦ η s α) t = iteratedDeriv k.1 η t α :=
    fun t ht ↦ iteratedDeriv_coord_eq
      ((hη_cd_n t (uIcc_of_le ha'b'.le ▸ ht)).of_le (by exact_mod_cast Nat.le_of_lt_succ k.2)) α
  have hcongr_l : (∫ t in a'..b', jetCoordDeriv L t (jetProlong n u t) k α *
      iteratedDeriv k.1 (fun s ↦ η s α) t) =
      ∫ t in a'..b', jetCoordDeriv L t (jetProlong n u t) k α * iteratedDeriv k.1 η t α :=
    intervalIntegral.integral_congr fun t ht ↦ by rw [hderiv_s t ht]
  rw [← hcongr_l, hibp, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

private theorem exists_subinterval_of_tsupport_subset_Ioo {E : Type*} [Zero E]
    {a b : ℝ} (hab : a < b) {η : ℝ → E} (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ioo a b) :
    ∃ a' b' : ℝ, a < a' ∧ a' < b' ∧ b' < b ∧ tsupport η ⊆ Ioo a' b' := by
  rcases Set.eq_empty_or_nonempty (tsupport η) with hemp | hne
  · refine ⟨(2 * a + b) / 3, (a + 2 * b) / 3, by linarith, by linarith, by linarith, ?_⟩
    simp [hemp]
  · obtain ⟨t_min, ht_min, hmin⟩ := hη_supp.exists_isMinOn hne continuousOn_id
    obtain ⟨t_max, ht_max, hmax⟩ := hη_supp.exists_isMaxOn hne continuousOn_id
    simp only [isMinOn_iff, isMaxOn_iff, id_eq] at hmin hmax
    have ha_min : a < t_min := (hη_sub ht_min).1
    have hmax_b : t_max < b := (hη_sub ht_max).2
    have hmin_max : t_min ≤ t_max := hmin t_max ht_max
    refine ⟨(a + t_min) / 2, (t_max + b) / 2, by linarith, by linarith, by linarith, ?_⟩
    intro t ht
    exact ⟨lt_of_lt_of_le (by linarith) (hmin t ht), lt_of_le_of_lt (hmax t ht) (by linarith)⟩

private theorem hasDerivAt_jetAction_order_zero {q : ℕ}
    {L : ℝ × (Fin 1 → Fin q → ℝ) → ℝ} {u η : ℝ → Fin q → ℝ} {a a' b' b : ℝ}
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    (hη : ContDiff ℝ ∞ η) (hη_sub : tsupport η ⊆ Ioo a' b')
    (hu_cd : ∀ t ∈ Icc a' b', ContDiffAt ℝ 0 u t)
    (hL_cd : ∀ t ∈ Icc a' b', ContDiffAt ℝ 1 L (t, jetProlong 0 u t))
    (hLint : IntervalIntegrable (fun t ↦ L (t, jetProlong 0 u t)) volume a b) :
    HasDerivAt (fun ε : ℝ ↦ jetAction L (fun t ↦ u t + ε • η t) a b)
      (∫ t in a'..b', ∑ α : Fin q, jetEulerOp L u t α * η t α) 0 := by
  let U : Set (ℝ × (Fin 1 → Fin q → ℝ)) := interior {p | ContDiffAt ℝ 1 L p}
  let φ : ℝ × Icc a' b' → ℝ × (Fin 1 → Fin q → ℝ) :=
    fun p ↦ (p.2.1, fun _ ↦ u p.2.1 + p.1 • η p.2.1)
  have hu_cont : ContinuousOn u (Icc a' b') := fun t ht ↦
    (hu_cd t ht).continuousAt.continuousWithinAt
  have hφ_cont : Continuous φ :=
    (continuous_subtype_val.comp continuous_snd).prodMk (continuous_pi fun _ ↦
      (hu_cont.comp_continuous (continuous_subtype_val.comp continuous_snd) fun p ↦ p.2.2).add
        (continuous_fst.smul (hη.continuous.comp (continuous_subtype_val.comp continuous_snd))))
  have hsub : {(0 : ℝ)} ×ˢ (univ : Set (Icc a' b')) ⊆ φ ⁻¹' U := fun p hp ↦ by
    rw [Set.mem_prod, Set.mem_singleton_iff] at hp
    change φ p ∈ U
    have hjet0 : (fun _ : Fin 1 ↦ u p.2.1 + p.1 • η p.2.1) = jetProlong 0 u p.2.1 := by
      ext _ α; simp [hp.1]
    rw [show φ p = (p.2.1, jetProlong 0 u p.2.1) from Prod.ext rfl hjet0]
    exact mem_interior.2 ⟨{z | ContDiffAt ℝ 1 L z}, Subset.rfl,
      isOpen_iff_mem_nhds.2 fun z hz ↦ hz.eventually (by simp), hL_cd p.2.1 p.2.2⟩
  obtain ⟨uε, vt, huo, _, h0u, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ
      (isOpen_interior.preimage hφ_cont) hsub
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (huo.mem_nhds (h0u rfl))
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hmem_U : ∀ ε ∈ Icc (-δ) δ, ∀ t ∈ Icc a' b', (t, fun _ : Fin 1 ↦ u t + ε • η t) ∈ U :=
    fun ε hε t ht ↦ by
      have hε_u : ε ∈ uε := hr_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        have hδ_eq : δ = r / 2 := rfl
        exact ⟨by linarith [hε.1, hδ_eq], by linarith [hε.2, hδ_eq]⟩)
      have hp : (ε, (⟨t, ht⟩ : Icc a' b')) ∈ uε ×ˢ vt := ⟨hε_u, hv (mem_univ _)⟩
      exact huv hp
  let G : ℝ → ℝ → ℝ := fun ε t ↦ L (t, fun _ : Fin 1 ↦ u t + ε • η t)
  let G' : ℝ → ℝ → ℝ := fun ε t ↦
    ∑ α : Fin q, jetCoordDeriv L t (fun _ : Fin 1 ↦ u t + ε • η t) 0 α * η t α
  have harg : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, fun _ : Fin 1 ↦ u p.2 + p.1 • η p.2))
      (Icc (-δ) δ ×ˢ Icc a' b') := by
    refine continuousOn_snd.prodMk (continuousOn_pi.2 fun _ ↦ continuousOn_pi.2 fun β ↦ ?_)
    have huβ : ContinuousOn (fun t ↦ u t β) (Icc a' b') := (continuousOn_pi.1 hu_cont) β
    have hηβ : Continuous (fun t ↦ η t β) := (continuous_pi_iff.1 hη.continuous) β
    exact (huβ.comp (continuousOn_snd (s := Icc (-δ) δ ×ˢ Icc a' b')) fun p hp ↦ hp.2).fun_add
      (continuousOn_fst.smul (hηβ.continuousOn.comp
        (continuousOn_snd (s := Icc (-δ) δ ×ˢ Icc a' b')) fun p hp ↦ hp.2))
  have hG_cont : ContinuousOn G.uncurry (Icc (-δ) δ ×ˢ Icc a' b') := fun p hp ↦ by
    have hLp : ContDiffAt ℝ 1 L (p.2, fun _ : Fin 1 ↦ u p.2 + p.1 • η p.2) :=
      interior_subset (hmem_U p.1 hp.1 p.2 hp.2)
    exact ContinuousAt.comp_continuousWithinAt (g := L) hLp.continuousAt (harg p hp)
  have hG'_cont : ContinuousOn G'.uncurry (Icc (-δ) δ ×ˢ Icc a' b') := by
    have hfderiv_cont : ContinuousOn (fun z : ℝ × (Fin 1 → Fin q → ℝ) ↦ fderiv ℝ L z) U :=
      fun z hz ↦ by
        have hL1 : ContDiffAt ℝ 1 L z := interior_subset hz
        exact (hL1.fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
    have hcoord : ∀ α : Fin q, ContinuousOn
        (fun p : ℝ × ℝ ↦ jetCoordDeriv L p.2 (fun _ : Fin 1 ↦ u p.2 + p.1 • η p.2) 0 α)
        (Icc (-δ) δ ×ˢ Icc a' b') := fun α p hp ↦ by
      have h_eq : ∀ z ∈ Icc (-δ) δ ×ˢ Icc a' b',
          jetCoordDeriv L z.2 (fun _ : Fin 1 ↦ u z.2 + z.1 • η z.2) 0 α =
            fderiv ℝ L (z.2, fun _ : Fin 1 ↦ u z.2 + z.1 • η z.2) (0, jetBasis 0 α) :=
        fun z hz ↦ jetCoordDeriv_eq_fderiv 0 α
          ((interior_subset (hmem_U z.1 hz.1 z.2 hz.2) : ContDiffAt ℝ 1 L _).differentiableAt
            one_ne_zero)
      exact (((hfderiv_cont.comp harg fun z hz ↦ hmem_U z.1 hz.1 z.2 hz.2) p hp).clm_apply
        continuousWithinAt_const).congr h_eq (h_eq p hp)
    have hsum_cont : ∀ s : Finset (Fin q), ContinuousOn
        (fun p : ℝ × ℝ ↦ ∑ α ∈ s,
          jetCoordDeriv L p.2 (fun _ : Fin 1 ↦ u p.2 + p.1 • η p.2) 0 α * η p.2 α)
        (Icc (-δ) δ ×ˢ Icc a' b') := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | insert α s hα ih =>
        simp only [Finset.sum_insert hα]
        have hηα : ContinuousOn (fun p : ℝ × ℝ ↦ η p.2 α) (Icc (-δ) δ ×ˢ Icc a' b') :=
          ((continuous_pi_iff.1 hη.continuous) α).continuousOn.comp continuousOn_snd
            fun _ hp ↦ hp.2
        exact ((hcoord α).mul hηα).fun_add ih
    exact hsum_cont Finset.univ
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG'_cont
  have hG_diff : ∀ t ∈ Ι a' b', ∀ ε ∈ Icc (-δ) δ, HasDerivAt (fun e ↦ G e t) (G' ε t) ε :=
    fun t ht ε hε ↦ by
      rw [uIoc_of_le ha'b'.le] at ht
      have hLd : DifferentiableAt ℝ L (t, fun _ : Fin 1 ↦ u t + ε • η t) :=
        (interior_subset (hmem_U ε hε t (Ioc_subset_Icc_self ht))).differentiableAt one_ne_zero
      have harg_d : HasDerivAt (fun e : ℝ ↦ (t, fun _ : Fin 1 ↦ u t + e • η t))
          (0, fun _ : Fin 1 ↦ η t) ε :=
        (hasDerivAt_const ε t).prodMk (hasDerivAt_pi.2 fun _ ↦ by
          simpa using ((hasDerivAt_id ε).smul_const (η t)).const_add (u t))
      refine (hLd.hasFDerivAt.comp_hasDerivAt ε harg_d).congr_deriv ?_
      rw [jet_eq_sum_smul_jetBasis (fun _ : Fin 1 ↦ η t)]
      have hpair : ((0 : ℝ), ∑ k : Fin 1, ∑ α : Fin q, η t α • jetBasis k α) =
          ∑ α : Fin q, η t α • ((0 : ℝ), jetBasis 0 α) := by
        ext <;> simp [Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
      rw [hpair, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_smul, smul_eq_mul, ← jetCoordDeriv_eq_fderiv 0 α hLd, mul_comm]
  have hmeas_slice : ∀ {H : ℝ → ℝ → ℝ}, ContinuousOn H.uncurry (Icc (-δ) δ ×ˢ Icc a' b') →
      ∀ ε ∈ Icc (-δ) δ, AEStronglyMeasurable (H ε) (volume.restrict (Ι a' b')) := by
    intro H hH ε hε
    rw [uIoc_of_le ha'b'.le]
    exact ((hH.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨hε, ht⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hδ_mem : (0 : ℝ) ∈ Icc (-δ) δ := ⟨neg_nonpos.mpr hδ_pos.le, hδ_pos.le⟩
  have hdom := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos)
    (eventually_of_mem (Icc_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos)
      fun ε hε ↦ hmeas_slice hG_cont ε hε)
    ((hG_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ (⟨hδ_mem, ht⟩ : (0, t) ∈ Icc (-δ) δ ×ˢ Icc a' b')).intervalIntegrable_of_Icc
      ha'b'.le)
    (hmeas_slice hG'_cont 0 hδ_mem)
    (Eventually.of_forall fun t ht ε hε ↦ by
      rw [uIoc_of_le ha'b'.le] at ht
      exact hM (ε, t) ⟨hε, Ioc_subset_Icc_self ht⟩)
    intervalIntegrable_const (Eventually.of_forall hG_diff)).2
  have hη_out : ∀ ε : ℝ, ∀ t ∉ Ioo a' b', u t + ε • η t = u t := fun ε t ht ↦ by
    have h0 : η t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hη_sub hm)
    simp [h0]
  have hact := jetAction_eventuallyEq_subinterval (L := L) (F := fun ε t ↦ u t + ε • η t)
    haa' ha'b' hb'b hη_out hLint (Icc_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos)
    fun ε hε ↦ ((hG_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨hε, ht⟩).intervalIntegrable_of_Icc ha'b'.le).congr (fun t _ ↦ by
        simp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq]
        have hjp : (fun _ : Fin 1 ↦ u t + ε • η t) =
            jetProlong 0 (fun r ↦ u r + ε • η r) t := by ext _ α; simp
        change L (t, fun _ : Fin 1 ↦ u t + ε • η t) = L (t, jetProlong 0 (fun r ↦ u r + ε • η r) t)
        congr 1
        exact Prod.ext rfl hjp)
  have hG_eq : (fun ε : ℝ ↦ ∫ t in a'..b', G ε t) =
      fun ε : ℝ ↦ ∫ t in a'..b', L (t, jetProlong 0 (fun r ↦ u r + ε • η r) t) := by
    ext ε
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hjp : (fun _ : Fin 1 ↦ u t + ε • η t) =
        jetProlong 0 (fun r ↦ u r + ε • η r) t := by ext _ α; simp
    change L (t, fun _ : Fin 1 ↦ u t + ε • η t) = L (t, jetProlong 0 (fun r ↦ u r + ε • η r) t)
    congr 1
    exact Prod.ext rfl hjp
  rw [hG_eq] at hdom
  refine ((hdom.add_const _).congr_of_eventuallyEq hact).congr_deriv
    (intervalIntegral.integral_congr fun t _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_)
  simp only [zero_smul, add_zero, jetEulerOp_zero]
  rw [show (fun _ : Fin 1 ↦ u t) = jetProlong 0 u t from by ext _ β; simp]

/-- First variation formula for `u + ε • η` when `tsupport η ⊆ Ioo a b`. -/
theorem hasDerivAt_jetAction {q n : ℕ}
    {L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {u η : ℝ → Fin q → ℝ} {a b : ℝ}
    (hab : a < b) (hη : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ioo a b)
    (hu_cd : ∀ t ∈ Ioo a b, ContDiffAt ℝ (2 * n : ℕ) u t)
    (hL_cd : ∀ t ∈ Ioo a b, ContDiffAt ℝ (n + 1 : ℕ) L (t, jetProlong n u t))
    (hLint : IntervalIntegrable (fun t ↦ L (t, jetProlong n u t)) volume a b) :
    HasDerivAt (fun ε : ℝ ↦ jetAction L (fun t ↦ u t + ε • η t) a b)
      (∫ t in a..b, ∑ α : Fin q, jetEulerOp L u t α * η t α) 0 := by
  obtain ⟨a', b', haa', ha'b', hb'b, hsub'⟩ :=
    exists_subinterval_of_tsupport_subset_Ioo hab hη_supp hη_sub
  have hη_out : ∀ t ∉ Ioo a' b', η t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hsub' hm)
  have hderiv_sub : HasDerivAt (fun ε : ℝ ↦ jetAction L (fun t ↦ u t + ε • η t) a b)
      (∫ t in a'..b', ∑ α : Fin q, jetEulerOp L u t α * η t α) 0 := by
    rcases n with _ | n
    · exact hasDerivAt_jetAction_order_zero haa' ha'b' hb'b hη hsub'
        (fun t ht ↦ hu_cd t ⟨haa'.trans_le ht.1, ht.2.trans_lt hb'b⟩)
        (fun t ht ↦ hL_cd t ⟨haa'.trans_le ht.1, ht.2.trans_lt hb'b⟩) hLint
    · let F : ℝ → ℝ → Fin q → ℝ := fun ε t ↦ u t + ε • η t
      have hF_deriv : ∀ t, deriv (fun ε ↦ F ε t) 0 = η t := fun t ↦ by
        simpa [F] using (((hasDerivAt_id (0 : ℝ)).smul_const (η t)).const_add (u t)).deriv
      have hF_cd : ∀ t ∈ Icc a' b', ContDiffAt ℝ (n + 1 + 1 : ℕ) F.uncurry (0, t) := fun t ht ↦ by
        have htIoo : t ∈ Ioo a b := ⟨haa'.trans_le ht.1, ht.2.trans_lt hb'b⟩
        have hu_t : ContDiffAt ℝ (n + 1 + 1 : ℕ) (fun p : ℝ × ℝ ↦ u p.2) (0, t) :=
          ((hu_cd t htIoo).of_le (by exact_mod_cast show n + 2 ≤ 2 * (n + 1) by omega)).comp
            (0, t) contDiffAt_snd
        have hη_t : ContDiffAt ℝ (n + 1 + 1 : ℕ) (fun p : ℝ × ℝ ↦ p.1 • η p.2) (0, t) :=
          contDiffAt_fst.smul ((hη.of_le (by simp)).contDiffAt.comp (0, t) contDiffAt_snd)
        exact hu_t.add hη_t
      have hmain := hasDerivAt_jetAction_family (L := L) (F := F) haa' ha'b' hb'b
        (fun t ↦ by simp [F]) (fun ε t ht ↦ by simp [F, hη_out t ht]) hF_cd
        (fun t ht ↦ hu_cd t ⟨haa'.trans_le ht.1, ht.2.trans_lt hb'b⟩)
        (fun t ht ↦ hL_cd t ⟨haa'.trans_le ht.1, ht.2.trans_lt hb'b⟩) hLint
      simpa [hF_deriv] using hmain
  refine hderiv_sub.congr_deriv ?_
  have hint_mid : IntervalIntegrable (fun t ↦ ∑ α : Fin q, jetEulerOp L u t α * η t α)
      volume a' b' := ContinuousOn.intervalIntegrable fun t ht ↦ by
    rw [uIcc_of_le ha'b'.le] at ht
    have htIoo : t ∈ Ioo a b := ⟨haa'.trans_le ht.1, ht.2.trans_lt hb'b⟩
    have hcont : ContinuousAt (fun s ↦ ∑ α : Fin q, jetEulerOp L u s α * η s α) t := by
      classical
      have hterm : ∀ α : Fin q, ContinuousAt (fun s ↦ jetEulerOp L u s α * η s α) t := fun α ↦
        (continuousAt_jetEulerOp (hu_cd t htIoo) (hL_cd t htIoo) α).mul
          ((continuousAt_pi.1 hη.continuous.continuousAt) α)
      exact Finset.induction_on Finset.univ (by simp [continuousAt_const])
        fun α s hα ih ↦ by simpa [Finset.sum_insert hα] using (hterm α).fun_add ih
    exact hcont.continuousWithinAt
  exact (intervalIntegral_eq_subinterval_of_eq_zero haa'.le hb'b.le hint_mid
    fun t ht ↦ by simp [hη_out t ht]).symm

/-- **Smooth extremals satisfy the higher-order Euler–Lagrange equations.** If `a < b`, `u` is
`C^{2n}` on `Ioo a b`, `L` is `C^{n + 1}` along `(t, jetProlong n u t)` on `Ioo a b`,
`t ↦ L (t, jetProlong n u t)` is interval-integrable on `a..b`, and `u` is stationary for `L` on
`(a, b)`, then `jetEulerOp L u x α = 0` for all `x ∈ Ioo a b` and `α : Fin q`. -/
theorem jetEulerOp_eq_zero_of_isStationary {q n : ℕ}
    {L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {u : ℝ → Fin q → ℝ} {a b : ℝ}
    (hab : a < b) (hu_cd : ∀ t ∈ Ioo a b, ContDiffAt ℝ (2 * n : ℕ) u t)
    (hL_cd : ∀ t ∈ Ioo a b, ContDiffAt ℝ (n + 1 : ℕ) L (t, jetProlong n u t))
    (hLint : IntervalIntegrable (fun t ↦ L (t, jetProlong n u t)) volume a b)
    (hstat : IsStationary L u a b) :
    ∀ x ∈ Ioo a b, ∀ α : Fin q, jetEulerOp L u x α = 0 := by
  intro x hx α
  obtain ⟨a', b', haa', ha'x, hxb', hb'b⟩ :
      ∃ a' b', a < a' ∧ a' < x ∧ x < b' ∧ b' < b :=
    ⟨(a + x) / 2, (x + b) / 2, by linarith [hx.1], by linarith [hx.1],
      by linarith [hx.2], by linarith [hx.2]⟩
  have ha'b' : a' < b' := ha'x.trans hxb'
  have hcont : ContinuousOn (fun t ↦ jetEulerOp L u t α) (Icc a' b') := fun t ht ↦
    (continuousAt_jetEulerOp (hu_cd t ⟨haa'.trans_le ht.1, ht.2.trans_lt hb'b⟩)
      (hL_cd t ⟨haa'.trans_le ht.1, ht.2.trans_lt hb'b⟩) α).continuousWithinAt
  have hzero := TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero
    ha'b' hcont fun φ hφ hφ_supp hφ_sub ↦ by
    let η : ℝ → Fin q → ℝ := fun t ↦ φ t • Pi.single α 1
    have hη_cd : ContDiff ℝ ∞ η := hφ.smul contDiff_const
    have hη_tsupp : tsupport η ⊆ Ioo a b :=
      (tsupport_smul_subset_left φ (fun _ ↦ (Pi.single α 1 : Fin q → ℝ))).trans
        (hφ_sub.trans (Ioo_subset_Ioo haa'.le hb'b.le))
    have hη_supp : HasCompactSupport η :=
      hφ_supp.of_isClosed_subset (isClosed_tsupport η)
        (tsupport_smul_subset_left φ (fun _ ↦ (Pi.single α 1 : Fin q → ℝ)))
    have hd1 := hasDerivAt_jetAction hab hη_cd hη_supp hη_tsupp hu_cd hL_cd hLint
    have hd2 := hstat η hη_cd hη_supp hη_tsupp
    have heq0 : (∫ t in a..b, ∑ β : Fin q, jetEulerOp L u t β * η t β) = 0 := hd1.unique hd2
    have hsum_eq : (fun t ↦ ∑ β : Fin q, jetEulerOp L u t β * η t β) =
        fun t ↦ jetEulerOp L u t α * φ t := by
      ext t; simp [η, Pi.single_apply, mul_comm]
    have heq0' : (∫ t in a..b, jetEulerOp L u t α * φ t) = 0 := by
      rw [hsum_eq] at heq0; exact heq0
    have hmid : IntervalIntegrable (fun t ↦ jetEulerOp L u t α * φ t) volume a' b' :=
      (hcont.mul hφ.continuous.continuousOn).intervalIntegrable_of_Icc ha'b'.le
    have hsub_eq := intervalIntegral_eq_subinterval_of_eq_zero haa'.le hb'b.le hmid
      fun t ht ↦ by simp [image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hφ_sub hm)]
    exact hsub_eq.symm.trans heq0'
  exact hzero x ⟨ha'x.le, hxb'.le⟩

/-- **Euler–Lagrange characterization of smooth extremals.** Under the hypotheses of
`Variational.jetEulerOp_eq_zero_of_isStationary`, `u` is stationary for `L` on `(a, b)` if and
only if `jetEulerOp L u x α = 0` for all `x ∈ Ioo a b` and `α : Fin q`. -/
theorem isStationary_iff_jetEulerOp_eq_zero {q n : ℕ}
    {L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {u : ℝ → Fin q → ℝ} {a b : ℝ}
    (hab : a < b) (hu_cd : ∀ t ∈ Ioo a b, ContDiffAt ℝ (2 * n : ℕ) u t)
    (hL_cd : ∀ t ∈ Ioo a b, ContDiffAt ℝ (n + 1 : ℕ) L (t, jetProlong n u t))
    (hLint : IntervalIntegrable (fun t ↦ L (t, jetProlong n u t)) volume a b) :
    IsStationary L u a b ↔ ∀ x ∈ Ioo a b, ∀ α : Fin q, jetEulerOp L u x α = 0 := by
  refine ⟨jetEulerOp_eq_zero_of_isStationary hab hu_cd hL_cd hLint, fun hEL η hη hsupp hsub ↦ ?_⟩
  refine (hasDerivAt_jetAction hab hη hsupp hsub hu_cd hL_cd hLint).congr_deriv ?_
  have hzero : (fun t ↦ ∑ α : Fin q, jetEulerOp L u t α * η t α) =ᵐ[volume.restrict (Ι a b)] 0 := by
    have hae : (Ioo a b : Set ℝ) =ᵐ[volume] Ι a b := by
      rw [uIoc_of_le hab.le]; exact Ioo_ae_eq_Ioc
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae.mem_iff] with t ht htI
    simp [hEL t (ht.2 htI)]
  rw [intervalIntegral.integral_congr_ae (ae_restrict_iff' measurableSet_uIoc |>.1 hzero)]
  simp

/-- Smooth local minimizers of the jet action satisfy `jetEulerOp L u x α = 0` on `Ioo a b`. -/
theorem jetEulerOp_eq_zero_of_isLocalMin {q n : ℕ}
    {L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {u : ℝ → Fin q → ℝ} {a b : ℝ}
    (hab : a < b) (hu_cd : ∀ t ∈ Ioo a b, ContDiffAt ℝ (2 * n : ℕ) u t)
    (hL_cd : ∀ t ∈ Ioo a b, ContDiffAt ℝ (n + 1 : ℕ) L (t, jetProlong n u t))
    (hLint : IntervalIntegrable (fun t ↦ L (t, jetProlong n u t)) volume a b)
    (hmin : ∀ η : ℝ → Fin q → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo a b →
      IsLocalMin (fun ε : ℝ ↦ jetAction L (fun t ↦ u t + ε • η t) a b) 0) :
    ∀ x ∈ Ioo a b, ∀ α : Fin q, jetEulerOp L u x α = 0 := by
  refine jetEulerOp_eq_zero_of_isStationary hab hu_cd hL_cd hLint fun η hη hsupp hsub ↦ ?_
  have hd := hasDerivAt_jetAction hab hη hsupp hsub hu_cd hL_cd hLint
  have h0 := (hmin η hη hsupp hsub).hasDerivAt_eq_zero hd
  simpa [h0] using hd

end EulerLagrange

/-! ### Prolonged infinitesimal generators and Noether's theorem -/

section Noether

/-- The **characteristic** `Q^α = φ^α(t, u t) - ξ(t, u t) * (u^α)'(t)` of a point vector field
`(ξ, φ)` along `u` at `t`. -/
def jetChar {q : ℕ} (ξ : ℝ × (Fin q → ℝ) → ℝ) (φ : ℝ × (Fin q → ℝ) → (Fin q → ℝ))
    (u : ℝ → Fin q → ℝ) (t : ℝ) (α : Fin q) : ℝ :=
  φ (t, u t) α - ξ (t, u t) * deriv (fun s ↦ u s α) t

/-- Definitional formula for `Variational.jetChar`. -/
theorem jetChar_def {q : ℕ} (ξ : ℝ × (Fin q → ℝ) → ℝ) (φ : ℝ × (Fin q → ℝ) → (Fin q → ℝ))
    (u : ℝ → Fin q → ℝ) (t : ℝ) (α : Fin q) :
    jetChar ξ φ u t α = φ (t, u t) α - ξ (t, u t) * deriv (fun s ↦ u s α) t := rfl

private theorem contDiffAt_jetChar {q : ℕ} {ξ : ℝ × (Fin q → ℝ) → ℝ}
    {φ : ℝ × (Fin q → ℝ) → (Fin q → ℝ)} {u : ℝ → Fin q → ℝ} {t : ℝ} {m : ℕ}
    (hξ : ContDiffAt ℝ (m : ℕ) ξ (t, u t)) (hφ : ContDiffAt ℝ (m : ℕ) φ (t, u t))
    (hu : ContDiffAt ℝ (m + 1 : ℕ) u t) (α : Fin q) :
    ContDiffAt ℝ (m : ℕ) (fun s ↦ jetChar ξ φ u s α) t := by
  have hu_m : ContDiffAt ℝ (m : ℕ) u t := hu.of_le (by exact_mod_cast Nat.le_succ m)
  have hγ : ContDiffAt ℝ (m : ℕ) (fun s ↦ (s, u s)) t := contDiffAt_id.prodMk hu_m
  have hφ_c : ContDiffAt ℝ (m : ℕ) (fun s ↦ φ (s, u s) α) t := contDiffAt_pi.1 (hφ.comp t hγ) α
  have hξ_c : ContDiffAt ℝ (m : ℕ) (fun s ↦ ξ (s, u s)) t := hξ.comp t hγ
  have hu'_c : ContDiffAt ℝ (m : ℕ) (deriv fun s ↦ u s α) t :=
    (contDiffAt_pi.1 hu α).derivWithin (m := m) le_rfl
  exact hφ_c.sub (hξ_c.mul hu'_c)

/-- The `k`-th **prolongation coefficient**
`φ^{α, k}(t) = D_x^k(Q^α)(t) + ξ(t, u t) * (u^α)^{(k+1)}(t)` along `u`. -/
def jetProlongCoeff {q : ℕ} (ξ : ℝ × (Fin q → ℝ) → ℝ) (φ : ℝ × (Fin q → ℝ) → (Fin q → ℝ))
    (u : ℝ → Fin q → ℝ) (k : ℕ) (t : ℝ) (α : Fin q) : ℝ :=
  iteratedDeriv k (fun s ↦ jetChar ξ φ u s α) t +
    ξ (t, u t) * iteratedDeriv (k + 1) (fun s ↦ u s α) t

/-- Definitional formula for `Variational.jetProlongCoeff`. -/
theorem jetProlongCoeff_def {q : ℕ} (ξ : ℝ × (Fin q → ℝ) → ℝ) (φ : ℝ × (Fin q → ℝ) → (Fin q → ℝ))
    (u : ℝ → Fin q → ℝ) (k : ℕ) (t : ℝ) (α : Fin q) :
    jetProlongCoeff ξ φ u k t α =
      iteratedDeriv k (fun s ↦ jetChar ξ φ u s α) t +
        ξ (t, u t) * iteratedDeriv (k + 1) (fun s ↦ u s α) t := rfl

@[simp, grind =]
theorem jetProlongCoeff_zero {q : ℕ} (ξ : ℝ × (Fin q → ℝ) → ℝ) (φ : ℝ × (Fin q → ℝ) → (Fin q → ℝ))
    (u : ℝ → Fin q → ℝ) (t : ℝ) (α : Fin q) :
    jetProlongCoeff ξ φ u 0 t α = φ (t, u t) α := by
  simp [jetProlongCoeff, jetChar]

/-- The `n`-th **prolonged infinitesimal variation** `pr^{(n)} v (L)` evaluated along `u` at `t`.
-/
def prolongVar {q n : ℕ} (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ)
    (ξ : ℝ × (Fin q → ℝ) → ℝ) (φ : ℝ × (Fin q → ℝ) → (Fin q → ℝ))
    (u : ℝ → Fin q → ℝ) (t : ℝ) : ℝ :=
  ξ (t, u t) * jetTimeDeriv L t (jetProlong n u t) +
    ∑ k : Fin (n + 1), ∑ α : Fin q,
      jetProlongCoeff ξ φ u k.1 t α * jetCoordDeriv L t (jetProlong n u t) k α

/-- Definitional formula for `Variational.prolongVar`. -/
theorem prolongVar_def {q n : ℕ} (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ)
    (ξ : ℝ × (Fin q → ℝ) → ℝ) (φ : ℝ × (Fin q → ℝ) → (Fin q → ℝ))
    (u : ℝ → Fin q → ℝ) (t : ℝ) :
    prolongVar L ξ φ u t =
      ξ (t, u t) * jetTimeDeriv L t (jetProlong n u t) +
        ∑ k : Fin (n + 1), ∑ α : Fin q,
          jetProlongCoeff ξ φ u k.1 t α * jetCoordDeriv L t (jetProlong n u t) k α := rfl

/-- The **Noether boundary form** `A(t)` arising from higher-order integration by parts of the
characteristic terms. -/
def noetherBoundary {q n : ℕ} (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ)
    (ξ : ℝ × (Fin q → ℝ) → ℝ) (φ : ℝ × (Fin q → ℝ) → (Fin q → ℝ))
    (u : ℝ → Fin q → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), ∑ α : Fin q, ∑ j : Fin k.1,
    (-1 : ℝ) ^ j.1 *
      iteratedDeriv (k.1 - 1 - j.1) (fun s ↦ jetChar ξ φ u s α) t *
      iteratedDeriv j.1 (fun s ↦ jetCoordDeriv L s (jetProlong n u s) k α) t

/-- Definitional formula for `Variational.noetherBoundary`. -/
theorem noetherBoundary_def {q n : ℕ} (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ)
    (ξ : ℝ × (Fin q → ℝ) → ℝ) (φ : ℝ × (Fin q → ℝ) → (Fin q → ℝ))
    (u : ℝ → Fin q → ℝ) (t : ℝ) :
    noetherBoundary L ξ φ u t =
      ∑ k : Fin (n + 1), ∑ α : Fin q, ∑ j : Fin k.1,
        (-1 : ℝ) ^ j.1 *
          iteratedDeriv (k.1 - 1 - j.1) (fun s ↦ jetChar ξ φ u s α) t *
          iteratedDeriv j.1 (fun s ↦ jetCoordDeriv L s (jetProlong n u s) k α) t := rfl

/-- The **Noether current** (conserved quantity) `B t - (noetherBoundary L ξ φ u t + L * ξ)`
associated with a divergence symmetry `(ξ, φ, B)` of `L`. -/
def noetherCurrent {q n : ℕ} (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ)
    (ξ : ℝ × (Fin q → ℝ) → ℝ) (φ : ℝ × (Fin q → ℝ) → (Fin q → ℝ))
    (B : ℝ → ℝ) (u : ℝ → Fin q → ℝ) (t : ℝ) : ℝ :=
  B t - (noetherBoundary L ξ φ u t + L (t, jetProlong n u t) * ξ (t, u t))

/-- Definitional formula for `Variational.noetherCurrent`. -/
theorem noetherCurrent_def {q n : ℕ} (L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ)
    (ξ : ℝ × (Fin q → ℝ) → ℝ) (φ : ℝ × (Fin q → ℝ) → (Fin q → ℝ))
    (B : ℝ → ℝ) (u : ℝ → Fin q → ℝ) (t : ℝ) :
    noetherCurrent L ξ φ B u t =
      B t - (noetherBoundary L ξ φ u t + L (t, jetProlong n u t) * ξ (t, u t)) := rfl

private theorem hasDerivAt_sum_alternating_iteratedDeriv (k : ℕ) {f g : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (k : ℕ) f t) (hg : ContDiffAt ℝ (k : ℕ) g t) :
    HasDerivAt (fun s ↦ ∑ j : Fin k, (-1 : ℝ) ^ j.1 *
        iteratedDeriv (k - 1 - j.1) f s * iteratedDeriv j.1 g s)
      (iteratedDeriv k f t * g t - (-1 : ℝ) ^ k * f t * iteratedDeriv k g t) t := by
  rcases k with _ | k
  · simp [hasDerivAt_const]
  · have hterm : ∀ j : Fin (k + 1),
        HasDerivAt (fun s ↦ (-1 : ℝ) ^ j.1 *
            iteratedDeriv (k - j.1) f s * iteratedDeriv j.1 g s)
          ((-1 : ℝ) ^ j.1 * iteratedDeriv (k - j.1 + 1) f t * iteratedDeriv j.1 g t +
            (-1 : ℝ) ^ j.1 * iteratedDeriv (k - j.1) f t * iteratedDeriv (j.1 + 1) g t) t := by
      intro j
      have hf_j : DifferentiableAt ℝ (iteratedDeriv (k - j.1) f) t :=
        (contDiffAt_iteratedDeriv_of_contDiffAt (m := 1) (k := k - j.1)
          (hf.of_le (by exact_mod_cast show 1 + (k - j.1) ≤ k + 1 by omega))).differentiableAt
          one_ne_zero
      have hg_j : DifferentiableAt ℝ (iteratedDeriv j.1 g) t :=
        (contDiffAt_iteratedDeriv_of_contDiffAt (m := 1) (k := j.1)
          (hg.of_le (by exact_mod_cast show 1 + j.1 ≤ k + 1 by omega))).differentiableAt
          one_ne_zero
      have hf' : HasDerivAt (fun s ↦ (-1 : ℝ) ^ j.1 * iteratedDeriv (k - j.1) f s)
          ((-1 : ℝ) ^ j.1 * iteratedDeriv (k - j.1 + 1) f t) t := by
        simpa only [← iteratedDeriv_succ] using hf_j.hasDerivAt.const_mul ((-1 : ℝ) ^ j.1)
      have hg' : HasDerivAt (iteratedDeriv j.1 g) (iteratedDeriv (j.1 + 1) g t) t := by
        simpa only [← iteratedDeriv_succ] using hg_j.hasDerivAt
      simpa only [mul_assoc] using hf'.fun_mul hg'
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j).congr_deriv ?_
    rw [Finset.sum_add_distrib]
    have h1 : (∑ j : Fin (k + 1), (-1 : ℝ) ^ j.1 *
          iteratedDeriv (k - j.1 + 1) f t * iteratedDeriv j.1 g t) =
        iteratedDeriv (k + 1) f t * g t +
          ∑ j : Fin k, (-1 : ℝ) ^ (j.1 + 1) *
            iteratedDeriv (k - j.1) f t * iteratedDeriv (j.1 + 1) g t := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Nat.sub_zero, one_mul, iteratedDeriv_zero,
        Fin.val_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show k - (j.1 + 1) + 1 = k - j.1 by omega]
    have h2 : (∑ j : Fin (k + 1), (-1 : ℝ) ^ j.1 *
          iteratedDeriv (k - j.1) f t * iteratedDeriv (j.1 + 1) g t) =
        (∑ j : Fin k, (-1 : ℝ) ^ j.1 *
          iteratedDeriv (k - j.1) f t * iteratedDeriv (j.1 + 1) g t) +
          (-1 : ℝ) ^ k * f t * iteratedDeriv (k + 1) g t := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.val_last, iteratedDeriv_zero]
    have hcancel : (∑ j : Fin k, (-1 : ℝ) ^ (j.1 + 1) *
          iteratedDeriv (k - j.1) f t * iteratedDeriv (j.1 + 1) g t) +
        (∑ j : Fin k, (-1 : ℝ) ^ j.1 *
          iteratedDeriv (k - j.1) f t * iteratedDeriv (j.1 + 1) g t) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [pow_succ']; ring
    rw [h1, h2, pow_succ']
    linarith [hcancel]

/-- **Fundamental Noether Differential Identity.** Along a curve `u` of class `C^{\max(2n, 1)}` at
`t`, with `L` of class `C^{n + 1}` at `(t, jetProlong n u t)`, `ξ` of class `C^{\max(n, 1)}` at
`(t, u t)`, and `φ` of class `C^n` at `(t, u t)`, the derivative of
`noetherBoundary L ξ φ u s + L (s, jetProlong n u s) * ξ (s, u s)` at `s = t` equals
`prolongVar L ξ φ u t + L (t, jetProlong n u t) * deriv (fun s ↦ ξ (s, u s)) t -
∑ α, jetChar ξ φ u t α * jetEulerOp L u t α`. -/
theorem hasDerivAt_noetherBoundary_add_mul {q n : ℕ}
    {L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {ξ : ℝ × (Fin q → ℝ) → ℝ}
    {φ : ℝ × (Fin q → ℝ) → (Fin q → ℝ)} {u : ℝ → Fin q → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ (max (2 * n) 1 : ℕ) u t)
    (hL : ContDiffAt ℝ (n + 1 : ℕ) L (t, jetProlong n u t))
    (hξ : ContDiffAt ℝ (max n 1 : ℕ) ξ (t, u t))
    (hφ : ContDiffAt ℝ (n : ℕ) φ (t, u t)) :
    HasDerivAt (fun s ↦ noetherBoundary L ξ φ u s + L (s, jetProlong n u s) * ξ (s, u s))
      (prolongVar L ξ φ u t + L (t, jetProlong n u t) * deriv (fun s ↦ ξ (s, u s)) t -
        ∑ α : Fin q, jetChar ξ φ u t α * jetEulerOp L u t α) t := by
  have hu_n1 : ContDiffAt ℝ (n + 1 : ℕ) u t :=
    hu.of_le (by exact_mod_cast show n + 1 ≤ max (2 * n) 1 by omega)
  have hL_1 : DifferentiableAt ℝ L (t, jetProlong n u t) :=
    (hL.of_le (show (1 : ℕ∞ω) ≤ (n + 1 : ℕ) by norm_cast; omega)).differentiableAt one_ne_zero
  have hξ_1 : DifferentiableAt ℝ (fun s ↦ ξ (s, u s)) t :=
    ((hξ.of_le (show (1 : ℕ∞ω) ≤ (max n 1 : ℕ) by norm_cast; omega)).comp t
      (contDiffAt_id.prodMk (hu.of_le
        (by exact_mod_cast show 1 ≤ max (2 * n) 1 by omega)))).differentiableAt one_ne_zero
  have hA : HasDerivAt (noetherBoundary L ξ φ u)
      (∑ k : Fin (n + 1), ∑ α : Fin q,
        (iteratedDeriv k.1 (fun s ↦ jetChar ξ φ u s α) t *
            jetCoordDeriv L t (jetProlong n u t) k α -
          (-1 : ℝ) ^ k.1 * jetChar ξ φ u t α *
            iteratedDeriv k.1 (fun s ↦ jetCoordDeriv L s (jetProlong n u s) k α) t)) t := by
    refine HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun α _ ↦ ?_
    have hf : ContDiffAt ℝ (k.1 : ℕ) (fun s ↦ jetChar ξ φ u s α) t :=
      contDiffAt_jetChar (hξ.of_le (by exact_mod_cast show k.1 ≤ max n 1 by omega))
        (hφ.of_le (by exact_mod_cast Nat.le_of_lt_succ k.2))
        (hu.of_le (by exact_mod_cast show k.1 + 1 ≤ max (2 * n) 1 by omega)) α
    have hg : ContDiffAt ℝ (k.1 : ℕ) (fun s ↦ jetCoordDeriv L s (jetProlong n u s) k α) t :=
      contDiffAt_jetCoordDeriv_comp
        (hL.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ k.2)))
        (contDiffAt_jetProlong n (hu.of_le
          (by exact_mod_cast show k.1 + n ≤ max (2 * n) 1 by omega))) k α
    simpa [iteratedDeriv_zero] using hasDerivAt_sum_alternating_iteratedDeriv k.1 hf hg
  have hLξ : HasDerivAt (fun s ↦ L (s, jetProlong n u s) * ξ (s, u s))
      (totalDerivJet L t (jetProlong (n + 1) u t) * ξ (t, u t) +
        L (t, jetProlong n u t) * deriv (fun s ↦ ξ (s, u s)) t) t :=
    (hasDerivAt_comp_jetProlong hu_n1 hL_1).mul hξ_1.hasDerivAt
  refine (hA.add hLξ).congr_deriv ?_
  have hsplit : (∑ k : Fin (n + 1), ∑ α : Fin q,
      (iteratedDeriv k.1 (fun s ↦ jetChar ξ φ u s α) t *
          jetCoordDeriv L t (jetProlong n u t) k α -
        (-1 : ℝ) ^ k.1 * jetChar ξ φ u t α *
          iteratedDeriv k.1 (fun s ↦ jetCoordDeriv L s (jetProlong n u s) k α) t)) =
      (∑ k : Fin (n + 1), ∑ α : Fin q,
        iteratedDeriv k.1 (fun s ↦ jetChar ξ φ u s α) t *
          jetCoordDeriv L t (jetProlong n u t) k α) -
      ∑ α : Fin q, jetChar ξ φ u t α * jetEulerOp L u t α := by
    simp only [Finset.sum_sub_distrib, jetEulerOp_def, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, totalDerivJet_def]
  have hcast : (fun k : Fin (n + 1) ↦ jetProlong (n + 1) u t k.castSucc) = jetProlong n u t := by
    ext k α; simp [jetProlong_apply, Fin.val_castSucc]
  rw [hcast, add_mul, Finset.sum_mul]
  have hcomb : (∑ k : Fin (n + 1), ∑ α : Fin q,
        iteratedDeriv k.1 (fun s ↦ jetChar ξ φ u s α) t *
          jetCoordDeriv L t (jetProlong n u t) k α) +
      (∑ k : Fin (n + 1), ∑ α : Fin q,
        jetProlong (n + 1) u t k.succ α *
          jetCoordDeriv L t (jetProlong n u t) k α) * ξ (t, u t) =
      ∑ k : Fin (n + 1), ∑ α : Fin q,
        jetProlongCoeff ξ φ u k.1 t α * jetCoordDeriv L t (jetProlong n u t) k α := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hcoord : jetProlong (n + 1) u t k.succ α =
        iteratedDeriv (k.1 + 1) (fun s ↦ u s α) t := by
      have hu_k1 : ContDiffAt ℝ (k.1 + 1 : ℕ) u t :=
        hu_n1.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ k.2))
      rw [jetProlong_apply, Fin.val_succ, iteratedDeriv_coord_eq hu_k1 α]
    rw [hcoord, jetProlongCoeff_def]
    ring
  rw [prolongVar_def]
  simp only [Finset.sum_mul] at hcomb ⊢
  linarith [hcomb, mul_comm (ξ (t, u t)) (jetTimeDeriv L t (jetProlong n u t))]

/-- **Pointwise Noether conservation law.** Under the regularity hypotheses of
`Variational.hasDerivAt_noetherBoundary_add_mul`, if `B` is differentiable at `t`,
`prolongVar L ξ φ u t + L * deriv (fun s ↦ ξ (s, u s)) t = deriv B t`, and
`jetEulerOp L u t α = 0` for all `α`, then `noetherCurrent L ξ φ B u` has derivative `0` at `t`. -/
theorem hasDerivAt_noetherCurrent {q n : ℕ}
    {L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {ξ : ℝ × (Fin q → ℝ) → ℝ}
    {φ : ℝ × (Fin q → ℝ) → (Fin q → ℝ)} {B : ℝ → ℝ} {u : ℝ → Fin q → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ (max (2 * n) 1 : ℕ) u t)
    (hL : ContDiffAt ℝ (n + 1 : ℕ) L (t, jetProlong n u t))
    (hξ : ContDiffAt ℝ (max n 1 : ℕ) ξ (t, u t))
    (hφ : ContDiffAt ℝ (n : ℕ) φ (t, u t))
    (hB : DifferentiableAt ℝ B t)
    (hsym : prolongVar L ξ φ u t + L (t, jetProlong n u t) * deriv (fun s ↦ ξ (s, u s)) t =
      deriv B t)
    (hEL : ∀ α : Fin q, jetEulerOp L u t α = 0) :
    HasDerivAt (noetherCurrent L ξ φ B u) 0 t := by
  have hbase := hasDerivAt_noetherBoundary_add_mul hu hL hξ hφ
  have hcur : noetherCurrent L ξ φ B u =
      fun s ↦ B s - (noetherBoundary L ξ φ u s + L (s, jetProlong n u s) * ξ (s, u s)) := by
    ext s; exact noetherCurrent_def L ξ φ B u s
  rw [hcur]
  refine (hB.hasDerivAt.sub hbase).congr_deriv ?_
  simp [hsym, hEL]

/-- **Noether's Theorem for divergence symmetries.** If on `Ioo a b`, `u` solves
`jetEulerOp L u = 0` and `(ξ, φ, B)` satisfies the divergence symmetry identity
`prolongVar L ξ φ u t + L * deriv (fun s ↦ ξ (s, u s)) t = deriv B t`, then
`noetherCurrent L ξ φ B u` is constant on `Ioo a b`. -/
theorem noetherCurrent_const_of_divergenceSymmetry {q n : ℕ}
    {L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {ξ : ℝ × (Fin q → ℝ) → ℝ}
    {φ : ℝ × (Fin q → ℝ) → (Fin q → ℝ)} {B : ℝ → ℝ} {u : ℝ → Fin q → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Ioo a b, ContDiffAt ℝ (max (2 * n) 1 : ℕ) u t)
    (hL : ∀ t ∈ Ioo a b, ContDiffAt ℝ (n + 1 : ℕ) L (t, jetProlong n u t))
    (hξ : ∀ t ∈ Ioo a b, ContDiffAt ℝ (max n 1 : ℕ) ξ (t, u t))
    (hφ : ∀ t ∈ Ioo a b, ContDiffAt ℝ (n : ℕ) φ (t, u t))
    (hB : ∀ t ∈ Ioo a b, DifferentiableAt ℝ B t)
    (hsym : ∀ t ∈ Ioo a b,
      prolongVar L ξ φ u t + L (t, jetProlong n u t) * deriv (fun s ↦ ξ (s, u s)) t = deriv B t)
    (hEL : ∀ t ∈ Ioo a b, ∀ α : Fin q, jetEulerOp L u t α = 0)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (ht₁ : t₁ ∈ Ioo a b) :
    noetherCurrent L ξ φ B u t₀ = noetherCurrent L ξ φ B u t₁ := by
  have hd : ∀ t ∈ Ioo a b, HasDerivAt (noetherCurrent L ξ φ B u) 0 t := fun t ht ↦
    hasDerivAt_noetherCurrent (hu t ht) (hL t ht) (hξ t ht) (hφ t ht) (hB t ht)
      (hsym t ht) (hEL t ht)
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₀ ht₁

/-- **Noether's Theorem for variational symmetries (`B = 0`).** -/
theorem noetherCurrent_const_of_variationalSymmetry {q n : ℕ}
    {L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ} {ξ : ℝ × (Fin q → ℝ) → ℝ}
    {φ : ℝ × (Fin q → ℝ) → (Fin q → ℝ)} {u : ℝ → Fin q → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Ioo a b, ContDiffAt ℝ (max (2 * n) 1 : ℕ) u t)
    (hL : ∀ t ∈ Ioo a b, ContDiffAt ℝ (n + 1 : ℕ) L (t, jetProlong n u t))
    (hξ : ∀ t ∈ Ioo a b, ContDiffAt ℝ (max n 1 : ℕ) ξ (t, u t))
    (hφ : ∀ t ∈ Ioo a b, ContDiffAt ℝ (n : ℕ) φ (t, u t))
    (hsym : ∀ t ∈ Ioo a b,
      prolongVar L ξ φ u t + L (t, jetProlong n u t) * deriv (fun s ↦ ξ (s, u s)) t = 0)
    (hEL : ∀ t ∈ Ioo a b, ∀ α : Fin q, jetEulerOp L u t α = 0)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (ht₁ : t₁ ∈ Ioo a b) :
    noetherCurrent L ξ φ 0 u t₀ = noetherCurrent L ξ φ 0 u t₁ :=
  noetherCurrent_const_of_divergenceSymmetry hu hL hξ hφ
    (fun _ _ ↦ differentiableAt_const (0 : ℝ))
    (fun t ht ↦ by simpa using hsym t ht) hEL ht₀ ht₁

/-- Closed form of `Variational.noetherCurrent` at order `n = 1`. -/
theorem noetherCurrent_one {q : ℕ} (L : ℝ × (Fin 2 → Fin q → ℝ) → ℝ)
    (ξ : ℝ × (Fin q → ℝ) → ℝ) (φ : ℝ × (Fin q → ℝ) → (Fin q → ℝ))
    (B : ℝ → ℝ) (u : ℝ → Fin q → ℝ) (t : ℝ) :
    noetherCurrent L ξ φ B u t =
      B t - (∑ α : Fin q, jetChar ξ φ u t α * jetCoordDeriv L t (jetProlong 1 u t) 1 α +
        L (t, jetProlong 1 u t) * ξ (t, u t)) := by
  simp [noetherCurrent, noetherBoundary, Fin.sum_univ_two]

/-- Closed form of `Variational.noetherCurrent` for scalar curves (`q = 1`) at order `n = 2`. -/
theorem noetherCurrent_two_scalar (L : ℝ × (Fin 3 → Fin 1 → ℝ) → ℝ)
    (ξ : ℝ × (Fin 1 → ℝ) → ℝ) (φ : ℝ × (Fin 1 → ℝ) → (Fin 1 → ℝ))
    (B : ℝ → ℝ) (u : ℝ → Fin 1 → ℝ) (t : ℝ) :
    noetherCurrent L ξ φ B u t =
      B t - (jetChar ξ φ u t 0 * (jetCoordDeriv L t (jetProlong 2 u t) 1 0 -
          deriv (fun s ↦ jetCoordDeriv L s (jetProlong 2 u s) 2 0) t) +
        deriv (fun s ↦ jetChar ξ φ u s 0) t * jetCoordDeriv L t (jetProlong 2 u t) 2 0 +
        L (t, jetProlong 2 u t) * ξ (t, u t)) := by
  rw [noetherCurrent_def, noetherBoundary_def, Fin.sum_univ_three]
  simp [Fin.sum_univ_two]
  ring

end Noether

end Variational
