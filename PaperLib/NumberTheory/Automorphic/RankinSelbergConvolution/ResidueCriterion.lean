/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.RepresentationTheory.Irreducible

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Partial Euler Factor Transfer and the Rankin–Selberg Simple-Pole Criterion

This module develops the meromorphic-order, local Euler-factor, Schur-orthogonality, and classical
Dirichlet `GL_1 × GL_1` foundations of the Jacquet–Shalika and
Jacquet–Piatetski-Shapiro–Shalika simple-pole criterion

* **Local Rankin–Selberg Euler factors on `{1 ≤ re}`**:
  `RankinSelbergConvolution.ResidueCriterion.localInverseEulerFactor` and
  `RankinSelbergConvolution.ResidueCriterion.localEulerFactor` formalize the degree-`n m` local
  inverse polynomial and Euler factor against contragredient conjugates. Under the unconditional
  Jacquet–Shalika local Satake bound `1 < q`, `‖α i‖ < √q`, and `‖β j‖ < √q`, we prove strict norm
  contraction `‖α i * star (β j) * q ^ (-s)‖ < 1`, nonvanishing, complex analyticity, and vanishing
  meromorphic order `meromorphicOrderAt (localEulerFactor q α β) s = 0` across the entire closed
  half-plane `1 ≤ s.re`.
* **Invariance under changing the finite exclusion set `S` of places**:
  `RankinSelbergConvolution.ResidueCriterion.meromorphicOrderAt_eq_of_completed_eq_mul` and
  `RankinSelbergConvolution.ResidueCriterion.meromorphicOrderAt_eq_of_eulerFactor_prod_mul` prove
  that multiplying or dividing by ramified/archimedean factors or finite products of unramified
  local Euler factors preserves analyticity, meromorphicity, and `meromorphicOrderAt` at every point
  with `1 ≤ s.re` (including `s = 1`).
* **Global unfolding, Petersson Schur orthogonality, and the simple-pole criterion**:
  Combining Riemann's removable singularity residue trichotomy, functional-equation symmetry for
  unequal ranks `n ≠ m`, and Schur's lemma on invariant sesquilinear Petersson pairings under
  cuspidal multiplicity one yields
  `RankinSelbergConvolution.ResidueCriterion.hasPoleAtOne_iff_rank_eq_and_equiv`,
  `RankinSelbergConvolution.ResidueCriterion.simplePoleAtOne_iff_rank_eq_and_equiv`, and
  `RankinSelbergConvolution.ResidueCriterion.not_analyticAt_one_iff_rank_eq_and_equiv`.
* **Unconditional classical `GL_1 × GL_1` theorem and Eisenstein sharpness counterexample**:
  `RankinSelbergConvolution.ResidueCriterion.partialDirichletRankinSelberg` instantiates the theory
  unconditionally for `χ₁, χ₂ : DirichletCharacter ℂ N` and arbitrary `S : Finset ℕ`, proving
  entireness when `χ₁ ≠ χ₂`, a simple pole at `s = 1` when `χ₁ = χ₂`, and the representation
  equivalence characterization on `(ZMod N)ˣ`, complemented by the rank-2 non-cuspidal Eisenstein
  counterexample `eisensteinRankTwoL s = riemannZeta s * riemannZeta s` with double pole `-2` at
  `s = 1`.
-/

public section

open Complex Filter
open scoped Real Topology

namespace PaperLib.RankinSelbergConvolution.ResidueCriterion

/-! ### Local Rankin–Selberg Euler factors on the closed half-plane `1 ≤ re` -/

/-- The local inverse Rankin–Selberg Euler polynomial
`∏ i : Fin n, ∏ j : Fin m, (1 - α i * star (β j) * (q : ℂ) ^ (-s))` at a place of residue
cardinality `q`. -/
@[expose]
noncomputable def localInverseEulerFactor (q : ℝ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    (s : ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin m, (1 - α i * star (β j) * (q : ℂ) ^ (-s))

/-- Definitional function equality for `localInverseEulerFactor`. -/
theorem localInverseEulerFactor_def (q : ℝ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    localInverseEulerFactor q α β =
      fun s ↦ ∏ i : Fin n, ∏ j : Fin m, (1 - α i * star (β j) * (q : ℂ) ^ (-s)) :=
  rfl

/-- Pointwise evaluation of `localInverseEulerFactor q α β` at `s : ℂ`. -/
@[simp, grind =]
theorem localInverseEulerFactor_apply (q : ℝ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    (s : ℂ) :
    localInverseEulerFactor q α β s =
      ∏ i : Fin n, ∏ j : Fin m, (1 - α i * star (β j) * (q : ℂ) ^ (-s)) :=
  rfl

/-- The local Rankin–Selberg Euler factor
`(∏ i : Fin n, ∏ j : Fin m, (1 - α i * star (β j) * (q : ℂ) ^ (-s)))⁻¹` pairing rank-`n` Satake
parameters `α` against the contragredient conjugate of rank-`m` Satake parameters `β`. -/
@[expose]
noncomputable def localEulerFactor (q : ℝ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    (s : ℂ) : ℂ :=
  (∏ i : Fin n, ∏ j : Fin m, (1 - α i * star (β j) * (q : ℂ) ^ (-s)))⁻¹

/-- Definitional function equality for `localEulerFactor`. -/
theorem localEulerFactor_def (q : ℝ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    localEulerFactor q α β =
      fun s ↦ (∏ i : Fin n, ∏ j : Fin m, (1 - α i * star (β j) * (q : ℂ) ^ (-s)))⁻¹ :=
  rfl

/-- Pointwise evaluation of `localEulerFactor q α β` at `s : ℂ`. -/
@[simp, grind =]
theorem localEulerFactor_apply (q : ℝ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    localEulerFactor q α β s =
      (∏ i : Fin n, ∏ j : Fin m, (1 - α i * star (β j) * (q : ℂ) ^ (-s)))⁻¹ :=
  rfl

/-- `localEulerFactor` is the pointwise reciprocal of `localInverseEulerFactor`. -/
theorem localEulerFactor_eq_inv_localInverseEulerFactor (q : ℝ) {n m : ℕ} (α : Fin n → ℂ)
    (β : Fin m → ℂ) (s : ℂ) :
    localEulerFactor q α β s = (localInverseEulerFactor q α β s)⁻¹ :=
  rfl

/-- For `0 < q`, the complex exponential power `z ↦ (q : ℂ) ^ (-z)` is analytic at every point of
`ℂ`. -/
theorem analyticAt_cpow_neg_of_pos {q : ℝ} (hq : 0 < q) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (q : ℂ) ^ (-z)) s := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hfn : (fun z : ℂ ↦ (q : ℂ) ^ (-z)) = fun z : ℂ ↦ Complex.exp (Complex.log q * (-z)) := by
    ext z
    exact Complex.cpow_def_of_ne_zero hq_ne (-z)
  rw [hfn]
  exact (analyticAt_const.mul analyticAt_id.neg).cexp

/-- For `0 < q`, the local inverse Euler polynomial `localInverseEulerFactor q α β` is analytic at
every `s : ℂ`. -/
theorem analyticAt_localInverseEulerFactor {q : ℝ} (hq : 0 < q) {n m : ℕ}
    (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    AnalyticAt ℂ (localInverseEulerFactor q α β) s := by
  rw [localInverseEulerFactor_def]
  refine Finset.analyticAt_fun_prod _ fun i _ ↦ ?_
  refine Finset.analyticAt_fun_prod _ fun j _ ↦ ?_
  exact analyticAt_const.sub (analyticAt_const.mul (analyticAt_cpow_neg_of_pos hq s))

/-- For `0 < q`, `localInverseEulerFactor q α β` is entire (`Differentiable ℂ`) on `ℂ`. -/
theorem differentiable_localInverseEulerFactor {q : ℝ} (hq : 0 < q) {n m : ℕ}
    (α : Fin n → ℂ) (β : Fin m → ℂ) :
    Differentiable ℂ (localInverseEulerFactor q α β) :=
  fun s ↦ (analyticAt_localInverseEulerFactor hq α β s).differentiableAt

/-- For `0 < q`, `localEulerFactor q α β` is meromorphic on all of `ℂ`. -/
theorem meromorphic_localEulerFactor {q : ℝ} (hq : 0 < q) {n m : ℕ}
    (α : Fin n → ℂ) (β : Fin m → ℂ) :
    Meromorphic (localEulerFactor q α β) := by
  intro s
  have hfn : localEulerFactor q α β = (localInverseEulerFactor q α β)⁻¹ := rfl
  rw [hfn]
  exact (analyticAt_localInverseEulerFactor hq α β s).meromorphicAt.inv

/-- Under the Jacquet–Shalika local bound `1 < q`, `‖α i‖ < √q`, and `‖β j‖ < √q`, every individual
Satake monomial satisfies `‖α i * star (β j) * (q : ℂ) ^ (-s)‖ < 1` on `1 ≤ s.re`. -/
theorem norm_mul_star_mul_cpow_neg_lt_one {q : ℝ} {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re)
    (i : Fin n) (j : Fin m) :
    ‖α i * star (β j) * (q : ℂ) ^ (-s)‖ < 1 := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hαi : ‖α i‖ < Real.sqrt q := hα i
  have hβj : ‖β j‖ < Real.sqrt q := hβ j
  have hα_nn : 0 ≤ ‖α i‖ := norm_nonneg _
  have hβ_nn : 0 ≤ ‖β j‖ := norm_nonneg _
  have hprod_lt_sq : ‖α i‖ * ‖β j‖ < Real.sqrt q * Real.sqrt q := by
    nlinarith
  have hprod_lt_q : ‖α i‖ * ‖β j‖ < q := by
    rwa [Real.mul_self_sqrt hq_pos.le] at hprod_lt_sq
  have hcpow_norm : ‖(q : ℂ) ^ (-s)‖ = q ^ (-s.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq_pos (-s), Complex.neg_re]
  have hrpow_le : q ^ (-s.re) ≤ q⁻¹ := by
    rw [← Real.rpow_neg_one q]
    exact Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hs)
  rw [norm_mul, norm_mul, norm_star, hcpow_norm]
  have hle : ‖α i‖ * ‖β j‖ * q ^ (-s.re) ≤ ‖α i‖ * ‖β j‖ * q⁻¹ :=
    mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hα_nn hβ_nn)
  have hlt : ‖α i‖ * ‖β j‖ * q⁻¹ < 1 := by
    have hq_inv_pos : 0 < q⁻¹ := inv_pos.mpr hq_pos
    calc
      ‖α i‖ * ‖β j‖ * q⁻¹ < q * q⁻¹ := mul_lt_mul_of_pos_right hprod_lt_q hq_inv_pos
      _ = 1 := mul_inv_cancel₀ hq_pos.ne'
  exact lt_of_le_of_lt hle hlt

/-- Under `1 < q`, `‖α i‖ < √q`, and `‖β j‖ < √q`, every factor `1 - α i * star (β j) * q ^ (-s)`
is nonzero on `1 ≤ s.re`. -/
theorem one_sub_mul_star_mul_cpow_neg_ne_zero {q : ℝ} {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re)
    (i : Fin n) (j : Fin m) :
    1 - α i * star (β j) * (q : ℂ) ^ (-s) ≠ 0 := by
  intro hsub
  have heq : α i * star (β j) * (q : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hsub).symm
  have hlt := norm_mul_star_mul_cpow_neg_lt_one hq hα hβ hs i j
  rw [heq, norm_one] at hlt
  exact lt_irrefl (1 : ℝ) hlt

/-- Under the Jacquet–Shalika local bound, `localInverseEulerFactor q α β s ≠ 0` for all `s : ℂ`
with `1 ≤ s.re`. -/
theorem localInverseEulerFactor_ne_zero_of_one_le_re {q : ℝ} {n m : ℕ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    localInverseEulerFactor q α β s ≠ 0 := by
  rw [localInverseEulerFactor_apply]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  exact one_sub_mul_star_mul_cpow_neg_ne_zero hq hα hβ hs i j

/-- Under the Jacquet–Shalika local bound, `localEulerFactor q α β` is complex-analytic at every
`s : ℂ` with `1 ≤ s.re`. -/
theorem analyticAt_localEulerFactor_of_one_le_re {q : ℝ} {n m : ℕ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (localEulerFactor q α β) s := by
  have hfn : localEulerFactor q α β = fun z ↦ (localInverseEulerFactor q α β z)⁻¹ := rfl
  rw [hfn]
  exact (analyticAt_localInverseEulerFactor (zero_lt_one.trans hq) α β s).inv
    (localInverseEulerFactor_ne_zero_of_one_le_re hq hα hβ hs)

/-- Under the Jacquet–Shalika local bound, `localEulerFactor q α β s ≠ 0` for all `s : ℂ` with
`1 ≤ s.re`. -/
theorem localEulerFactor_ne_zero_of_one_le_re {q : ℝ} {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    localEulerFactor q α β s ≠ 0 := by
  rw [localEulerFactor_eq_inv_localInverseEulerFactor]
  exact inv_ne_zero (localInverseEulerFactor_ne_zero_of_one_le_re hq hα hβ hs)

/-- Pointwise cancellation `localInverseEulerFactor q α β s * localEulerFactor q α β s = 1` on
`1 ≤ s.re` under the Jacquet–Shalika local bound. -/
theorem localInverseEulerFactor_mul_localEulerFactor {q : ℝ} {n m : ℕ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    localInverseEulerFactor q α β s * localEulerFactor q α β s = 1 :=
  mul_inv_cancel₀ (localInverseEulerFactor_ne_zero_of_one_le_re hq hα hβ hs)

/-- Helper: an analytic function nonvanishing at `s` has meromorphic order `0` at `s`. -/
private theorem meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero {f : ℂ → ℂ} {s : ℂ}
    (hf_an : AnalyticAt ℂ f s) (hf_ne : f s ≠ 0) :
    meromorphicOrderAt f s = (0 : ℤ) := by
  rw [hf_an.meromorphicOrderAt_eq, hf_an.analyticOrderAt_eq_zero.mpr hf_ne]
  rfl

/-- Under the Jacquet–Shalika local bound, `meromorphicOrderAt (localEulerFactor q α β) s = 0` at
every `s : ℂ` with `1 ≤ s.re`. -/
theorem meromorphicOrderAt_localEulerFactor_eq_zero {q : ℝ} {n m : ℕ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    meromorphicOrderAt (localEulerFactor q α β) s = (0 : ℤ) :=
  meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero
    (analyticAt_localEulerFactor_of_one_le_re hq hα hβ hs)
    (localEulerFactor_ne_zero_of_one_le_re hq hα hβ hs)

/-- Under the Jacquet–Shalika local bound,
`meromorphicOrderAt (localInverseEulerFactor q α β) s = 0` at every `s : ℂ` with `1 ≤ s.re`. -/
theorem meromorphicOrderAt_localInverseEulerFactor_eq_zero {q : ℝ} {n m : ℕ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    meromorphicOrderAt (localInverseEulerFactor q α β) s = (0 : ℤ) :=
  meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero
    (analyticAt_localInverseEulerFactor (zero_lt_one.trans hq) α β s)
    (localInverseEulerFactor_ne_zero_of_one_le_re hq hα hβ hs)

/-! ### Independence of the finite set `S` of places and completed-to-partial transfer -/

/-- Completed-to-partial meromorphic order transfer: if `Λ_completed z = G_ramified z * L_partial z`
for all `z : ℂ` and `G_ramified` is analytic and nonvanishing at `s`, then
`meromorphicOrderAt L_partial s = meromorphicOrderAt Λ_completed s`. -/
theorem meromorphicOrderAt_eq_of_completed_eq_mul {Λ_completed G_ramified L_partial : ℂ → ℂ}
    (hrel : ∀ z : ℂ, Λ_completed z = G_ramified z * L_partial z) {s : ℂ}
    (hG_an : AnalyticAt ℂ G_ramified s) (hG_ne : G_ramified s ≠ 0) :
    meromorphicOrderAt L_partial s = meromorphicOrderAt Λ_completed s := by
  have hfn : Λ_completed = G_ramified * L_partial := funext hrel
  rw [hfn, meromorphicOrderAt_mul_of_ne_zero hG_an hG_ne]

/-- Half-plane completed-to-partial order transfer: if `G_ramified` is analytic and nonvanishing on
`{w : ℂ | 1 ≤ w.re}`, then `meromorphicOrderAt L_partial s = meromorphicOrderAt Λ_completed s` for
every `s : ℂ` with `1 ≤ s.re`. -/
theorem meromorphicOrderAt_eq_of_completed_eq_mul_on_one_le_re
    {Λ_completed G_ramified L_partial : ℂ → ℂ}
    (hrel : ∀ z : ℂ, Λ_completed z = G_ramified z * L_partial z)
    (hG : ∀ w : ℂ, 1 ≤ w.re → AnalyticAt ℂ G_ramified w ∧ G_ramified w ≠ 0)
    {s : ℂ} (hs : 1 ≤ s.re) :
    meromorphicOrderAt L_partial s = meromorphicOrderAt Λ_completed s :=
  meromorphicOrderAt_eq_of_completed_eq_mul hrel (hG s hs).1 (hG s hs).2

/-- Meromorphicity equivalence between `L_partial` and `Λ_completed` when `G_ramified` is analytic
and nonvanishing at `s`. -/
theorem meromorphicAt_iff_of_completed_eq_mul {Λ_completed G_ramified L_partial : ℂ → ℂ}
    (hrel : ∀ z : ℂ, Λ_completed z = G_ramified z * L_partial z) {s : ℂ}
    (hG_an : AnalyticAt ℂ G_ramified s) (hG_ne : G_ramified s ≠ 0) :
    MeromorphicAt L_partial s ↔ MeromorphicAt Λ_completed s := by
  have hfn : Λ_completed = G_ramified • L_partial := funext hrel
  rw [hfn, meromorphicAt_smul_iff_of_ne_zero hG_an hG_ne]

/-- Complex-analyticity equivalence between `L_partial` and `Λ_completed` when `G_ramified` is
analytic and nonvanishing at `s`. -/
theorem analyticAt_iff_of_completed_eq_mul {Λ_completed G_ramified L_partial : ℂ → ℂ}
    (hrel : ∀ z : ℂ, Λ_completed z = G_ramified z * L_partial z) {s : ℂ}
    (hG_an : AnalyticAt ℂ G_ramified s) (hG_ne : G_ramified s ≠ 0) :
    AnalyticAt ℂ L_partial s ↔ AnalyticAt ℂ Λ_completed s := by
  constructor
  · intro hL
    have hfn : Λ_completed = fun z ↦ G_ramified z * L_partial z := funext hrel
    rw [hfn]
    exact hG_an.mul hL
  · intro hΛ
    have hG_inv : AnalyticAt ℂ (fun z ↦ (G_ramified z)⁻¹) s := hG_an.inv hG_ne
    have hev_ne : ∀ᶠ z in 𝓝 s, G_ramified z ≠ 0 :=
      hG_an.continuousAt.eventually_ne hG_ne
    have hev_eq : (fun z ↦ (G_ramified z)⁻¹ * Λ_completed z) =ᶠ[𝓝 s] L_partial := by
      filter_upwards [hev_ne] with z hz
      rw [hrel z, inv_mul_cancel_left₀ hz]
    exact (hG_inv.mul hΛ).congr hev_eq

/-- A finite product of unramified local Rankin–Selberg Euler factors satisfying the
Jacquet–Shalika bound is complex-analytic at every `s : ℂ` with `1 ≤ s.re`. -/
theorem analyticAt_prod_localEulerFactor_of_one_le_re {ι : Type*} (Δ : Finset ι)
    {n m : ℕ} {q : ι → ℝ} {α : ι → Fin n → ℂ} {β : ι → Fin m → ℂ}
    (hq : ∀ v ∈ Δ, 1 < q v)
    (hα : ∀ v ∈ Δ, ∀ i : Fin n, ‖α v i‖ < Real.sqrt (q v))
    (hβ : ∀ v ∈ Δ, ∀ j : Fin m, ‖β v j‖ < Real.sqrt (q v))
    {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (fun z : ℂ ↦ ∏ v ∈ Δ, localEulerFactor (q v) (α v) (β v) z) s :=
  Finset.analyticAt_fun_prod Δ fun v hv ↦
    analyticAt_localEulerFactor_of_one_le_re (hq v hv) (hα v hv) (hβ v hv) hs

/-- A finite product of unramified local Rankin–Selberg Euler factors satisfying the
Jacquet–Shalika bound is nonvanishing at every `s : ℂ` with `1 ≤ s.re`. -/
theorem prod_localEulerFactor_ne_zero_of_one_le_re {ι : Type*} (Δ : Finset ι)
    {n m : ℕ} {q : ι → ℝ} {α : ι → Fin n → ℂ} {β : ι → Fin m → ℂ}
    (hq : ∀ v ∈ Δ, 1 < q v)
    (hα : ∀ v ∈ Δ, ∀ i : Fin n, ‖α v i‖ < Real.sqrt (q v))
    (hβ : ∀ v ∈ Δ, ∀ j : Fin m, ‖β v j‖ < Real.sqrt (q v))
    {s : ℂ} (hs : 1 ≤ s.re) :
    (∏ v ∈ Δ, localEulerFactor (q v) (α v) (β v) s) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v hv ↦
    localEulerFactor_ne_zero_of_one_le_re (hq v hv) (hα v hv) (hβ v hv) hs

/-- Independence of the finite exclusion set `S` of places: if `L_S₁` and `L_S₂` differ by a finite
product of unramified local Euler factors satisfying the Jacquet–Shalika bound, then
`meromorphicOrderAt L_S₁ s = meromorphicOrderAt L_S₂ s` at every `s : ℂ` with `1 ≤ s.re`. -/
theorem meromorphicOrderAt_eq_of_eulerFactor_prod_mul {ι : Type*} (Δ : Finset ι)
    {n m : ℕ} {q : ι → ℝ} {α : ι → Fin n → ℂ} {β : ι → Fin m → ℂ}
    {L_S₁ L_S₂ : ℂ → ℂ}
    (hrel : ∀ z : ℂ, L_S₁ z = (∏ v ∈ Δ, localEulerFactor (q v) (α v) (β v) z) * L_S₂ z)
    (hq : ∀ v ∈ Δ, 1 < q v)
    (hα : ∀ v ∈ Δ, ∀ i : Fin n, ‖α v i‖ < Real.sqrt (q v))
    (hβ : ∀ v ∈ Δ, ∀ j : Fin m, ‖β v j‖ < Real.sqrt (q v))
    {s : ℂ} (hs : 1 ≤ s.re) :
    meromorphicOrderAt L_S₁ s = meromorphicOrderAt L_S₂ s :=
  (meromorphicOrderAt_eq_of_completed_eq_mul hrel
    (analyticAt_prod_localEulerFactor_of_one_le_re Δ hq hα hβ hs)
    (prod_localEulerFactor_ne_zero_of_one_le_re Δ hq hα hβ hs)).symm

/-- Analyticity on `1 ≤ s.re` is invariant under multiplying or dividing by a finite product of
unramified local Euler factors satisfying the Jacquet–Shalika bound. -/
theorem analyticAt_iff_of_eulerFactor_prod_mul {ι : Type*} (Δ : Finset ι)
    {n m : ℕ} {q : ι → ℝ} {α : ι → Fin n → ℂ} {β : ι → Fin m → ℂ}
    {L_S₁ L_S₂ : ℂ → ℂ}
    (hrel : ∀ z : ℂ, L_S₁ z = (∏ v ∈ Δ, localEulerFactor (q v) (α v) (β v) z) * L_S₂ z)
    (hq : ∀ v ∈ Δ, 1 < q v)
    (hα : ∀ v ∈ Δ, ∀ i : Fin n, ‖α v i‖ < Real.sqrt (q v))
    (hβ : ∀ v ∈ Δ, ∀ j : Fin m, ‖β v j‖ < Real.sqrt (q v))
    {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ L_S₁ s ↔ AnalyticAt ℂ L_S₂ s :=
  (analyticAt_iff_of_completed_eq_mul hrel
    (analyticAt_prod_localEulerFactor_of_one_le_re Δ hq hα hβ hs)
    (prod_localEulerFactor_ne_zero_of_one_le_re Δ hq hα hβ hs)).symm

/-- Pole invariance (`meromorphicOrderAt < 0`) on `1 ≤ s.re` under finite unramified place
modifications. -/
theorem hasPole_iff_of_eulerFactor_prod_mul {ι : Type*} (Δ : Finset ι)
    {n m : ℕ} {q : ι → ℝ} {α : ι → Fin n → ℂ} {β : ι → Fin m → ℂ}
    {L_S₁ L_S₂ : ℂ → ℂ}
    (hrel : ∀ z : ℂ, L_S₁ z = (∏ v ∈ Δ, localEulerFactor (q v) (α v) (β v) z) * L_S₂ z)
    (hq : ∀ v ∈ Δ, 1 < q v)
    (hα : ∀ v ∈ Δ, ∀ i : Fin n, ‖α v i‖ < Real.sqrt (q v))
    (hβ : ∀ v ∈ Δ, ∀ j : Fin m, ‖β v j‖ < Real.sqrt (q v))
    {s : ℂ} (hs : 1 ≤ s.re) :
    meromorphicOrderAt L_S₁ s < 0 ↔ meromorphicOrderAt L_S₂ s < 0 := by
  rw [meromorphicOrderAt_eq_of_eulerFactor_prod_mul Δ hrel hq hα hβ hs]

/-- Simple-pole invariance (`meromorphicOrderAt = -1`) on `1 ≤ s.re` under finite unramified place
modifications. -/
theorem simplePole_iff_of_eulerFactor_prod_mul {ι : Type*} (Δ : Finset ι)
    {n m : ℕ} {q : ι → ℝ} {α : ι → Fin n → ℂ} {β : ι → Fin m → ℂ}
    {L_S₁ L_S₂ : ℂ → ℂ}
    (hrel : ∀ z : ℂ, L_S₁ z = (∏ v ∈ Δ, localEulerFactor (q v) (α v) (β v) z) * L_S₂ z)
    (hq : ∀ v ∈ Δ, 1 < q v)
    (hα : ∀ v ∈ Δ, ∀ i : Fin n, ‖α v i‖ < Real.sqrt (q v))
    (hβ : ∀ v ∈ Δ, ∀ j : Fin m, ‖β v j‖ < Real.sqrt (q v))
    {s : ℂ} (hs : 1 ≤ s.re) :
    meromorphicOrderAt L_S₁ s = (-1 : ℤ) ↔ meromorphicOrderAt L_S₂ s = (-1 : ℤ) := by
  rw [meromorphicOrderAt_eq_of_eulerFactor_prod_mul Δ hrel hq hα hβ hs]

/-- Order-zero invariance (`meromorphicOrderAt = 0`) on `1 ≤ s.re` under finite unramified place
modifications. -/
theorem orderZero_iff_of_eulerFactor_prod_mul {ι : Type*} (Δ : Finset ι)
    {n m : ℕ} {q : ι → ℝ} {α : ι → Fin n → ℂ} {β : ι → Fin m → ℂ}
    {L_S₁ L_S₂ : ℂ → ℂ}
    (hrel : ∀ z : ℂ, L_S₁ z = (∏ v ∈ Δ, localEulerFactor (q v) (α v) (β v) z) * L_S₂ z)
    (hq : ∀ v ∈ Δ, 1 < q v)
    (hα : ∀ v ∈ Δ, ∀ i : Fin n, ‖α v i‖ < Real.sqrt (q v))
    (hβ : ∀ v ∈ Δ, ∀ j : Fin m, ‖β v j‖ < Real.sqrt (q v))
    {s : ℂ} (hs : 1 ≤ s.re) :
    meromorphicOrderAt L_S₁ s = (0 : ℤ) ↔ meromorphicOrderAt L_S₂ s = (0 : ℤ) := by
  rw [meromorphicOrderAt_eq_of_eulerFactor_prod_mul Δ hrel hq hα hβ hs]

/-! ### Global unfolding, Petersson Schur orthogonality, and the simple-pole criterion -/

/-- Helper constructing the analytic removable-singularity extension of `z ↦ (z - z₀) * f z`. -/
private theorem analyticAt_update_sub_mul_of_punctured_residue {f : ℂ → ℂ} {z₀ r : ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ f z)
    (hres : Tendsto (fun z ↦ (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 r)) :
    AnalyticAt ℂ (Function.update (fun z ↦ (z - z₀) * f z) z₀ r) z₀ := by
  refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
  · rw [eventually_nhdsWithin_iff] at hd ⊢
    obtain ⟨U, hU_mem, hU_sub⟩ := eventually_nhds_iff.mp hd
    refine eventually_nhds_iff.mpr ⟨U, fun z hzU hzne ↦ ?_, hU_sub.1, hU_sub.2⟩
    have hdiff_mul : DifferentiableAt ℂ (fun w ↦ (w - z₀) * f w) z :=
      (differentiableAt_id.sub (differentiableAt_const z₀)).mul (hU_mem z hzU hzne)
    refine hdiff_mul.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hzne] with w hw
    exact Function.update_of_ne hw ..
  · exact continuousAt_update_same.mpr hres

/-- If `f` is complex-differentiable on a punctured neighborhood of `z₀` and `(z - z₀) * f z → r`
on `𝓝[≠] z₀`, then `f` is meromorphic at `z₀`. -/
theorem meromorphicAt_of_punctured_differentiable_and_residue {f : ℂ → ℂ} {z₀ r : ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ f z)
    (hres : Tendsto (fun z ↦ (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 r)) :
    MeromorphicAt f z₀ := by
  let g : ℂ → ℂ := Function.update (fun z ↦ (z - z₀) * f z) z₀ r
  have hg_an : AnalyticAt ℂ g z₀ := analyticAt_update_sub_mul_of_punctured_residue hd hres
  have hlin : MeromorphicAt (fun z : ℂ ↦ (z - z₀)⁻¹) z₀ :=
    ((MeromorphicAt.id z₀).sub (MeromorphicAt.const z₀ z₀)).inv
  have hprod : MeromorphicAt ((fun z : ℂ ↦ (z - z₀)⁻¹) * g) z₀ :=
    hlin.mul hg_an.meromorphicAt
  refine hprod.congr ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzne : z ≠ z₀ := hz
  have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
  simp only [Pi.mul_apply, g, Function.update_of_ne hzne]
  exact inv_mul_cancel_left₀ hsub (f z)

/-- For any `h : ℂ → ℂ` with `(-1 : ℤ) ≤ meromorphicOrderAt h z₀`, having negative meromorphic
order at `z₀` is equivalent to having a simple pole `meromorphicOrderAt h z₀ = -1`. -/
theorem meromorphicOrderAt_neg_iff_eq_neg_one_of_ge_neg_one {h : ℂ → ℂ} {z₀ : ℂ}
    (hge : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt h z₀) :
    meromorphicOrderAt h z₀ < 0 ↔ meromorphicOrderAt h z₀ = (-1 : ℤ) := by
  constructor
  · intro hlt
    cases hord : meromorphicOrderAt h z₀ with
    | top =>
      rw [hord] at hlt
      exact absurd hlt (not_lt_of_ge le_top)
    | coe k =>
      rw [hord] at hge hlt
      have hk_ge : -1 ≤ k := WithTop.coe_le_coe.mp hge
      have hk_lt : k < 0 := WithTop.coe_lt_coe.mp hlt
      have hk_eq : k = -1 := by omega
      exact congrArg (fun m : ℤ ↦ (m : WithTop ℤ)) hk_eq
  · intro heq
    rw [heq]
    exact WithTop.coe_lt_coe.mpr (by omega)

/-- Residue trichotomy at `z₀`: if `f` is complex-differentiable on `𝓝[≠] z₀` and
`(z - z₀) * f z → r` on `𝓝[≠] z₀`, then `meromorphicOrderAt f z₀ ≥ -1`, and `f` has a simple pole
(equivalently, any pole) at `z₀` if and only if `r ≠ 0`. -/
theorem meromorphicOrderAt_eq_neg_one_add_of_punctured_residue {f : ℂ → ℂ} {z₀ r : ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ f z)
    (hres : Tendsto (fun z ↦ (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 r)) :
    (((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀) ∧
      (meromorphicOrderAt f z₀ = (-1 : ℤ) ↔ r ≠ 0) ∧
      (meromorphicOrderAt f z₀ < 0 ↔ r ≠ 0) := by
  let g : ℂ → ℂ := Function.update (fun z ↦ (z - z₀) * f z) z₀ r
  have hg_an : AnalyticAt ℂ g z₀ := analyticAt_update_sub_mul_of_punctured_residue hd hres
  have hlin_mero : MeromorphicAt (fun z : ℂ ↦ z - z₀) z₀ :=
    (MeromorphicAt.id z₀).sub (MeromorphicAt.const z₀ z₀)
  have hev : f =ᶠ[𝓝[≠] z₀] (fun z : ℂ ↦ z - z₀)⁻¹ * g := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzne : z ≠ z₀ := hz
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
    simp only [Pi.mul_apply, Pi.inv_apply, g, Function.update_of_ne hzne]
    exact (inv_mul_cancel_left₀ hsub (f z)).symm
  have hord_eq : meromorphicOrderAt f z₀ = ((-1 : ℤ) : WithTop ℤ) + meromorphicOrderAt g z₀ := by
    rw [meromorphicOrderAt_congr hev, meromorphicOrderAt_mul hlin_mero.inv hg_an.meromorphicAt,
      meromorphicOrderAt_inv, meromorphicOrderAt_id_sub_const]
    rfl
  have hge : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀ := by
    rw [hord_eq]
    exact le_add_of_nonneg_right hg_an.meromorphicOrderAt_nonneg
  have hsimple : meromorphicOrderAt f z₀ = (-1 : ℤ) ↔ r ≠ 0 := by
    constructor
    · intro hneg1 hr0
      have hg0 : g z₀ = 0 := by simp [g, hr0]
      have ha_ne : analyticOrderAt g z₀ ≠ 0 := hg_an.analyticOrderAt_ne_zero.mpr hg0
      rw [hord_eq, hg_an.meromorphicOrderAt_eq] at hneg1
      cases ha : analyticOrderAt g z₀ with
      | top =>
        rw [ha] at hneg1
        exact WithTop.top_ne_coe hneg1
      | coe k =>
        rw [ha] at ha_ne hneg1
        have hk_pos : 1 ≤ k := by
          have hk_ne : k ≠ 0 := fun h ↦ ha_ne (by simp [h])
          omega
        have hk_int : -1 + (k : ℤ) = -1 := WithTop.coe_inj.mp hneg1
        omega
    · intro hr_ne
      have hg_ne : g z₀ ≠ 0 := by simpa [g] using hr_ne
      have hg_ord : meromorphicOrderAt g z₀ = (0 : ℤ) :=
        meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero hg_an hg_ne
      rw [hord_eq, hg_ord]
      rfl
  refine ⟨hge, hsimple, ?_⟩
  rw [meromorphicOrderAt_neg_iff_eq_neg_one_of_ge_neg_one hge]
  exact hsimple

/-- For a function meromorphic at `z₀` with order `≥ -1` that is continuous at `z₀` whenever its
order is nonnegative, non-analyticity at `z₀` is equivalent to `meromorphicOrderAt h z₀ = -1`. -/
theorem not_analyticAt_iff_meromorphicOrderAt_eq_neg_one {h : ℂ → ℂ} {z₀ : ℂ}
    (hmero : MeromorphicAt h z₀)
    (hge : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt h z₀)
    (hcont : 0 ≤ meromorphicOrderAt h z₀ → ContinuousAt h z₀) :
    ¬ AnalyticAt ℂ h z₀ ↔ meromorphicOrderAt h z₀ = (-1 : ℤ) := by
  rw [← meromorphicOrderAt_neg_iff_eq_neg_one_of_ge_neg_one hge]
  constructor
  · intro hnot
    by_contra hnot_lt
    have hnn : 0 ≤ meromorphicOrderAt h z₀ := le_of_not_gt hnot_lt
    exact hnot (hmero.analyticAt (hcont hnn))
  · intro hlt han
    exact not_lt_of_ge han.meromorphicOrderAt_nonneg hlt

/-- Different-rank holomorphy at `s = 1` via `m < n` cuspidal projection vanishing combined with
the global functional equation `Λ m n s = ε m n s * Λ n m (1 - s)`. -/
theorem analyticAt_one_of_rank_ne_of_lt_and_functionalEquation
    (Λ ε : ℕ → ℕ → ℂ → ℂ)
    (hlt_one : ∀ {n m : ℕ}, m < n → AnalyticAt ℂ (Λ n m) 1)
    (hlt_zero : ∀ {n m : ℕ}, m < n → AnalyticAt ℂ (Λ n m) 0)
    (hε_one : ∀ {n m : ℕ}, m < n → AnalyticAt ℂ (ε m n) 1)
    (hfe : ∀ {n m : ℕ}, m < n → ∀ s : ℂ, Λ m n s = ε m n s * Λ n m (1 - s))
    {n m : ℕ} (hne : n ≠ m) :
    AnalyticAt ℂ (Λ n m) 1 := by
  rcases lt_or_gt_of_ne hne with hnm | hmn
  · have hfn : Λ n m = fun s ↦ ε n m s * Λ m n (1 - s) := funext (hfe hnm)
    rw [hfn]
    have hsub : AnalyticAt ℂ (fun s : ℂ ↦ 1 - s) 1 := analyticAt_const.sub analyticAt_id
    have h0 : AnalyticAt ℂ (Λ m n) ((fun s : ℂ ↦ 1 - s) 1) := by
      simpa using hlt_zero hnm
    exact (hε_one hnm).mul (h0.comp hsub)
  · exact hlt_one hmn

/-- The sesquilinear Petersson pairing `B(φ₁, φ₂) = ⟪ι₂ φ₂, ι₁ φ₁⟫_ℂ` induced on two
`G`-representations `ρ₁, ρ₂` realized via intertwining maps `ι₁, ι₂` inside a complex inner product
representation `ρ`. -/
@[expose]
def peterssonPairing {G V₁ V₂ H : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {ρ : Representation ℂ G H}
    (ι₁ : Representation.IntertwiningMap ρ₁ ρ) (ι₂ : Representation.IntertwiningMap ρ₂ ρ)
    (φ₁ : V₁) (φ₂ : V₂) : ℂ :=
  inner ℂ (ι₂ φ₂) (ι₁ φ₁)

/-- Definitional function equality for `peterssonPairing`. -/
theorem peterssonPairing_def {G V₁ V₂ H : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {ρ : Representation ℂ G H}
    (ι₁ : Representation.IntertwiningMap ρ₁ ρ) (ι₂ : Representation.IntertwiningMap ρ₂ ρ) :
    peterssonPairing ι₁ ι₂ = fun φ₁ φ₂ ↦ inner ℂ (ι₂ φ₂) (ι₁ φ₁) :=
  rfl

/-- Pointwise evaluation of `peterssonPairing ι₁ ι₂`. -/
@[simp, grind =]
theorem peterssonPairing_apply {G V₁ V₂ H : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {ρ : Representation ℂ G H}
    (ι₁ : Representation.IntertwiningMap ρ₁ ρ) (ι₂ : Representation.IntertwiningMap ρ₂ ρ)
    (φ₁ : V₁) (φ₂ : V₂) :
    peterssonPairing ι₁ ι₂ φ₁ φ₂ = inner ℂ (ι₂ φ₂) (ι₁ φ₁) :=
  rfl

/-- Diagonal `G`-invariance of `peterssonPairing` when the ambient representation `ρ` is unitary. -/
theorem peterssonPairing_invariant {G V₁ V₂ H : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {ρ : Representation ℂ G H}
    (ι₁ : Representation.IntertwiningMap ρ₁ ρ) (ι₂ : Representation.IntertwiningMap ρ₂ ρ)
    (hunit : ∀ (g : G) (u w : H), inner ℂ (ρ g u) (ρ g w) = inner ℂ u w)
    (g : G) (φ₁ : V₁) (φ₂ : V₂) :
    peterssonPairing ι₁ ι₂ (ρ₁ g φ₁) (ρ₂ g φ₂) = peterssonPairing ι₁ ι₂ φ₁ φ₂ := by
  rw [peterssonPairing_apply, peterssonPairing_apply, ι₁.isIntertwining, ι₂.isIntertwining]
  exact hunit g (ι₂ φ₂) (ι₁ φ₁)

/-- Any orthogonal projection `P₂ : H →ₗ[ℂ] V₂` onto an injective intertwining realization `ι₂`
inside a unitary ambient representation `ρ` is automatically `G`-intertwining. -/
theorem intertwining_of_orthogonalProjection {G V₂ H : Type*} [Group G]
    [AddCommGroup V₂] [Module ℂ V₂] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ₂ : Representation ℂ G V₂} {ρ : Representation ℂ G H}
    (ι₂ : Representation.IntertwiningMap ρ₂ ρ) (hι₂ : Function.Injective ι₂)
    (hunit : ∀ (g : G) (u w : H), inner ℂ (ρ g u) (ρ g w) = inner ℂ u w)
    (P₂ : H →ₗ[ℂ] V₂)
    (hproj : ∀ (x : H) (v₂ : V₂), inner ℂ (ι₂ v₂) x = inner ℂ (ι₂ v₂) (ι₂ (P₂ x)))
    (g : G) (x : H) :
    P₂ (ρ g x) = ρ₂ g (P₂ x) := by
  have h_orth : ∀ v₂ : V₂, inner ℂ (ι₂ v₂) (ι₂ (P₂ (ρ g x) - ρ₂ g (P₂ x))) = 0 := by
    intro v₂
    have h1 : inner ℂ (ι₂ v₂) (ι₂ (P₂ (ρ g x))) = inner ℂ (ι₂ v₂) (ρ g x) :=
      (hproj (ρ g x) v₂).symm
    have h2 : inner ℂ (ι₂ v₂) (ρ g x) = inner ℂ (ρ g⁻¹ (ι₂ v₂)) x := by
      have hu := hunit g⁻¹ (ι₂ v₂) (ρ g x)
      have hcancel : ρ g⁻¹ (ρ g x) = x := by
        rw [← mul_apply_eq_comp, ← ρ.map_mul, inv_mul_cancel, ρ.map_one, one_apply_eq_self]
      rw [hcancel] at hu
      exact hu.symm
    have h3 : inner ℂ (ρ g⁻¹ (ι₂ v₂)) x = inner ℂ (ι₂ (ρ₂ g⁻¹ v₂)) (ι₂ (P₂ x)) := by
      rw [← Representation.IntertwiningMap.isIntertwining _ _ ι₂, hproj x (ρ₂ g⁻¹ v₂)]
    have h4 : inner ℂ (ι₂ (ρ₂ g⁻¹ v₂)) (ι₂ (P₂ x)) = inner ℂ (ι₂ v₂) (ι₂ (ρ₂ g (P₂ x))) := by
      have hu2 := hunit g (ρ g⁻¹ (ι₂ v₂)) (ι₂ (P₂ x))
      have hcancel2 : ρ g (ρ g⁻¹ (ι₂ v₂)) = ι₂ v₂ := by
        rw [← mul_apply_eq_comp, ← ρ.map_mul, mul_inv_cancel, ρ.map_one, one_apply_eq_self]
      rw [Representation.IntertwiningMap.isIntertwining _ _ ι₂ g⁻¹ v₂, ← hu2, hcancel2,
        Representation.IntertwiningMap.isIntertwining _ _ ι₂ g (P₂ x)]
    have heq : inner ℂ (ι₂ v₂) (ι₂ (P₂ (ρ g x))) = inner ℂ (ι₂ v₂) (ι₂ (ρ₂ g (P₂ x))) :=
      h1.trans (h2.trans (h3.trans h4))
    rw [map_sub, inner_sub_right, heq, sub_self]
  have hself := h_orth (P₂ (ρ g x) - ρ₂ g (P₂ x))
  have hzero_vec : ι₂ (P₂ (ρ g x) - ρ₂ g (P₂ x)) = 0 := inner_self_eq_zero.mp hself
  have hdiff_zero : P₂ (ρ g x) - ρ₂ g (P₂ x) = 0 := by
    apply hι₂
    rw [hzero_vec, map_zero]
  exact sub_eq_zero.mp hdiff_zero

/-- Schur orthogonality and cuspidal multiplicity-one nondegeneracy of the Petersson pairing:
between irreducible `G`-representations `ρ₁, ρ₂` realized in a unitary representation `ρ`, the
Petersson pairing is not identically zero if and only if `Nonempty (Representation.Equiv ρ₁ ρ₂)`. -/
theorem exists_peterssonPairing_ne_zero_iff_nonempty_equiv {G V₁ V₂ H : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {ρ : Representation ℂ G H}
    [Representation.IsIrreducible ρ₁] [Representation.IsIrreducible ρ₂]
    (ι₁ : Representation.IntertwiningMap ρ₁ ρ) (hι₁ : Function.Injective ι₁)
    (ι₂ : Representation.IntertwiningMap ρ₂ ρ) (hι₂ : Function.Injective ι₂)
    (hunit : ∀ (g : G) (u w : H), inner ℂ (ρ g u) (ρ g w) = inner ℂ u w)
    (P₂ : H →ₗ[ℂ] V₂)
    (hproj : ∀ (x : H) (v₂ : V₂), inner ℂ (ι₂ v₂) x = inner ℂ (ι₂ v₂) (ι₂ (P₂ x)))
    (hmult : Nonempty (Representation.Equiv ρ₁ ρ₂) →
      LinearMap.range ι₁.toLinearMap ≤ LinearMap.range ι₂.toLinearMap) :
    (∃ (φ₁ : V₁) (φ₂ : V₂), peterssonPairing ι₁ ι₂ φ₁ φ₂ ≠ 0) ↔
      Nonempty (Representation.Equiv ρ₁ ρ₂) := by
  constructor
  · rintro ⟨φ₁, φ₂, hne⟩
    let P₂_int : Representation.IntertwiningMap ρ ρ₂ :=
      P₂.intertwiningMap_of_isIntertwiningMap ρ ρ₂
        (intertwining_of_orthogonalProjection ι₂ hι₂ hunit P₂ hproj)
    let T : Representation.IntertwiningMap ρ₁ ρ₂ := P₂_int.comp ι₁
    have hT_ne : T ≠ 0 := by
      intro hT0
      apply hne
      rw [peterssonPairing_apply, hproj (ι₁ φ₁) φ₂]
      have hTφ₁ : P₂ (ι₁ φ₁) = 0 := by
        change T φ₁ = 0
        rw [hT0]
        rfl
      rw [hTφ₁, map_zero, inner_zero_right]
    rcases Representation.IsIrreducible.bijective_or_eq_zero T with hbij | hzero
    · exact ⟨T.ofBijective hbij⟩
    · exact absurd hzero hT_ne
  · intro hequiv
    have hbot_ne_top : (⊥ : Subrepresentation ρ₁) ≠ ⊤ := bot_ne_top
    have hex_nonzero : ∃ φ₁ : V₁, φ₁ ≠ 0 := by
      by_contra hall
      have hall_zero : ∀ φ₁ : V₁, φ₁ = 0 := fun φ₁ ↦
        by_contra fun hne_φ₁ ↦ hall ⟨φ₁, hne_φ₁⟩
      apply hbot_ne_top
      ext x
      simp [hall_zero x]
    obtain ⟨φ₁, hφ₁⟩ := hex_nonzero
    have hmem₁ : ι₁ φ₁ ∈ LinearMap.range ι₁.toLinearMap := ⟨φ₁, rfl⟩
    obtain ⟨φ₂, hφ₂⟩ := hmult hequiv hmem₁
    refine ⟨φ₁, φ₂, ?_⟩
    rw [peterssonPairing_apply]
    have hι₂_eq : ι₂ φ₂ = ι₁ φ₁ := hφ₂
    rw [hι₂_eq, inner_self_ne_zero]
    intro hι₁_zero
    apply hφ₁
    apply hι₁
    rw [hι₁_zero, map_zero]

/-- **Jacquet–Piatetski-Shapiro–Shalika Global Pole Criterion** (`meromorphicOrderAt < 0`):
connecting global Rankin–Selberg unfolding, Petersson Schur orthogonality, and completed-to-partial
transfer, `L_partial` has a pole at `s = 1` if and only if `n = m` and `ρ₁ ≃ ρ₂`. -/
theorem hasPoleAtOne_iff_rank_eq_and_equiv {n m : ℕ} {G V₁ V₂ H : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {ρ : Representation ℂ G H}
    [Representation.IsIrreducible ρ₁] [Representation.IsIrreducible ρ₂]
    (ι₁ : Representation.IntertwiningMap ρ₁ ρ) (hι₁ : Function.Injective ι₁)
    (ι₂ : Representation.IntertwiningMap ρ₂ ρ) (hι₂ : Function.Injective ι₂)
    (hunit : ∀ (g : G) (u w : H), inner ℂ (ρ g u) (ρ g w) = inner ℂ u w)
    (P₂ : H →ₗ[ℂ] V₂)
    (hproj : ∀ (x : H) (v₂ : V₂), inner ℂ (ι₂ v₂) x = inner ℂ (ι₂ v₂) (ι₂ (P₂ x)))
    (hmult : Nonempty (Representation.Equiv ρ₁ ρ₂) →
      LinearMap.range ι₁.toLinearMap ≤ LinearMap.range ι₂.toLinearMap)
    {Λ_completed G_ramified L_partial : ℂ → ℂ} {κ : ℂ} (hκ : κ ≠ 0)
    (hrel : ∀ z : ℂ, Λ_completed z = G_ramified z * L_partial z)
    (hG_an : AnalyticAt ℂ G_ramified 1) (hG_ne : G_ramified 1 ≠ 0)
    (hunf_ne : n ≠ m → AnalyticAt ℂ Λ_completed 1)
    (hunf_eq_diff : n = m → ∀ᶠ s in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ Λ_completed s)
    (hunf_eq_zero : n = m →
      (∀ (φ₁ : V₁) (φ₂ : V₂), peterssonPairing ι₁ ι₂ φ₁ φ₂ = 0) →
      AnalyticAt ℂ Λ_completed 1)
    (hunf_eq_res : n = m →
      (∃ (φ₁ : V₁) (φ₂ : V₂), peterssonPairing ι₁ ι₂ φ₁ φ₂ ≠ 0) →
      ∃ (φ₁ : V₁) (φ₂ : V₂), peterssonPairing ι₁ ι₂ φ₁ φ₂ ≠ 0 ∧
        Tendsto (fun s ↦ (s - 1) * Λ_completed s) (𝓝[≠] 1)
          (𝓝 (κ * peterssonPairing ι₁ ι₂ φ₁ φ₂))) :
    meromorphicOrderAt L_partial 1 < 0 ↔ n = m ∧ Nonempty (Representation.Equiv ρ₁ ρ₂) := by
  rw [meromorphicOrderAt_eq_of_completed_eq_mul hrel hG_an hG_ne]
  have hpet_iff :=
    exists_peterssonPairing_ne_zero_iff_nonempty_equiv ι₁ hι₁ ι₂ hι₂ hunit P₂ hproj hmult
  constructor
  · intro hpole
    by_cases hnm : n = m
    · refine ⟨hnm, hpet_iff.mp ?_⟩
      by_contra hno_pet
      have hall_pet : ∀ (φ₁ : V₁) (φ₂ : V₂), peterssonPairing ι₁ ι₂ φ₁ φ₂ = 0 :=
        fun φ₁ φ₂ ↦ by_contra fun hne_p ↦ hno_pet ⟨φ₁, φ₂, hne_p⟩
      have han : AnalyticAt ℂ Λ_completed 1 := hunf_eq_zero hnm hall_pet
      exact absurd hpole (not_lt_of_ge han.meromorphicOrderAt_nonneg)
    · have han : AnalyticAt ℂ Λ_completed 1 := hunf_ne hnm
      exact absurd hpole (not_lt_of_ge han.meromorphicOrderAt_nonneg)
  · rintro ⟨hnm, hequiv⟩
    obtain ⟨φ₁, φ₂, hpet_ne, hres⟩ := hunf_eq_res hnm (hpet_iff.mpr hequiv)
    have htri :=
      meromorphicOrderAt_eq_neg_one_add_of_punctured_residue (hunf_eq_diff hnm) hres
    exact htri.2.2.mpr (mul_ne_zero hκ hpet_ne)

/-- **Jacquet–Piatetski-Shapiro–Shalika Simple-Pole Criterion** (`meromorphicOrderAt = -1`):
under global unfolding and completed-to-partial transfer, `L_partial` has meromorphic order `-1` at
`s = 1` if and only if `n = m` and `ρ₁ ≃ ρ₂`. -/
theorem simplePoleAtOne_iff_rank_eq_and_equiv {n m : ℕ} {G V₁ V₂ H : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {ρ : Representation ℂ G H}
    [Representation.IsIrreducible ρ₁] [Representation.IsIrreducible ρ₂]
    (ι₁ : Representation.IntertwiningMap ρ₁ ρ) (hι₁ : Function.Injective ι₁)
    (ι₂ : Representation.IntertwiningMap ρ₂ ρ) (hι₂ : Function.Injective ι₂)
    (hunit : ∀ (g : G) (u w : H), inner ℂ (ρ g u) (ρ g w) = inner ℂ u w)
    (P₂ : H →ₗ[ℂ] V₂)
    (hproj : ∀ (x : H) (v₂ : V₂), inner ℂ (ι₂ v₂) x = inner ℂ (ι₂ v₂) (ι₂ (P₂ x)))
    (hmult : Nonempty (Representation.Equiv ρ₁ ρ₂) →
      LinearMap.range ι₁.toLinearMap ≤ LinearMap.range ι₂.toLinearMap)
    {Λ_completed G_ramified L_partial : ℂ → ℂ} {κ : ℂ} (hκ : κ ≠ 0)
    (hrel : ∀ z : ℂ, Λ_completed z = G_ramified z * L_partial z)
    (hG_an : AnalyticAt ℂ G_ramified 1) (hG_ne : G_ramified 1 ≠ 0)
    (hunf_ne : n ≠ m → AnalyticAt ℂ Λ_completed 1)
    (hunf_eq_diff : n = m → ∀ᶠ s in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ Λ_completed s)
    (hunf_eq_zero : n = m →
      (∀ (φ₁ : V₁) (φ₂ : V₂), peterssonPairing ι₁ ι₂ φ₁ φ₂ = 0) →
      AnalyticAt ℂ Λ_completed 1)
    (hunf_eq_res : n = m →
      (∃ (φ₁ : V₁) (φ₂ : V₂), peterssonPairing ι₁ ι₂ φ₁ φ₂ ≠ 0) →
      ∃ (φ₁ : V₁) (φ₂ : V₂), peterssonPairing ι₁ ι₂ φ₁ φ₂ ≠ 0 ∧
        Tendsto (fun s ↦ (s - 1) * Λ_completed s) (𝓝[≠] 1)
          (𝓝 (κ * peterssonPairing ι₁ ι₂ φ₁ φ₂))) :
    meromorphicOrderAt L_partial 1 = (-1 : ℤ) ↔
      n = m ∧ Nonempty (Representation.Equiv ρ₁ ρ₂) := by
  have hpole_iff :=
    hasPoleAtOne_iff_rank_eq_and_equiv ι₁ hι₁ ι₂ hι₂ hunit P₂ hproj hmult hκ hrel hG_an hG_ne
      hunf_ne hunf_eq_diff hunf_eq_zero hunf_eq_res
  constructor
  · intro hneg1
    apply hpole_iff.mp
    rw [hneg1]
    exact WithTop.coe_lt_coe.mpr (by omega)
  · rintro ⟨hnm, hequiv⟩
    rw [meromorphicOrderAt_eq_of_completed_eq_mul hrel hG_an hG_ne]
    have hpet_iff :=
      exists_peterssonPairing_ne_zero_iff_nonempty_equiv ι₁ hι₁ ι₂ hι₂ hunit P₂ hproj hmult
    obtain ⟨φ₁, φ₂, hpet_ne, hres⟩ := hunf_eq_res hnm (hpet_iff.mpr hequiv)
    exact (meromorphicOrderAt_eq_neg_one_add_of_punctured_residue
      (hunf_eq_diff hnm) hres).2.1.mpr (mul_ne_zero hκ hpet_ne)

/-- **Jacquet–Piatetski-Shapiro–Shalika Non-Analyticity Criterion** (`¬ AnalyticAt ℂ L_partial 1`):
`L_partial` fails to be analytic at `s = 1` if and only if `n = m` and `ρ₁ ≃ ρ₂`. -/
theorem not_analyticAt_one_iff_rank_eq_and_equiv {n m : ℕ} {G V₁ V₂ H : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {ρ : Representation ℂ G H}
    [Representation.IsIrreducible ρ₁] [Representation.IsIrreducible ρ₂]
    (ι₁ : Representation.IntertwiningMap ρ₁ ρ) (hι₁ : Function.Injective ι₁)
    (ι₂ : Representation.IntertwiningMap ρ₂ ρ) (hι₂ : Function.Injective ι₂)
    (hunit : ∀ (g : G) (u w : H), inner ℂ (ρ g u) (ρ g w) = inner ℂ u w)
    (P₂ : H →ₗ[ℂ] V₂)
    (hproj : ∀ (x : H) (v₂ : V₂), inner ℂ (ι₂ v₂) x = inner ℂ (ι₂ v₂) (ι₂ (P₂ x)))
    (hmult : Nonempty (Representation.Equiv ρ₁ ρ₂) →
      LinearMap.range ι₁.toLinearMap ≤ LinearMap.range ι₂.toLinearMap)
    {Λ_completed G_ramified L_partial : ℂ → ℂ} {κ : ℂ} (hκ : κ ≠ 0)
    (hrel : ∀ z : ℂ, Λ_completed z = G_ramified z * L_partial z)
    (hG_an : AnalyticAt ℂ G_ramified 1) (hG_ne : G_ramified 1 ≠ 0)
    (hunf_ne : n ≠ m → AnalyticAt ℂ Λ_completed 1)
    (hunf_eq_diff : n = m → ∀ᶠ s in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ Λ_completed s)
    (hunf_eq_zero : n = m →
      (∀ (φ₁ : V₁) (φ₂ : V₂), peterssonPairing ι₁ ι₂ φ₁ φ₂ = 0) →
      AnalyticAt ℂ Λ_completed 1)
    (hunf_eq_res : n = m →
      (∃ (φ₁ : V₁) (φ₂ : V₂), peterssonPairing ι₁ ι₂ φ₁ φ₂ ≠ 0) →
      ∃ (φ₁ : V₁) (φ₂ : V₂), peterssonPairing ι₁ ι₂ φ₁ φ₂ ≠ 0 ∧
        Tendsto (fun s ↦ (s - 1) * Λ_completed s) (𝓝[≠] 1)
          (𝓝 (κ * peterssonPairing ι₁ ι₂ φ₁ φ₂))) :
    ¬ AnalyticAt ℂ L_partial 1 ↔ n = m ∧ Nonempty (Representation.Equiv ρ₁ ρ₂) := by
  have hpole_iff :=
    hasPoleAtOne_iff_rank_eq_and_equiv ι₁ hι₁ ι₂ hι₂ hunit P₂ hproj hmult hκ hrel hG_an hG_ne
      hunf_ne hunf_eq_diff hunf_eq_zero hunf_eq_res
  constructor
  · intro hnot_an
    by_contra hnot_cond
    apply hnot_an
    rw [analyticAt_iff_of_completed_eq_mul hrel hG_an hG_ne]
    by_cases hnm : n = m
    · have hnot_eq : ¬ Nonempty (Representation.Equiv ρ₁ ρ₂) := fun heq ↦ hnot_cond ⟨hnm, heq⟩
      have hpet_iff :=
        exists_peterssonPairing_ne_zero_iff_nonempty_equiv ι₁ hι₁ ι₂ hι₂ hunit P₂ hproj hmult
      have hpet_zero : ∀ (φ₁ : V₁) (φ₂ : V₂), peterssonPairing ι₁ ι₂ φ₁ φ₂ = 0 := by
        intro φ₁ φ₂
        by_contra hne
        exact hnot_eq (hpet_iff.mp ⟨φ₁, φ₂, hne⟩)
      exact hunf_eq_zero hnm hpet_zero
    · exact hunf_ne hnm
  · intro hcond han
    have hlt := hpole_iff.mpr hcond
    exact not_lt_of_ge han.meromorphicOrderAt_nonneg hlt

/-- Direct order-to-analyticity transfer at `s = 1`: for any `L_partial : ℂ → ℂ` meromorphic at `1`
with order `≥ -1` and continuous at `1` when its order is nonnegative, any pole characterization
`meromorphicOrderAt L_partial 1 < 0 ↔ n = m ∧ NonemptyEquiv` upgrades to both simple-pole and
`¬ AnalyticAt ℂ L_partial 1` characterizations. -/
theorem not_analyticAt_one_iff_of_meromorphicOrderAt_ge_neg_one {L_partial : ℂ → ℂ}
    {n m : ℕ} {NonemptyEquiv : Prop}
    (hmero : MeromorphicAt L_partial 1)
    (hge : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt L_partial 1)
    (hcont : 0 ≤ meromorphicOrderAt L_partial 1 → ContinuousAt L_partial 1)
    (hpole : meromorphicOrderAt L_partial 1 < 0 ↔ n = m ∧ NonemptyEquiv) :
    (meromorphicOrderAt L_partial 1 = (-1 : ℤ) ↔ n = m ∧ NonemptyEquiv) ∧
      (¬ AnalyticAt ℂ L_partial 1 ↔ n = m ∧ NonemptyEquiv) := by
  have hsimple : meromorphicOrderAt L_partial 1 = (-1 : ℤ) ↔ n = m ∧ NonemptyEquiv := by
    rw [← meromorphicOrderAt_neg_iff_eq_neg_one_of_ge_neg_one hge]
    exact hpole
  refine ⟨hsimple, ?_⟩
  rw [not_analyticAt_iff_meromorphicOrderAt_eq_neg_one hmero hge hcont]
  exact hsimple

/-! ### Unconditional `GL_1 × GL_1` Dirichlet instantiation and Eisenstein counterexample -/

/-- The partial `GL_1 × GL_1` Rankin–Selberg `L`-function for `χ₁, χ₂ : DirichletCharacter ℂ N`
outside the primes in a finite set `S : Finset ℕ`. -/
@[expose]
noncomputable def partialDirichletRankinSelberg (S : Finset ℕ) {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  (∏ p ∈ S.filter Nat.Prime, (1 - (χ₁ * χ₂⁻¹) p * (p : ℂ) ^ (-s))) *
    DirichletCharacter.LFunction (χ₁ * χ₂⁻¹) s

/-- Definitional function equality for `partialDirichletRankinSelberg`. -/
theorem partialDirichletRankinSelberg_def (S : Finset ℕ) {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) :
    partialDirichletRankinSelberg S χ₁ χ₂ =
      fun s ↦ (∏ p ∈ S.filter Nat.Prime, (1 - (χ₁ * χ₂⁻¹) p * (p : ℂ) ^ (-s))) *
        DirichletCharacter.LFunction (χ₁ * χ₂⁻¹) s :=
  rfl

/-- Pointwise evaluation of `partialDirichletRankinSelberg S χ₁ χ₂` at `s : ℂ`. -/
@[simp, grind =]
theorem partialDirichletRankinSelberg_apply (S : Finset ℕ) {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) (s : ℂ) :
    partialDirichletRankinSelberg S χ₁ χ₂ s =
      (∏ p ∈ S.filter Nat.Prime, (1 - (χ₁ * χ₂⁻¹) p * (p : ℂ) ^ (-s))) *
        DirichletCharacter.LFunction (χ₁ * χ₂⁻¹) s :=
  rfl

/-- For any two complex Dirichlet characters `χ₁, χ₂` modulo `N` and any `a : ZMod N`,
`(χ₁ * χ₂⁻¹) a = χ₁ a * star (χ₂ a)`. -/
theorem dirichletMulInv_apply_eq_mul_star {N : ℕ} (χ₁ χ₂ : DirichletCharacter ℂ N) (a : ZMod N) :
    (χ₁ * χ₂⁻¹) a = χ₁ a * star (χ₂ a) := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    rw [MulChar.mul_apply]
    congr 1
    have hnorm : ‖χ₂ u‖ = 1 := DirichletCharacter.unit_norm_eq_one χ₂ u
    have hne : χ₂ u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hmul_inv : χ₂ u * χ₂⁻¹ u = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
    have hmul_star : χ₂ u * star (χ₂ u) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
        Complex.ofReal_one]
    exact mul_left_cancel₀ hne (hmul_inv.trans hmul_star.symm)
  · rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit χ₁ ha, MulChar.map_nonunit χ₂ ha,
      star_zero, zero_mul]

/-- Each prime factor in `partialDirichletRankinSelberg` coincides with the rank-`(1, 1)`
`localInverseEulerFactor` at `q = p`. -/
theorem partialDirichletRankinSelberg_eq_prod_localInverseEulerFactor_mul (S : Finset ℕ)
    {N : ℕ} [NeZero N] (χ₁ χ₂ : DirichletCharacter ℂ N) (s : ℂ) :
    partialDirichletRankinSelberg S χ₁ χ₂ s =
      (∏ p ∈ S.filter Nat.Prime,
        localInverseEulerFactor (p : ℝ) (fun _ : Fin 1 ↦ χ₁ p) (fun _ : Fin 1 ↦ χ₂ p) s) *
        DirichletCharacter.LFunction (χ₁ * χ₂⁻¹) s := by
  rw [partialDirichletRankinSelberg_apply]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp [localInverseEulerFactor_apply, dirichletMulInv_apply_eq_mul_star]

/-- Helper: `‖χ a‖ < Real.sqrt p` for every prime `p` and every `χ : DirichletCharacter ℂ N`. -/
private theorem norm_dirichlet_lt_sqrt_prime {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ}
    (hp : Nat.Prime p) (a : ZMod N) :
    ‖χ a‖ < Real.sqrt (p : ℝ) := by
  have hp_gt_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsqrt_gt_one : 1 < Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hp_gt_one
  exact lt_of_le_of_lt (χ.norm_le_one a) hsqrt_gt_one

/-- For every `χ : DirichletCharacter ℂ N` (`[NeZero N]`), `DirichletCharacter.LFunction χ` is
meromorphic on all of `ℂ`. -/
theorem meromorphic_dirichletLFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Meromorphic (DirichletCharacter.LFunction χ) := by
  by_cases hχ : χ = 1
  · subst hχ
    intro s
    by_cases hs : s = 1
    · subst hs
      exact meromorphicAt_of_punctured_differentiable_and_residue
        (eventually_nhdsWithin_of_forall fun z hz ↦
          DirichletCharacter.differentiableAt_LFunction 1 z (Or.inl hz))
        DirichletCharacter.LFunctionTrivChar_residue_one
    · have han_on : AnalyticOnNhd ℂ (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N))
          ({1}ᶜ : Set ℂ) :=
        DifferentiableOn.analyticOnNhd
          (fun z hz ↦ (DirichletCharacter.differentiableAt_LFunction 1 z
            (Or.inl hz)).differentiableWithinAt)
          isOpen_compl_singleton
      exact (han_on s hs).meromorphicAt
  · intro s
    exact ((DirichletCharacter.differentiable_LFunction hχ).analyticAt s).meromorphicAt

/-- The `L`-function of the trivial Dirichlet character modulo `N` has a simple pole
(`meromorphicOrderAt = -1`) at `s = 1`. -/
theorem meromorphicOrderAt_dirichletLFunction_one_of_eq_one (N : ℕ) [NeZero N] :
    meromorphicOrderAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) 1 =
      (-1 : ℤ) := by
  have hd : ∀ᶠ z in 𝓝[≠] (1 : ℂ),
      DifferentiableAt ℂ (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) z :=
    eventually_nhdsWithin_of_forall fun z hz ↦
      DirichletCharacter.differentiableAt_LFunction 1 z (Or.inl hz)
  have hres := DirichletCharacter.LFunctionTrivChar_residue_one (N := N)
  have hprod_ne : (∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹)) ≠ 0 := by
    simpa [Function.update_self] using DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N
  exact (meromorphicOrderAt_eq_neg_one_add_of_punctured_residue hd hres).2.1.mpr hprod_ne

/-- On the closed half-plane `1 ≤ s.re`, `DirichletCharacter.LFunction χ` has meromorphic order `0`
whenever `χ ≠ 1` or `s ≠ 1`. -/
theorem meromorphicOrderAt_dirichletLFunction_of_one_le_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 ≤ s.re) (hχs : χ ≠ 1 ∨ s ≠ 1) :
    meromorphicOrderAt (DirichletCharacter.LFunction χ) s = (0 : ℤ) := by
  have han : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s := by
    rcases hχs with hχ | hs1
    · exact (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
    · have han_on : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) :=
        DifferentiableOn.analyticOnNhd
          (fun z hz ↦ (DirichletCharacter.differentiableAt_LFunction χ z
            (Or.inl hz)).differentiableWithinAt)
          isOpen_compl_singleton
      exact han_on s hs1
  exact meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero han
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχs hs)

/-- The Riemann zeta function `riemannZeta` is meromorphic on all of `ℂ`. -/
theorem meromorphic_riemannZeta : Meromorphic riemannZeta := by
  rw [← DirichletCharacter.LFunction_modOne_eq (χ := (1 : DirichletCharacter ℂ 1))]
  exact meromorphic_dirichletLFunction (1 : DirichletCharacter ℂ 1)

/-- The Riemann zeta function `riemannZeta` has a simple pole (`meromorphicOrderAt = -1`) at
`s = 1`. -/
theorem meromorphicOrderAt_riemannZeta_one :
    meromorphicOrderAt riemannZeta 1 = (-1 : ℤ) := by
  rw [← DirichletCharacter.LFunction_modOne_eq (χ := (1 : DirichletCharacter ℂ 1))]
  exact meromorphicOrderAt_dirichletLFunction_one_of_eq_one 1

/-- Helper: analyticity at every `s : ℂ` of the finite prime Euler polynomial product for
`partialDirichletRankinSelberg`. -/
private theorem analyticAt_prime_eulerPolyProd (S : Finset ℕ) {N : ℕ}
    (χ₁ χ₂ : DirichletCharacter ℂ N) (s : ℂ) :
    AnalyticAt ℂ
      (fun z ↦ ∏ p ∈ S.filter Nat.Prime, (1 - (χ₁ * χ₂⁻¹) p * (p : ℂ) ^ (-z))) s := by
  refine Finset.analyticAt_fun_prod _ fun p hp ↦ ?_
  have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hfn : (fun z : ℂ ↦ 1 - (χ₁ * χ₂⁻¹) p * (p : ℂ) ^ (-z)) =
      localInverseEulerFactor (p : ℝ) (fun _ : Fin 1 ↦ χ₁ p) (fun _ : Fin 1 ↦ χ₂ p) := by
    ext z
    simp [localInverseEulerFactor_apply, dirichletMulInv_apply_eq_mul_star]
  rw [hfn]
  exact analyticAt_localInverseEulerFactor hp_pos _ _ s

/-- Helper: nonvanishing on `1 ≤ s.re` of the finite prime Euler polynomial product for
`partialDirichletRankinSelberg`. -/
private theorem prime_eulerPolyProd_ne_zero_of_one_le_re (S : Finset ℕ) {N : ℕ}
    (χ₁ χ₂ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 ≤ s.re) :
    (∏ p ∈ S.filter Nat.Prime, (1 - (χ₁ * χ₂⁻¹) p * (p : ℂ) ^ (-s))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
  have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have heq : 1 - (χ₁ * χ₂⁻¹) p * (p : ℂ) ^ (-s) =
      localInverseEulerFactor (p : ℝ) (fun _ : Fin 1 ↦ χ₁ p) (fun _ : Fin 1 ↦ χ₂ p) s := by
    simp [localInverseEulerFactor_apply, dirichletMulInv_apply_eq_mul_star]
  rw [heq]
  exact localInverseEulerFactor_ne_zero_of_one_le_re hp_gt
    (fun _ ↦ norm_dirichlet_lt_sqrt_prime χ₁ hp_prime p)
    (fun _ ↦ norm_dirichlet_lt_sqrt_prime χ₂ hp_prime p) hs

/-- Helper: in any group, `a ≠ b` implies `a * b⁻¹ ≠ 1`. -/
private theorem mul_inv_ne_one_of_ne {G : Type*} [Group G] {a b : G} (hne : a ≠ b) :
    a * b⁻¹ ≠ 1 := by
  intro heq
  apply hne
  have hmul : a * b⁻¹ * b = 1 * b := congrArg (· * b) heq
  rwa [inv_mul_cancel_right, one_mul] at hmul

/-- When `χ₁ ≠ χ₂`, `partialDirichletRankinSelberg S χ₁ χ₂` is entire (`Differentiable ℂ`) on all
of `ℂ`. -/
theorem differentiable_partialDirichletRankinSelberg_of_ne (S : Finset ℕ) {N : ℕ} [NeZero N]
    {χ₁ χ₂ : DirichletCharacter ℂ N} (hne : χ₁ ≠ χ₂) :
    Differentiable ℂ (partialDirichletRankinSelberg S χ₁ χ₂) := by
  have hmul_ne : χ₁ * χ₂⁻¹ ≠ 1 := mul_inv_ne_one_of_ne hne
  intro s
  have hpoly : DifferentiableAt ℂ
      (fun z ↦ ∏ p ∈ S.filter Nat.Prime, (1 - (χ₁ * χ₂⁻¹) p * (p : ℂ) ^ (-z))) s :=
    (analyticAt_prime_eulerPolyProd S χ₁ χ₂ s).differentiableAt
  exact hpoly.mul ((DirichletCharacter.differentiable_LFunction hmul_ne) s)

/-- When `χ₁ ≠ χ₂`, `partialDirichletRankinSelberg S χ₁ χ₂` is complex-analytic at `s = 1`. -/
theorem analyticAt_partialDirichletRankinSelberg_one_of_ne (S : Finset ℕ) {N : ℕ} [NeZero N]
    {χ₁ χ₂ : DirichletCharacter ℂ N} (hne : χ₁ ≠ χ₂) :
    AnalyticAt ℂ (partialDirichletRankinSelberg S χ₁ χ₂) 1 :=
  (differentiable_partialDirichletRankinSelberg_of_ne S hne).analyticAt 1

/-- On `1 ≤ s.re`, `partialDirichletRankinSelberg S χ₁ χ₂ s ≠ 0` whenever `χ₁ ≠ χ₂` or `s ≠ 1`. -/
theorem partialDirichletRankinSelberg_ne_zero_of_one_le_re (S : Finset ℕ) {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 ≤ s.re) (h : χ₁ ≠ χ₂ ∨ s ≠ 1) :
    partialDirichletRankinSelberg S χ₁ χ₂ s ≠ 0 := by
  rw [partialDirichletRankinSelberg_apply]
  have hχs : χ₁ * χ₂⁻¹ ≠ 1 ∨ s ≠ 1 := h.imp_left mul_inv_ne_one_of_ne
  exact mul_ne_zero (prime_eulerPolyProd_ne_zero_of_one_le_re S χ₁ χ₂ hs)
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ₁ * χ₂⁻¹) hχs hs)

/-- `partialDirichletRankinSelberg S χ₁ χ₂` is meromorphic on all of `ℂ`. -/
theorem meromorphic_partialDirichletRankinSelberg (S : Finset ℕ) {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) :
    Meromorphic (partialDirichletRankinSelberg S χ₁ χ₂) := by
  intro s
  have hfn : partialDirichletRankinSelberg S χ₁ χ₂ =
      (fun z : ℂ ↦ ∏ p ∈ S.filter Nat.Prime, (1 - (χ₁ * χ₂⁻¹) p * (p : ℂ) ^ (-z))) *
        DirichletCharacter.LFunction (χ₁ * χ₂⁻¹) := rfl
  rw [hfn]
  exact (analyticAt_prime_eulerPolyProd S χ₁ χ₂ s).meromorphicAt.mul
    (meromorphic_dirichletLFunction (χ₁ * χ₂⁻¹) s)

/-- On `1 ≤ s.re`, `partialDirichletRankinSelberg S χ₁ χ₂` has the exact same `meromorphicOrderAt`
as `DirichletCharacter.LFunction (χ₁ * χ₂⁻¹)` regardless of the finite exclusion set `S`. -/
theorem meromorphicOrderAt_partialDirichletRankinSelberg_eq_LFunction (S : Finset ℕ)
    {N : ℕ} [NeZero N] (χ₁ χ₂ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 ≤ s.re) :
    meromorphicOrderAt (partialDirichletRankinSelberg S χ₁ χ₂) s =
      meromorphicOrderAt (DirichletCharacter.LFunction (χ₁ * χ₂⁻¹)) s :=
  (meromorphicOrderAt_eq_of_completed_eq_mul
    (fun z ↦ partialDirichletRankinSelberg_apply S χ₁ χ₂ z)
    (analyticAt_prime_eulerPolyProd S χ₁ χ₂ s)
    (prime_eulerPolyProd_ne_zero_of_one_le_re S χ₁ χ₂ hs)).symm

/-- For `χ₁ = χ₂`, `partialDirichletRankinSelberg S χ₁ χ₁` has a simple pole
(`meromorphicOrderAt = -1`) at `s = 1` for every finite set `S : Finset ℕ`. -/
theorem meromorphicOrderAt_partialDirichletRankinSelberg_self_one (S : Finset ℕ)
    {N : ℕ} [NeZero N] (χ₁ : DirichletCharacter ℂ N) :
    meromorphicOrderAt (partialDirichletRankinSelberg S χ₁ χ₁) 1 = (-1 : ℤ) := by
  have hs1 : (1 : ℝ) ≤ (1 : ℂ).re := by simp
  rw [meromorphicOrderAt_partialDirichletRankinSelberg_eq_LFunction S χ₁ χ₁ hs1,
    mul_inv_cancel]
  exact meromorphicOrderAt_dirichletLFunction_one_of_eq_one N

/-- For `χ₁ = χ₂`, `partialDirichletRankinSelberg S χ₁ χ₁` is not complex-analytic at `s = 1`. -/
theorem not_analyticAt_partialDirichletRankinSelberg_self_one (S : Finset ℕ)
    {N : ℕ} [NeZero N] (χ₁ : DirichletCharacter ℂ N) :
    ¬ AnalyticAt ℂ (partialDirichletRankinSelberg S χ₁ χ₁) 1 := by
  intro han
  have hnn : (0 : WithTop ℤ) ≤ meromorphicOrderAt (partialDirichletRankinSelberg S χ₁ χ₁) 1 :=
    han.meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_partialDirichletRankinSelberg_self_one S χ₁] at hnn
  exact absurd (WithTop.coe_le_coe.mp hnn) (by omega)

/-- **Unconditional `GL_1 × GL_1` Non-Analyticity Biconditional**:
`¬ AnalyticAt ℂ (partialDirichletRankinSelberg S χ₁ χ₂) 1 ↔ χ₁ = χ₂`. -/
theorem not_analyticAt_partialDirichletRankinSelberg_one_iff (S : Finset ℕ)
    {N : ℕ} [NeZero N] (χ₁ χ₂ : DirichletCharacter ℂ N) :
    ¬ AnalyticAt ℂ (partialDirichletRankinSelberg S χ₁ χ₂) 1 ↔ χ₁ = χ₂ := by
  constructor
  · intro hnot
    by_contra hne
    exact hnot (analyticAt_partialDirichletRankinSelberg_one_of_ne S hne)
  · rintro rfl
    exact not_analyticAt_partialDirichletRankinSelberg_self_one S χ₁

/-- **Unconditional `GL_1 × GL_1` Simple-Pole Biconditional**:
`meromorphicOrderAt (partialDirichletRankinSelberg S χ₁ χ₂) 1 = (-1 : ℤ) ↔ χ₁ = χ₂`. -/
theorem meromorphicOrderAt_partialDirichletRankinSelberg_one_eq_neg_one_iff (S : Finset ℕ)
    {N : ℕ} [NeZero N] (χ₁ χ₂ : DirichletCharacter ℂ N) :
    meromorphicOrderAt (partialDirichletRankinSelberg S χ₁ χ₂) 1 = (-1 : ℤ) ↔ χ₁ = χ₂ := by
  constructor
  · intro hord
    by_contra hne
    have han := analyticAt_partialDirichletRankinSelberg_one_of_ne S hne
    have hnn := han.meromorphicOrderAt_nonneg
    rw [hord] at hnn
    exact absurd (WithTop.coe_le_coe.mp hnn) (by omega)
  · rintro rfl
    exact meromorphicOrderAt_partialDirichletRankinSelberg_self_one S χ₁

/-- **Unconditional `GL_1 × GL_1` Pole Biconditional** (`meromorphicOrderAt < 0`):
`meromorphicOrderAt (partialDirichletRankinSelberg S χ₁ χ₂) 1 < 0 ↔ χ₁ = χ₂`. -/
theorem meromorphicOrderAt_partialDirichletRankinSelberg_one_lt_zero_iff (S : Finset ℕ)
    {N : ℕ} [NeZero N] (χ₁ χ₂ : DirichletCharacter ℂ N) :
    meromorphicOrderAt (partialDirichletRankinSelberg S χ₁ χ₂) 1 < 0 ↔ χ₁ = χ₂ := by
  constructor
  · intro hlt
    by_contra hne
    have han := analyticAt_partialDirichletRankinSelberg_one_of_ne S hne
    exact not_lt_of_ge han.meromorphicOrderAt_nonneg hlt
  · rintro rfl
    rw [meromorphicOrderAt_partialDirichletRankinSelberg_self_one S χ₁]
    exact WithTop.coe_lt_coe.mpr (by omega)

/-- The `1`-dimensional complex `(ZMod N)ˣ`-representation attached to a Dirichlet character
`χ : DirichletCharacter ℂ N`. -/
@[expose]
def dirichletRepresentation {N : ℕ} (χ : DirichletCharacter ℂ N) :
    Representation ℂ (ZMod N)ˣ ℂ where
  toFun u := (χ u : ℂ) • LinearMap.id
  map_one' := by
    ext
    simp
  map_mul' u v := by
    ext
    simp [mul_comm]

/-- Pointwise action of `dirichletRepresentation χ u` on `z : ℂ`. -/
@[simp, grind =]
theorem dirichletRepresentation_apply {N : ℕ} (χ : DirichletCharacter ℂ N)
    (u : (ZMod N)ˣ) (z : ℂ) :
    dirichletRepresentation χ u z = χ u * z :=
  rfl

/-- Every `dirichletRepresentation χ` is an irreducible `(ZMod N)ˣ`-representation over `ℂ`. -/
theorem isIrreducible_dirichletRepresentation {N : ℕ} (χ : DirichletCharacter ℂ N) :
    Representation.IsIrreducible (dirichletRepresentation χ) := by
  refine
    { exists_pair_ne := ⟨⊥, ⊤, ?_⟩
      eq_bot_or_eq_top := fun W ↦ ?_ }
  · intro hbot_top
    have hmem_top : (1 : ℂ) ∈ (⊤ : Subrepresentation (dirichletRepresentation χ)).toSubmodule :=
      Submodule.mem_top
    rw [← hbot_top] at hmem_top
    have h10 : (1 : ℂ) = 0 := (Submodule.mem_bot ℂ).mp hmem_top
    exact one_ne_zero h10
  · rcases eq_bot_or_eq_top W.toSubmodule with hbot | htop
    · left
      exact Subrepresentation.toSubmodule_injective hbot
    · right
      exact Subrepresentation.toSubmodule_injective htop

/-- Two `(ZMod N)ˣ`-representations `dirichletRepresentation χ₁` and `dirichletRepresentation χ₂`
are equivalent if and only if `χ₁ = χ₂`. -/
theorem nonempty_equiv_dirichletRepresentation_iff {N : ℕ}
    (χ₁ χ₂ : DirichletCharacter ℂ N) :
    Nonempty (Representation.Equiv (dirichletRepresentation χ₁) (dirichletRepresentation χ₂)) ↔
      χ₁ = χ₂ := by
  constructor
  · rintro ⟨Φ⟩
    ext u
    have h1_ne : Φ (1 : ℂ) ≠ 0 := by
      intro h0
      have hinj := Φ.toLinearEquiv.injective
      have h10 : (1 : ℂ) = 0 := by
        apply hinj
        rw [map_zero]
        exact h0
      exact one_ne_zero h10
    have hint :=
      Representation.IntertwiningMap.isIntertwining _ _ Φ.toIntertwiningMap u (1 : ℂ)
    have hlhs : Φ.toIntertwiningMap (dirichletRepresentation χ₁ u 1) = χ₁ u * Φ 1 := by
      rw [dirichletRepresentation_apply, ← smul_eq_mul, map_smul, smul_eq_mul]
      rfl
    have hrhs : dirichletRepresentation χ₂ u (Φ.toIntertwiningMap 1) = χ₂ u * Φ 1 := rfl
    rw [hlhs, hrhs] at hint
    exact mul_right_cancel₀ h1_ne hint
  · rintro rfl
    exact ⟨Representation.Equiv.refl (dirichletRepresentation χ₁)⟩

/-- Representation-theoretic `GL_1 × GL_1` simple-pole equivalence:
`meromorphicOrderAt (partialDirichletRankinSelberg S χ₁ χ₂) 1 = -1` if and only if
`dirichletRepresentation χ₁` and `dirichletRepresentation χ₂` are isomorphic representations of
`(ZMod N)ˣ`. -/
theorem meromorphicOrderAt_partialDirichletRankinSelberg_one_eq_neg_one_iff_equiv (S : Finset ℕ)
    {N : ℕ} [NeZero N] (χ₁ χ₂ : DirichletCharacter ℂ N) :
    meromorphicOrderAt (partialDirichletRankinSelberg S χ₁ χ₂) 1 = (-1 : ℤ) ↔
      Nonempty (Representation.Equiv (dirichletRepresentation χ₁) (dirichletRepresentation χ₂)) :=
  (meromorphicOrderAt_partialDirichletRankinSelberg_one_eq_neg_one_iff S χ₁ χ₂).trans
    (nonempty_equiv_dirichletRepresentation_iff χ₁ χ₂).symm

/-- The rank-`2` non-cuspidal Eisenstein Rankin–Selberg `L`-function `ζ(s) * ζ(s)` corresponding
to the isobaric sum `1 ⊞ 1` on `GL_2` paired against `1` on `GL_1`. -/
@[expose]
noncomputable def eisensteinRankTwoL (s : ℂ) : ℂ :=
  riemannZeta s * riemannZeta s

/-- Definitional function equality for `eisensteinRankTwoL`. -/
theorem eisensteinRankTwoL_def :
    eisensteinRankTwoL = fun s ↦ riemannZeta s * riemannZeta s :=
  rfl

/-- Pointwise evaluation of `eisensteinRankTwoL` at `s : ℂ`. -/
@[simp, grind =]
theorem eisensteinRankTwoL_apply (s : ℂ) :
    eisensteinRankTwoL s = riemannZeta s * riemannZeta s :=
  rfl

/-- `eisensteinRankTwoL` is meromorphic on all of `ℂ`. -/
theorem meromorphic_eisensteinRankTwoL : Meromorphic eisensteinRankTwoL := by
  intro s
  exact (meromorphic_riemannZeta s).mul (meromorphic_riemannZeta s)

/-- **Sharpness Counterexample**: `eisensteinRankTwoL` has a double pole
(`meromorphicOrderAt = -2`) at `s = 1`. -/
theorem meromorphicOrderAt_eisensteinRankTwoL_one :
    meromorphicOrderAt eisensteinRankTwoL 1 = (-2 : ℤ) := by
  have hfn : eisensteinRankTwoL = riemannZeta * riemannZeta := rfl
  rw [hfn, meromorphicOrderAt_mul (meromorphic_riemannZeta 1) (meromorphic_riemannZeta 1),
    meromorphicOrderAt_riemannZeta_one]
  rfl

/-- `eisensteinRankTwoL` is not complex-analytic at `s = 1`. -/
theorem not_analyticAt_eisensteinRankTwoL_one :
    ¬ AnalyticAt ℂ eisensteinRankTwoL 1 := by
  intro han
  have hnn := han.meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_eisensteinRankTwoL_one] at hnn
  exact absurd (WithTop.coe_le_coe.mp hnn) (by omega)

/-- Summary sharpness witness demonstrating that without cuspidality, both conclusions of the
Jacquet–Piatetski-Shapiro–Shalika simple-pole theorem fail simultaneously: `eisensteinRankTwoL`
has a pole at `s = 1` despite unequal ranks `2 ≠ 1`, and that pole has order `-2 ≠ -1`. -/
theorem eisensteinRankTwoL_double_pole_counterexample :
    (2 : ℕ) ≠ 1 ∧
      meromorphicOrderAt eisensteinRankTwoL 1 < 0 ∧
      meromorphicOrderAt eisensteinRankTwoL 1 = (-2 : ℤ) ∧
      meromorphicOrderAt eisensteinRankTwoL 1 ≠ (-1 : ℤ) := by
  refine ⟨by omega, ?_, meromorphicOrderAt_eisensteinRankTwoL_one, ?_⟩
  · rw [meromorphicOrderAt_eisensteinRankTwoL_one]
    exact WithTop.coe_lt_coe.mpr (by omega)
  · rw [meromorphicOrderAt_eisensteinRankTwoL_one]
    intro heq
    have hint : (-2 : ℤ) = -1 := WithTop.coe_inj.mp heq
    omega

end PaperLib.RankinSelbergConvolution.ResidueCriterion
