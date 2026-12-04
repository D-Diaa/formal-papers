/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.ChernWeilPontryagin
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge

/-!
# Local Cartan–Bianchi Differential Algebra and Curvature Quadrature

This module develops the local Cartan–Bianchi differential algebra of normed-algebra-valued
alternating forms on a real normed space `E`, together with the algebraic Lagrange polynomial
quadrature identity for quadratic curvature paths `Ω(t) = Ω₀ + t • B + t² • (α ∧ α)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ChernWeil.algWedgePow`: iterated multiplicative wedge powers `Ω^r` of a `2`-form valued in a
  real normed algebra `A`.

## Main results

* `ChernWeil.algWedgePow_eq_wedgeMulPow`: compatibility of `algWedgePow` with `wedgeMulPow` for
  `End(E)`-valued `2`-forms on a finite-dimensional real normed space `E`.
* `ChernWeil.extDerivWithin_cartanCurv` and `ChernWeil.extDerivWithin_algWedgePow_cartanCurv`:
  local Bianchi identities `d Ω = Ω ∧ η - η ∧ Ω` and `d(Ω^r) = Ω^r ∧ η - η ∧ Ω^r` for
  `Ω = d η + η ∧ η`.
* `ChernWeil.tr_wedgeMul_comm`: graded cyclicity `tr(φ ∧ ψ) = (-1)^(k * l) tr(ψ ∧ φ)` for any
  continuous cyclic linear functional `tr : A →L[ℝ] ℝ`.
* `ChernWeil.extDerivWithin_tr_algWedgePow_eq_zero`: local closedness `d tr(Ω^r) = 0`.
* `ChernWeil.extDerivWithin_tr_algWedgePow_wedgeMul`: local transgression derivative
  `d tr(Ω^m ∧ α) = tr(Ω^m ∧ (d α + η ∧ α + α ∧ η))`.
* `ChernWeil.tr_algWedgePow_sub_eq_sum_lagrangeWeight`: exact Lagrange quadrature expressing
  `tr(Ω(1)^(m+1)) - tr(Ω(0)^(m+1))` as a finite linear combination of `(m + 1) tr(Ω(i)^m ∧ Ω̇(i))`
  at integer nodes `i = 0, ..., 2m`.
-/

public section

noncomputable section

open Filter Module Polynomial Set TauCeti
open scoped ContDiff Topology

namespace ChernWeil

section LocalCartanAlgebra

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

private def castAlt {k l : ℕ} (h : k = l) (φ : E [⋀^Fin k]→L[ℝ] A) : E [⋀^Fin l]→L[ℝ] A :=
  h ▸ φ

private theorem castAlt_apply {k l : ℕ} (h : k = l) (φ : E [⋀^Fin k]→L[ℝ] A) (v : Fin l → E) :
    castAlt h φ v = φ (v ∘ Fin.cast h) := by subst h; rfl

private theorem castAlt_wedgeMul_left {k k' l : ℕ} (h : k = k') (φ : E [⋀^Fin k]→L[ℝ] A)
    (ψ : E [⋀^Fin l]→L[ℝ] A) (v : Fin (k' + l) → E) :
    (castAlt h φ).wedgeMul ψ v = φ.wedgeMul ψ (v ∘ Fin.cast (by omega)) := by subst h; rfl

private theorem castAlt_wedgeMul_right {k l l' : ℕ} (h : l = l') (φ : E [⋀^Fin k]→L[ℝ] A)
    (ψ : E [⋀^Fin l]→L[ℝ] A) (v : Fin (k + l') → E) :
    φ.wedgeMul (castAlt h ψ) v = φ.wedgeMul ψ (v ∘ Fin.cast (by omega)) := by subst h; rfl

private theorem wedgeMul_sub_left {k l : ℕ} (φ₁ φ₂ : E [⋀^Fin k]→L[ℝ] A)
    (ψ : E [⋀^Fin l]→L[ℝ] A) : (φ₁ - φ₂).wedgeMul ψ = φ₁.wedgeMul ψ - φ₂.wedgeMul ψ := by
  rw [sub_eq_add_neg, ContinuousAlternatingMap.wedgeMul_add_left, ← neg_one_smul ℝ,
    ContinuousAlternatingMap.wedgeMul_smul_left, neg_one_smul ℝ, ← sub_eq_add_neg]

private theorem wedgeMul_sub_right {k l : ℕ} (φ : E [⋀^Fin k]→L[ℝ] A)
    (ψ₁ ψ₂ : E [⋀^Fin l]→L[ℝ] A) : φ.wedgeMul (ψ₁ - ψ₂) = φ.wedgeMul ψ₁ - φ.wedgeMul ψ₂ := by
  rw [sub_eq_add_neg, ContinuousAlternatingMap.wedgeMul_add_right, ← neg_one_smul ℝ,
    ContinuousAlternatingMap.wedgeMul_smul_right, neg_one_smul ℝ, ← sub_eq_add_neg]

private theorem sum_wedgeMul {ι : Type*} {k l : ℕ} (s : Finset ι)
    (f : ι → E [⋀^Fin k]→L[ℝ] A) (ψ : E [⋀^Fin l]→L[ℝ] A) :
    (∑ i ∈ s, f i).wedgeMul ψ = ∑ i ∈ s, (f i).wedgeMul ψ := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ContinuousAlternatingMap.wedgeMul_def,
      ContinuousAlternatingMap.pairedWedge_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousAlternatingMap.wedgeMul_add_left, ih]

/-- Iterated multiplicative wedge powers `Ω^r` of a `2`-form `Ω` valued in a real normed algebra
`A`. -/
def algWedgePow (Ω : E [⋀^Fin 2]→L[ℝ] A) : (r : ℕ) → E [⋀^Fin (2 * r)]→L[ℝ] A
  | 0 => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : A)
  | r + 1 => (algWedgePow Ω r).wedgeMul Ω

/-- The zeroth multiplicative wedge power of a `2`-form is the constant `0`-form `1`. -/
@[simp]
theorem algWedgePow_zero (Ω : E [⋀^Fin 2]→L[ℝ] A) :
    algWedgePow Ω 0 = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : A) := by
  rfl

/-- The `(r + 1)`-th multiplicative wedge power is `(algWedgePow Ω r).wedgeMul Ω`. -/
@[simp]
theorem algWedgePow_succ (Ω : E [⋀^Fin 2]→L[ℝ] A) (r : ℕ) :
    algWedgePow Ω (r + 1) = (algWedgePow Ω r).wedgeMul Ω := by
  rfl

private theorem algWedgePow_congr (Ω : E [⋀^Fin 2]→L[ℝ] A) {a b : ℕ} (h : a = b)
    (v : Fin (2 * a) → E) : algWedgePow Ω a v = algWedgePow Ω b (v ∘ Fin.cast (by omega)) := by
  subst h; rfl

/-- On a finite-dimensional real normed space `E`, `algWedgePow` agrees with `wedgeMulPow` for
`End(E)`-valued `2`-forms. -/
theorem algWedgePow_eq_wedgeMulPow [FiniteDimensional ℝ E]
    (Ω : E [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E)) (r : ℕ) : algWedgePow Ω r = wedgeMulPow Ω r := by
  induction r with
  | zero => exact ContinuousAlternatingMap.ext fun v ↦ (wedgeMulPow_zero Ω v).symm
  | succ r ih => rw [algWedgePow_succ, ih, ← wedgeMulPow_succ]

private theorem extDerivWithin_wedgeMul {k l : ℕ} {s : Set E} {z : E}
    {φ : E → E [⋀^Fin k]→L[ℝ] A} {ψ : E → E [⋀^Fin l]→L[ℝ] A}
    (hs : UniqueDiffWithinAt ℝ s z) (hφ : DifferentiableWithinAt ℝ φ s z)
    (hψ : DifferentiableWithinAt ℝ ψ s z) (v : Fin (k + l + 1) → E) :
    extDerivWithin (fun y ↦ (φ y).wedgeMul (ψ y)) s z v =
      (extDerivWithin φ s z).wedgeMul (ψ z) (v ∘ Fin.cast (by omega)) +
        (-1 : ℝ) ^ k • (φ z).wedgeMul (extDerivWithin ψ s z) (v ∘ Fin.cast (by omega)) := by
  have heq : (fun y ↦ (φ y).wedgeMul (ψ y)) =
      fun y ↦ ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ A)
        (ContinuousLinearMap.mul ℝ A).continuous₂ (φ y) (ψ y) :=
    funext fun y ↦ ContinuousAlternatingMap.wedgeMul_def (φ y) (ψ y)
  rw [heq, TauCeti.extDerivWithin_pairedWedge _ hs hφ hψ v]
  simp only [← ContinuousAlternatingMap.wedgeMul_def]

/-- Regularity of the multiplicative wedge product of normed-algebra-valued alternating forms. -/
theorem contDiffWithinAt_wedgeMul {k l : ℕ} {n : ℕ∞ω} {s : Set E} {z : E}
    {φ : E → E [⋀^Fin k]→L[ℝ] A} {ψ : E → E [⋀^Fin l]→L[ℝ] A}
    (hφ : ContDiffWithinAt ℝ n φ s z) (hψ : ContDiffWithinAt ℝ n ψ s z) :
    ContDiffWithinAt ℝ n (fun y ↦ (φ y).wedgeMul (ψ y)) s z := by
  have heq : (fun y ↦ (φ y).wedgeMul (ψ y)) =
      fun y ↦ ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ A)
        (ContinuousLinearMap.mul ℝ A).continuous₂ (φ y) (ψ y) :=
    funext fun y ↦ ContinuousAlternatingMap.wedgeMul_def (φ y) (ψ y)
  rw [heq]
  exact (contDiffWithinAt_const (c := ContinuousLinearMap.mul ℝ A)).pairedWedge hφ hψ

/-- Regularity of iterated multiplicative wedge powers of a `2`-form. -/
theorem contDiffWithinAt_algWedgePow {n : ℕ∞ω} {s : Set E} {z : E}
    {Ω : E → E [⋀^Fin 2]→L[ℝ] A} (hΩ : ContDiffWithinAt ℝ n Ω s z) (r : ℕ) :
    ContDiffWithinAt ℝ n (fun y ↦ algWedgePow (Ω y) r) s z := by
  induction r with
  | zero => exact contDiffWithinAt_const
  | succ r ih => exact contDiffWithinAt_wedgeMul ih hΩ

/-- Smoothness of the exterior derivative `extDerivWithin` of a `C^∞` form on a `UniqueDiffOn`
set. -/
theorem contDiffWithinAt_extDerivWithin {k : ℕ} {s : Set E} {z : E}
    {η : E → E [⋀^Fin k]→L[ℝ] A} (hs : UniqueDiffOn ℝ s) (hz : z ∈ s)
    (hη : ContDiffWithinAt ℝ ∞ η s z) :
    ContDiffWithinAt ℝ ∞ (extDerivWithin η s) s z := by
  have hf := hη.fderivWithin_right (m := ∞) hs (by simp) hz
  have heq : extDerivWithin η s = fun y ↦
      ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E A (fderivWithin ℝ η s y) :=
    funext fun y ↦ (ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply _).symm
  rw [heq]
  exact (ContinuousLinearMap.contDiff _).contDiffAt.comp_contDiffWithinAt z hf

/-- **Local Bianchi identity**: for a smooth `A`-valued `1`-form `η` and its Cartan curvature
`Ω = d η + η ∧ η`, we have `d Ω = Ω ∧ η - η ∧ Ω`. -/
theorem extDerivWithin_cartanCurv {s : Set E} {z : E} (hs : UniqueDiffOn ℝ s)
    (hz : z ∈ s) (hz_cl : z ∈ closure (interior s))
    {η : E → E [⋀^Fin 1]→L[ℝ] A} (hη : ContDiffWithinAt ℝ ∞ η s z) (v : Fin 3 → E) :
    let Ω : E → E [⋀^Fin 2]→L[ℝ] A := fun y ↦ extDerivWithin η s y + (η y).wedgeMul (η y)
    extDerivWithin Ω s z v =
      (Ω z).wedgeMul (η z) v - (η z).wedgeMul (Ω z) (v ∘ Fin.cast (by omega)) := by
  intro Ω
  have hsu := hs z hz
  have hη_d := hη.differentiableWithinAt (by simp)
  have hadd : extDerivWithin Ω s z = extDerivWithin (extDerivWithin η s) s z +
      extDerivWithin (fun y ↦ (η y).wedgeMul (η y)) s z :=
    extDerivWithin_add hsu ((contDiffWithinAt_extDerivWithin hs hz hη).differentiableWithinAt
      (by simp)) ((contDiffWithinAt_wedgeMul hη hη).differentiableWithinAt (by simp))
  rw [hadd, ContinuousAlternatingMap.add_apply,
    extDerivWithin_extDerivWithin_apply hη (by simp) hs hz_cl hz,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, zero_add,
    extDerivWithin_wedgeMul hsu hη_d hη_d v]
  simp only [Ω, pow_one, neg_smul, one_smul, ContinuousAlternatingMap.wedgeMul_add_left,
    ContinuousAlternatingMap.wedgeMul_add_right, ContinuousAlternatingMap.add_apply]
  have hassoc := ContinuousAlternatingMap.wedgeMul_assoc (η z) (η z) (η z) v
  have hcast : v ∘ Fin.cast (show 1 + 1 + 1 = 3 by omega) = v := funext fun _ ↦ rfl
  rw [hassoc, hcast]; abel

/-- **Iterated local Bianchi identity**: for `Ω = d η + η ∧ η` and every `r : ℕ`,
`d(Ω^r) = Ω^r ∧ η - η ∧ Ω^r`. -/
theorem extDerivWithin_algWedgePow_cartanCurv {s : Set E} {z : E}
    (hs : UniqueDiffOn ℝ s) (hz : z ∈ s) (hz_cl : z ∈ closure (interior s))
    {η : E → E [⋀^Fin 1]→L[ℝ] A} (hη : ContDiffWithinAt ℝ ∞ η s z) (r : ℕ)
    (v : Fin (2 * r + 1) → E) :
    let Ω : E → E [⋀^Fin 2]→L[ℝ] A := fun y ↦ extDerivWithin η s y + (η y).wedgeMul (η y)
    extDerivWithin (fun y ↦ algWedgePow (Ω y) r) s z v =
      (algWedgePow (Ω z) r).wedgeMul (η z) v -
        (η z).wedgeMul (algWedgePow (Ω z) r) (v ∘ Fin.cast (by omega)) := by
  intro Ω
  have hsu := hs z hz
  have hΩ_s : ContDiffWithinAt ℝ ∞ Ω s z :=
    (contDiffWithinAt_extDerivWithin hs hz hη).add (contDiffWithinAt_wedgeMul hη hη)
  have hΩ_d := hΩ_s.differentiableWithinAt (by simp)
  induction r with
  | zero =>
    let c₀ : E [⋀^Fin 0]→L[ℝ] A := ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : A)
    have hzero : extDerivWithin (fun y ↦ algWedgePow (Ω y) 0) s z = 0 := by
      change ContinuousAlternatingMap.alternatizeUncurryFin (fderivWithin ℝ (fun _ ↦ c₀) s z) = 0
      rw [(hasFDerivWithinAt_const c₀ z s).fderivWithin hsu]
      exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 0) ℝ E A)
    rw [hzero, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      ContinuousAlternatingMap.wedgeMul_def, ContinuousAlternatingMap.wedgeMul_def,
      ContinuousAlternatingMap.pairedWedge_apply_zero_left,
      ContinuousAlternatingMap.pairedWedge_apply_zero_right]
    simp [algWedgePow_zero]
  | succ r ih =>
    have hpow_d := (contDiffWithinAt_algWedgePow hΩ_s r).differentiableWithinAt (by simp)
    change extDerivWithin (fun y ↦ (algWedgePow (Ω y) r).wedgeMul (Ω y)) s z v = _
    rw [extDerivWithin_wedgeMul hsu hpow_d hΩ_d v]
    have heven : (-1 : ℝ) ^ (2 * r) = 1 := by simp [pow_mul]
    rw [heven, one_smul]
    have hleft_eq : extDerivWithin (fun y ↦ algWedgePow (Ω y) r) s z =
        (algWedgePow (Ω z) r).wedgeMul (η z) -
          castAlt (by omega) ((η z).wedgeMul (algWedgePow (Ω z) r)) :=
      ContinuousAlternatingMap.ext fun u ↦ by
        rw [ih u, ContinuousAlternatingMap.sub_apply, castAlt_apply]
    have hright_eq : extDerivWithin Ω s z =
        (Ω z).wedgeMul (η z) - castAlt (by omega) ((η z).wedgeMul (Ω z)) :=
      ContinuousAlternatingMap.ext fun u ↦ by
        rw [extDerivWithin_cartanCurv hs hz hz_cl hη u, ContinuousAlternatingMap.sub_apply,
          castAlt_apply]
    rw [hleft_eq, hright_eq, wedgeMul_sub_left, wedgeMul_sub_right,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sub_apply,
      castAlt_wedgeMul_left, castAlt_wedgeMul_right]
    have ha1 : ((algWedgePow (Ω z) r).wedgeMul (η z)).wedgeMul (Ω z)
        (v ∘ Fin.cast (show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega)) =
        (algWedgePow (Ω z) r).wedgeMul ((η z).wedgeMul (Ω z))
          (v ∘ Fin.cast (show 2 * r + (1 + 2) = 2 * (r + 1) + 1 by omega)) := by
      rw [ContinuousAlternatingMap.wedgeMul_assoc]; rfl
    have ha2 : (algWedgePow (Ω z) r).wedgeMul ((Ω z).wedgeMul (η z))
        (v ∘ Fin.cast (show 2 * r + (2 + 1) = 2 * (r + 1) + 1 by omega)) =
        ((algWedgePow (Ω z) r).wedgeMul (Ω z)).wedgeMul (η z) v := by
      symm
      simpa [Function.comp_def] using
        ContinuousAlternatingMap.wedgeMul_assoc (algWedgePow (Ω z) r) (Ω z) (η z) v
    have ha3 : ((η z).wedgeMul (algWedgePow (Ω z) r)).wedgeMul (Ω z)
        ((v ∘ Fin.cast (show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega)) ∘
          Fin.cast (show 1 + 2 * r + 2 = 2 * r + 1 + 2 by omega)) =
        (η z).wedgeMul ((algWedgePow (Ω z) r).wedgeMul (Ω z))
          (v ∘ Fin.cast (show 1 + 2 * (r + 1) = 2 * (r + 1) + 1 by omega)) := by
      rw [ContinuousAlternatingMap.wedgeMul_assoc]; rfl
    have ha4 : (algWedgePow (Ω z) r).wedgeMul ((η z).wedgeMul (Ω z))
        ((v ∘ Fin.cast (show 2 * r + (2 + 1) = 2 * (r + 1) + 1 by omega)) ∘
          Fin.cast (show 2 * r + (1 + 2) = 2 * r + (2 + 1) by omega)) =
        (algWedgePow (Ω z) r).wedgeMul ((η z).wedgeMul (Ω z))
          (v ∘ Fin.cast (show 2 * r + (1 + 2) = 2 * (r + 1) + 1 by omega)) := rfl
    rw [ha1, ha2, ha3, ha4, algWedgePow_succ]; abel

/-- **Graded cyclicity of cyclic functionals**: if `tr : A →L[ℝ] ℝ` satisfies
`tr (a * b) = tr (b * a)`, then `tr (φ ∧ ψ) = (-1)^(k * l) tr (ψ ∧ φ)`. -/
theorem tr_wedgeMul_comm (tr : A →L[ℝ] ℝ) (htr : ∀ a b : A, tr (a * b) = tr (b * a))
    {k l : ℕ} (φ : E [⋀^Fin k]→L[ℝ] A) (ψ : E [⋀^Fin l]→L[ℝ] A) (v : Fin (k + l) → E) :
    tr (φ.wedgeMul ψ v) =
      (-1 : ℝ) ^ (k * l) * tr (ψ.wedgeMul φ (v ∘ Fin.cast (Nat.add_comm l k))) := by
  let μ : A →L[ℝ] A →L[ℝ] ℝ := ContinuousLinearMap.postcomp A tr ∘SL ContinuousLinearMap.mul ℝ A
  have hrew {p q : ℕ} (f : E [⋀^Fin p]→L[ℝ] A) (g : E [⋀^Fin q]→L[ℝ] A) (u : Fin (p + q) → E) :
      tr (f.wedgeMul g u) = ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ f g u := by
    rw [ContinuousAlternatingMap.wedgeMul_def]
    have hpost := ContinuousAlternatingMap.pairedWedge_postcomp tr (ContinuousLinearMap.mul ℝ A)
      (ContinuousLinearMap.mul ℝ A).continuous₂ f g
    simpa only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply] using
      congrArg (fun h ↦ h u) hpost.symm
  rw [hrew, hrew, ContinuousAlternatingMap.pairedWedge_comm μ.continuous₂ htr φ ψ v, smul_eq_mul]

/-- **Local Chern–Weil closedness**: for any continuous cyclic functional `tr : A →L[ℝ] ℝ` and
Cartan curvature `Ω = d η + η ∧ η`, the form `tr(Ω^r)` has vanishing exterior derivative. -/
theorem extDerivWithin_tr_algWedgePow_eq_zero (tr : A →L[ℝ] ℝ)
    (htr : ∀ a b : A, tr (a * b) = tr (b * a)) {s : Set E} {z : E}
    (hs : UniqueDiffOn ℝ s) (hz : z ∈ s) (hz_cl : z ∈ closure (interior s))
    {η : E → E [⋀^Fin 1]→L[ℝ] A} (hη : ContDiffWithinAt ℝ ∞ η s z) (r : ℕ) :
    let Ω : E → E [⋀^Fin 2]→L[ℝ] A := fun y ↦ extDerivWithin η s y + (η y).wedgeMul (η y)
    extDerivWithin (fun y ↦ tr.compContinuousAlternatingMap (algWedgePow (Ω y) r)) s z = 0 := by
  intro Ω
  have hΩ_s : ContDiffWithinAt ℝ ∞ Ω s z :=
    (contDiffWithinAt_extDerivWithin hs hz hη).add (contDiffWithinAt_wedgeMul hη hη)
  have hpow_d := (contDiffWithinAt_algWedgePow hΩ_s r).differentiableWithinAt (by simp)
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.extDerivWithin_compContinuousAlternatingMap tr (hs z hz) hpow_d,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    extDerivWithin_algWedgePow_cartanCurv hs hz hz_cl hη r v, map_sub,
    tr_wedgeMul_comm tr htr (algWedgePow (Ω z) r) (η z) v]
  simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  have heven : (-1 : ℝ) ^ (2 * r * 1) = 1 := by simp [pow_mul]
  rw [heven, one_mul, sub_self]

/-- **Local Chern–Weil transgression derivative**: for smooth `1`-forms `η, α`, Cartan curvature
`Ω = d η + η ∧ η`, and variation `Ω̇ = d α + η ∧ α + α ∧ η`, we have
`d tr(Ω^m ∧ α) = tr(Ω^m ∧ Ω̇)`. -/
theorem extDerivWithin_tr_algWedgePow_wedgeMul (tr : A →L[ℝ] ℝ)
    (htr : ∀ a b : A, tr (a * b) = tr (b * a)) {s : Set E} {z : E}
    (hs : UniqueDiffOn ℝ s) (hz : z ∈ s) (hz_cl : z ∈ closure (interior s))
    {η α : E → E [⋀^Fin 1]→L[ℝ] A} (hη : ContDiffWithinAt ℝ ∞ η s z)
    (hα : ContDiffWithinAt ℝ ∞ α s z) (m : ℕ) (v : Fin (2 * m + 2) → E) :
    let Ω : E → E [⋀^Fin 2]→L[ℝ] A := fun y ↦ extDerivWithin η s y + (η y).wedgeMul (η y)
    let Ωdot : E [⋀^Fin 2]→L[ℝ] A :=
      extDerivWithin α s z + (η z).wedgeMul (α z) + (α z).wedgeMul (η z)
    extDerivWithin
      (fun y ↦ tr.compContinuousAlternatingMap ((algWedgePow (Ω y) m).wedgeMul (α y))) s z v =
      tr ((algWedgePow (Ω z) m).wedgeMul Ωdot v) := by
  intro Ω Ωdot
  have hΩ_s : ContDiffWithinAt ℝ ∞ Ω s z :=
    (contDiffWithinAt_extDerivWithin hs hz hη).add (contDiffWithinAt_wedgeMul hη hη)
  have hpow_s := contDiffWithinAt_algWedgePow hΩ_s m
  have hprod_d := (contDiffWithinAt_wedgeMul hpow_s hα).differentiableWithinAt (by simp)
  rw [ContinuousLinearMap.extDerivWithin_compContinuousAlternatingMap tr (hs z hz) hprod_d,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    extDerivWithin_wedgeMul (hs z hz) (hpow_s.differentiableWithinAt (by simp))
      (hα.differentiableWithinAt (by simp)) v, map_add]
  have heven : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
  rw [heven, one_smul]
  have hdpow : extDerivWithin (fun y ↦ algWedgePow (Ω y) m) s z =
      (algWedgePow (Ω z) m).wedgeMul (η z) -
        castAlt (by omega) ((η z).wedgeMul (algWedgePow (Ω z) m)) :=
    ContinuousAlternatingMap.ext fun u ↦ by
      rw [extDerivWithin_algWedgePow_cartanCurv hs hz hz_cl hη m u,
        ContinuousAlternatingMap.sub_apply, castAlt_apply]
  rw [hdpow, wedgeMul_sub_left, ContinuousAlternatingMap.sub_apply, castAlt_wedgeMul_left, map_sub]
  have ha1 : ((algWedgePow (Ω z) m).wedgeMul (η z)).wedgeMul (α z)
      (v ∘ Fin.cast (show 2 * m + 1 + 1 = 2 * m + 1 + 1 by omega)) =
      (algWedgePow (Ω z) m).wedgeMul ((η z).wedgeMul (α z)) v := by
    rw [ContinuousAlternatingMap.wedgeMul_assoc]; rfl
  have ha2 : ((η z).wedgeMul (algWedgePow (Ω z) m)).wedgeMul (α z)
      ((v ∘ Fin.cast (show 2 * m + 1 + 1 = 2 * m + 1 + 1 by omega)) ∘
        Fin.cast (show 1 + 2 * m + 1 = 2 * m + 1 + 1 by omega)) =
      (η z).wedgeMul ((algWedgePow (Ω z) m).wedgeMul (α z))
        (v ∘ Fin.cast (show 1 + (2 * m + 1) = 2 * m + 1 + 1 by omega)) := by
    rw [ContinuousAlternatingMap.wedgeMul_assoc]; rfl
  have hcyc : tr ((η z).wedgeMul ((algWedgePow (Ω z) m).wedgeMul (α z))
      (v ∘ Fin.cast (show 1 + (2 * m + 1) = 2 * m + 1 + 1 by omega))) =
      -tr ((algWedgePow (Ω z) m).wedgeMul ((α z).wedgeMul (η z)) v) := by
    rw [tr_wedgeMul_comm tr htr (η z) ((algWedgePow (Ω z) m).wedgeMul (α z))]
    have hodd : (-1 : ℝ) ^ (1 * (2 * m + 1)) = -1 := by simp [pow_add, pow_mul]
    rw [hodd, neg_one_mul]; congr 2; rw [ContinuousAlternatingMap.wedgeMul_assoc]; rfl
  have hrhs : tr ((algWedgePow (Ω z) m).wedgeMul Ωdot v) =
      tr ((algWedgePow (Ω z) m).wedgeMul (extDerivWithin α s z) v) +
        tr ((algWedgePow (Ω z) m).wedgeMul ((η z).wedgeMul (α z)) v) +
        tr ((algWedgePow (Ω z) m).wedgeMul ((α z).wedgeMul (η z)) v) := by
    simp only [Ωdot, ContinuousAlternatingMap.wedgeMul_add_right,
      ContinuousAlternatingMap.add_apply, map_add]
  have hcast2 : v ∘ Fin.cast (show 2 * m + (1 + 1) = 2 * m + 1 + 1 by omega) = v :=
    funext fun _ ↦ rfl
  rw [ha1, ha2, hcyc, hcast2, hrhs]; ring

/-! ### Algebraic polynomial quadrature for quadratic curvature paths -/

private def algWedgePow1 (α : E [⋀^Fin 1]→L[ℝ] A) : (n : ℕ) → E [⋀^Fin n]→L[ℝ] A
  | 0 => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : A)
  | n + 1 => (algWedgePow1 α n).wedgeMul α

private theorem algWedgePow_wedgeMul_self (α : E [⋀^Fin 1]→L[ℝ] A) (r : ℕ) :
    algWedgePow (α.wedgeMul α) r = algWedgePow1 α (2 * r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [algWedgePow_succ, ih]
    exact (ContinuousAlternatingMap.wedgeMul_assoc (algWedgePow1 α (2 * r)) α α v).symm

private theorem wedgeMul_algWedgePow1_comm (α : E [⋀^Fin 1]→L[ℝ] A) (n : ℕ)
    (v : Fin (1 + n) → E) :
    α.wedgeMul (algWedgePow1 α n) v =
      (algWedgePow1 α n).wedgeMul α (v ∘ Fin.cast (Nat.add_comm n 1)) := by
  induction n with
  | zero =>
    rw [ContinuousAlternatingMap.wedgeMul_def, ContinuousAlternatingMap.wedgeMul_def,
      ContinuousAlternatingMap.pairedWedge_apply_zero_right,
      ContinuousAlternatingMap.pairedWedge_apply_zero_left]
    simp [algWedgePow1]
  | succ n ih =>
    have hassoc : (α.wedgeMul (algWedgePow1 α n)).wedgeMul α
        (v ∘ Fin.cast (show 1 + n + 1 = 1 + (n + 1) by omega)) =
        α.wedgeMul ((algWedgePow1 α n).wedgeMul α) v := by
      simpa [Function.comp_def] using ContinuousAlternatingMap.wedgeMul_assoc α
        (algWedgePow1 α n) α (v ∘ Fin.cast (show 1 + n + 1 = 1 + (n + 1) by omega))
    have hstep : α.wedgeMul (algWedgePow1 α n) =
        castAlt (Nat.add_comm n 1) ((algWedgePow1 α n).wedgeMul α) :=
      ContinuousAlternatingMap.ext fun u ↦ by rw [castAlt_apply]; exact ih u
    change α.wedgeMul ((algWedgePow1 α n).wedgeMul α) v = _
    rw [← hassoc, hstep, castAlt_wedgeMul_left]; rfl

private theorem tr_algWedgePow_wedgeMul_self_eq_zero (tr : A →L[ℝ] ℝ)
    (htr : ∀ a b : A, tr (a * b) = tr (b * a)) (α : E [⋀^Fin 1]→L[ℝ] A) {r : ℕ} (hr : 1 ≤ r)
    (v : Fin (2 * r) → E) : tr (algWedgePow (α.wedgeMul α) r v) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [algWedgePow_wedgeMul_self]
  change tr (((algWedgePow1 α (2 * m + 1)).wedgeMul α) v) = 0
  have hswap := tr_wedgeMul_comm tr htr (algWedgePow1 α (2 * m + 1)) α v
  have hodd : (-1 : ℝ) ^ ((2 * m + 1) * 1) = -1 := by simp [pow_add, pow_mul]
  rw [hodd, neg_one_mul, wedgeMul_algWedgePow1_comm] at hswap
  have hcomp : (v ∘ Fin.cast (Nat.add_comm 1 (2 * m + 1))) ∘
      Fin.cast (Nat.add_comm (2 * m + 1) 1) = v := funext fun _ ↦ rfl
  rw [hcomp] at hswap; linarith

private theorem algWedgePow_add (Ω : E [⋀^Fin 2]→L[ℝ] A) (a b : ℕ)
    (v : Fin (2 * a + 2 * b) → E) :
    (algWedgePow Ω a).wedgeMul (algWedgePow Ω b) v =
      algWedgePow Ω (a + b) (v ∘ Fin.cast (by omega)) := by
  induction b with
  | zero =>
    rw [ContinuousAlternatingMap.wedgeMul_def,
      ContinuousAlternatingMap.pairedWedge_apply_zero_right]
    simp only [algWedgePow_zero, ContinuousLinearMap.mul_apply', Nat.add_zero]
    change (algWedgePow Ω a) v * 1 = (algWedgePow Ω a) (v ∘ Fin.cast (by omega))
    rw [mul_one]; rfl
  | succ b ih =>
    have hstep : ((algWedgePow Ω a).wedgeMul (algWedgePow Ω b)).wedgeMul Ω
        (v ∘ Fin.cast (show 2 * a + 2 * b + 2 = 2 * a + 2 * (b + 1) by omega)) =
        (algWedgePow Ω a).wedgeMul (algWedgePow Ω (b + 1)) v := by
      simpa [algWedgePow_succ, Function.comp_def] using ContinuousAlternatingMap.wedgeMul_assoc
        (algWedgePow Ω a) (algWedgePow Ω b) Ω (v ∘ Fin.cast (by omega))
    have heq : (algWedgePow Ω a).wedgeMul (algWedgePow Ω b) =
        castAlt (show 2 * (a + b) = 2 * a + 2 * b by omega) (algWedgePow Ω (a + b)) :=
      ContinuousAlternatingMap.ext fun u ↦ by rw [castAlt_apply]; exact ih u
    rw [← hstep, heq, castAlt_wedgeMul_left]; rfl

private theorem tr_algWedgePow_shift (tr : A →L[ℝ] ℝ)
    (htr : ∀ a b : A, tr (a * b) = tr (b * a)) (Ω Ωdot : E [⋀^Fin 2]→L[ℝ] A)
    (a b : ℕ) (v : Fin (2 * a + 2 + 2 * b) → E) :
    tr ((((algWedgePow Ω a).wedgeMul Ωdot).wedgeMul (algWedgePow Ω b)) v) =
      tr ((algWedgePow Ω (a + b)).wedgeMul Ωdot (v ∘ Fin.cast (by omega))) := by
  rw [tr_wedgeMul_comm tr htr ((algWedgePow Ω a).wedgeMul Ωdot) (algWedgePow Ω b) v]
  have heven : (-1 : ℝ) ^ ((2 * a + 2) * (2 * b)) = 1 := by
    rw [show (2 * a + 2) * (2 * b) = 2 * ((2 * a + 2) * b) by ring, pow_mul]; norm_num
  rw [heven, one_mul]; congr 1
  have hassoc : ((algWedgePow Ω b).wedgeMul (algWedgePow Ω a)).wedgeMul Ωdot
      (v ∘ Fin.cast (show 2 * b + 2 * a + 2 = 2 * a + 2 + 2 * b by omega)) =
      (algWedgePow Ω b).wedgeMul ((algWedgePow Ω a).wedgeMul Ωdot)
        (v ∘ Fin.cast (Nat.add_comm (2 * b) (2 * a + 2))) := by
    rw [ContinuousAlternatingMap.wedgeMul_assoc]; rfl
  have hba : (algWedgePow Ω b).wedgeMul (algWedgePow Ω a) =
      castAlt (show 2 * (a + b) = 2 * b + 2 * a by omega) (algWedgePow Ω (a + b)) :=
    ContinuousAlternatingMap.ext fun u ↦ by
      rw [algWedgePow_add, castAlt_apply, algWedgePow_congr Ω (Nat.add_comm b a)]; rfl
  rw [← hassoc, hba, castAlt_wedgeMul_left]; rfl

private theorem sum_range_shift_pad {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n d : ℕ) (hd : d ≤ 2) (t : ℝ) (f : ℕ → V) :
    ∑ k ∈ Finset.range n, (t ^ d * t ^ k) • f k =
      ∑ k ∈ Finset.range (n + 2),
        (t ^ k) • (if d ≤ k ∧ k < n + d then f (k - d) else 0) := by
  have hsplit : ∑ k ∈ Finset.range (n + 2),
      (t ^ k) • (if d ≤ k ∧ k < n + d then f (k - d) else 0) =
      ∑ k ∈ Finset.Ico d (n + d), (t ^ k) • f (k - d) := by
    simp_rw [smul_ite, smul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_add, Nat.add_sub_cancel_left]

private theorem exists_poly_algWedgePow_quad (Ω₀ B C : E [⋀^Fin 2]→L[ℝ] A) (r : ℕ) :
    ∃ c : ℕ → E [⋀^Fin (2 * r)]→L[ℝ] A,
      (∀ t : ℝ, algWedgePow (Ω₀ + t • B + (t ^ 2) • C) r =
        ∑ k ∈ Finset.range (2 * r + 1), (t ^ k) • c k) ∧
      c (2 * r) = algWedgePow C r := by
  induction r with
  | zero =>
    exact ⟨fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : A),
      fun t ↦ by simp [algWedgePow_zero], rfl⟩
  | succ r ih =>
    obtain ⟨c, hc_eval, hc_top⟩ := ih
    let c' : ℕ → E [⋀^Fin (2 * (r + 1))]→L[ℝ] A := fun k ↦
      (if 0 ≤ k ∧ k < 2 * r + 1 then (c (k - 0)).wedgeMul Ω₀ else 0) +
      (if 1 ≤ k ∧ k < 2 * r + 2 then (c (k - 1)).wedgeMul B else 0) +
      (if 2 ≤ k ∧ k < 2 * r + 3 then (c (k - 2)).wedgeMul C else 0)
    refine ⟨c', fun t ↦ ?_, ?_⟩
    · rw [algWedgePow_succ, hc_eval t, ContinuousAlternatingMap.wedgeMul_add_right,
        ContinuousAlternatingMap.wedgeMul_add_right, ContinuousAlternatingMap.wedgeMul_smul_right,
        ContinuousAlternatingMap.wedgeMul_smul_right, sum_wedgeMul, sum_wedgeMul, sum_wedgeMul,
        Finset.smul_sum, Finset.smul_sum]
      have h0 : ∑ k ∈ Finset.range (2 * r + 1), ((t ^ k) • c k).wedgeMul Ω₀ =
          ∑ k ∈ Finset.range (2 * r + 3), (t ^ k) •
            (if 0 ≤ k ∧ k < 2 * r + 1 then (c (k - 0)).wedgeMul Ω₀ else 0) := by
        simpa only [pow_zero, one_mul, ContinuousAlternatingMap.wedgeMul_smul_left, Nat.add_zero]
          using sum_range_shift_pad (2 * r + 1) 0 (by omega) t (fun k ↦ (c k).wedgeMul Ω₀)
      have h1 : ∑ k ∈ Finset.range (2 * r + 1), t • ((t ^ k) • c k).wedgeMul B =
          ∑ k ∈ Finset.range (2 * r + 3), (t ^ k) •
            (if 1 ≤ k ∧ k < 2 * r + 2 then (c (k - 1)).wedgeMul B else 0) := by
        simpa only [pow_one, ContinuousAlternatingMap.wedgeMul_smul_left, smul_smul,
          Nat.add_assoc] using
          sum_range_shift_pad (2 * r + 1) 1 (by omega) t (fun k ↦ (c k).wedgeMul B)
      have h2 : ∑ k ∈ Finset.range (2 * r + 1), (t ^ 2) • ((t ^ k) • c k).wedgeMul C =
          ∑ k ∈ Finset.range (2 * r + 3), (t ^ k) •
            (if 2 ≤ k ∧ k < 2 * r + 3 then (c (k - 2)).wedgeMul C else 0) := by
        simpa only [ContinuousAlternatingMap.wedgeMul_smul_left, smul_smul, Nat.add_assoc] using
          sum_range_shift_pad (2 * r + 1) 2 (by omega) t (fun k ↦ (c k).wedgeMul C)
      rw [h0, h1, h2]; simp only [c', smul_add, Finset.sum_add_distrib]; rfl
    · simp only [c']
      have h0 : ¬(0 ≤ 2 * (r + 1) ∧ 2 * (r + 1) < 2 * r + 1) := by omega
      have h1 : ¬(1 ≤ 2 * (r + 1) ∧ 2 * (r + 1) < 2 * r + 2) := by omega
      have h2 : 2 ≤ 2 * (r + 1) ∧ 2 * (r + 1) < 2 * r + 3 := by omega
      have hsub : 2 * (r + 1) - 2 = 2 * r := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h, zero_add, zero_add, hsub, hc_top, algWedgePow_succ]

private theorem hasDerivAt_wedgeMul {k l : ℕ} {φ : ℝ → E [⋀^Fin k]→L[ℝ] A}
    {ψ : ℝ → E [⋀^Fin l]→L[ℝ] A} {φ' : E [⋀^Fin k]→L[ℝ] A} {ψ' : E [⋀^Fin l]→L[ℝ] A}
    {t : ℝ} (hφ : HasDerivAt φ φ' t) (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun s ↦ (φ s).wedgeMul (ψ s)) (φ'.wedgeMul (ψ t) + (φ t).wedgeMul ψ') t := by
  let W := ContinuousAlternatingMap.pairedWedgeCLM (E := E) (k := k) (l := l)
    (ContinuousLinearMap.mul ℝ A)
  have hW (u : E [⋀^Fin k]→L[ℝ] A) (w : E [⋀^Fin l]→L[ℝ] A) : W u w = u.wedgeMul w := by
    rw [ContinuousAlternatingMap.wedgeMul_def]
    exact ContinuousAlternatingMap.pairedWedgeCLM_apply (ContinuousLinearMap.mul ℝ A) u w
  have h := (W.hasFDerivAt.comp_hasDerivAt t hφ).clm_apply hψ
  simp_rw [Function.comp_def, hW] at h
  exact h

private def algWedgePowDerivTerm (Ω₀ Ωdot : E [⋀^Fin 2]→L[ℝ] A) (r : ℕ) (j : Fin r) :
    E [⋀^Fin (2 * r)]→L[ℝ] A :=
  castAlt (by omega) (((algWedgePow Ω₀ j.1).wedgeMul Ωdot).wedgeMul
    (algWedgePow Ω₀ (r - 1 - j.1)))

private theorem algWedgePowDerivTerm_sum_step (Ω₀ Ωdot : E [⋀^Fin 2]→L[ℝ] A) (r : ℕ) :
    (∑ j : Fin r, algWedgePowDerivTerm Ω₀ Ωdot r j).wedgeMul Ω₀ +
        (algWedgePow Ω₀ r).wedgeMul Ωdot =
      ∑ j : Fin (r + 1), algWedgePowDerivTerm Ω₀ Ωdot (r + 1) j := by
  rw [Fin.sum_univ_castSucc, sum_wedgeMul]; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ContinuousAlternatingMap.ext fun u ↦ ?_
    have hj := j.isLt
    simp only [algWedgePowDerivTerm, Fin.val_castSucc, castAlt_wedgeMul_left, castAlt_apply]
    rw [ContinuousAlternatingMap.wedgeMul_assoc]
    have hr : (algWedgePow Ω₀ (r - 1 - j.1)).wedgeMul Ω₀ =
        castAlt (by omega) (algWedgePow Ω₀ (r + 1 - 1 - j.1)) :=
      ContinuousAlternatingMap.ext fun w ↦ by
        rw [castAlt_apply]
        exact algWedgePow_congr Ω₀ (show r - 1 - j.1 + 1 = r + 1 - 1 - j.1 by omega) w
    rw [hr, castAlt_wedgeMul_right]; rfl
  · refine ContinuousAlternatingMap.ext fun u ↦ ?_
    simp only [algWedgePowDerivTerm, Fin.val_last, castAlt_apply]
    have h0 : algWedgePow Ω₀ (r + 1 - 1 - r) = castAlt (by omega) (algWedgePow Ω₀ 0) :=
      ContinuousAlternatingMap.ext fun w ↦ by
        rw [castAlt_apply]
        exact algWedgePow_congr Ω₀ (show r + 1 - 1 - r = 0 by omega) w
    rw [h0, castAlt_wedgeMul_right]
    conv_rhs => rw [ContinuousAlternatingMap.wedgeMul_def,
      ContinuousAlternatingMap.pairedWedge_apply_zero_right]
    change ((algWedgePow Ω₀ r).wedgeMul Ωdot) u =
      ((algWedgePow Ω₀ r).wedgeMul Ωdot) (u ∘ Fin.cast (by omega)) * 1
    rw [mul_one]; rfl

private theorem hasDerivAt_algWedgePow {Ω : ℝ → E [⋀^Fin 2]→L[ℝ] A} {Ωdot : E [⋀^Fin 2]→L[ℝ] A}
    {t : ℝ} (hΩ : HasDerivAt Ω Ωdot t) (r : ℕ) :
    HasDerivAt (fun s ↦ algWedgePow (Ω s) r)
      (∑ j : Fin r, algWedgePowDerivTerm (Ω t) Ωdot r j) t := by
  induction r with
  | zero => rw [Finset.univ_eq_empty, Finset.sum_empty]; exact hasDerivAt_const t _
  | succ r ih =>
    have hprod := hasDerivAt_wedgeMul ih hΩ
    rw [algWedgePowDerivTerm_sum_step] at hprod
    exact hprod

private theorem hasDerivAt_tr_algWedgePow_quad (tr : A →L[ℝ] ℝ)
    (htr : ∀ a b : A, tr (a * b) = tr (b * a)) (Ω₀ B C : E [⋀^Fin 2]→L[ℝ] A)
    (m : ℕ) (t : ℝ) (v : Fin (2 * (m + 1)) → E) :
    let Ω : ℝ → E [⋀^Fin 2]→L[ℝ] A := fun s ↦ Ω₀ + s • B + (s ^ 2) • C
    let Ωdot : E [⋀^Fin 2]→L[ℝ] A := B + (2 * t) • C
    HasDerivAt (fun s ↦ tr (algWedgePow (Ω s) (m + 1) v))
      ((m + 1 : ℝ) * tr ((algWedgePow (Ω t) m).wedgeMul Ωdot v)) t := by
  intro Ω Ωdot
  have hΩ_deriv : HasDerivAt Ω Ωdot t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Ω₀ + s • B) B t := by
      have h := ((hasDerivAt_id t).smul_const B).const_add Ω₀
      rwa [one_smul] at h
    have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2) • C) ((2 * t) • C) t := by
      have h := (hasDerivAt_pow 2 t).smul_const C
      simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] using h
    exact h1.add h2
  have hpow := hasDerivAt_algWedgePow hΩ_deriv (m + 1)
  let evalL : (E [⋀^Fin (2 * (m + 1))]→L[ℝ] A) →L[ℝ] ℝ :=
    tr.comp (ContinuousAlternatingMap.apply ℝ E A v)
  have hval : evalL (∑ j : Fin (m + 1), algWedgePowDerivTerm (Ω t) Ωdot (m + 1) j) =
      (m + 1 : ℝ) * tr ((algWedgePow (Ω t) m).wedgeMul Ωdot v) := by
    rw [map_sum]
    have hterm (j : Fin (m + 1)) :
        evalL (algWedgePowDerivTerm (Ω t) Ωdot (m + 1) j) =
          tr ((algWedgePow (Ω t) m).wedgeMul Ωdot v) := by
      have hj := j.isLt
      simp only [evalL, ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply,
        algWedgePowDerivTerm, castAlt_apply]
      rw [tr_algWedgePow_shift tr htr]
      have hl : algWedgePow (Ω t) (j.1 + (m + 1 - 1 - j.1)) =
          castAlt (by omega) (algWedgePow (Ω t) m) :=
        ContinuousAlternatingMap.ext fun w ↦ by
          rw [castAlt_apply]
          exact algWedgePow_congr (Ω t) (show j.1 + (m + 1 - 1 - j.1) = m by omega) w
      rw [hl, castAlt_wedgeMul_left]; rfl
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
  have hcomp : HasDerivAt (fun s ↦ evalL (algWedgePow (Ω s) (m + 1)))
      (evalL (∑ j : Fin (m + 1), algWedgePowDerivTerm (Ω t) Ωdot (m + 1) j)) t :=
    evalL.hasFDerivAt.comp_hasDerivAt t hpow
  rw [hval] at hcomp
  exact hcomp

/-- **Exact Lagrange quadrature for quadratic curvature paths**: for
`Ω(t) = Ω₀ + t • B + t² • (α₀ ∧ α₀)` and `Ω̇(t) = B + 2t • (α₀ ∧ α₀)`, the endpoint difference
`tr(Ω(1)^(m+1)) - tr(Ω(0)^(m+1))` equals the Lagrange quadrature sum of
`(m + 1) tr(Ω(i)^m ∧ Ω̇(i))` over `i = 0, ..., 2m`. -/
theorem tr_algWedgePow_sub_eq_sum_lagrangeWeight (tr : A →L[ℝ] ℝ)
    (htr : ∀ a b : A, tr (a * b) = tr (b * a)) (Ω₀ B : E [⋀^Fin 2]→L[ℝ] A)
    (α₀ : E [⋀^Fin 1]→L[ℝ] A) (m : ℕ) (v : Fin (2 * (m + 1)) → E) :
    let C := α₀.wedgeMul α₀
    let Ω : ℝ → E [⋀^Fin 2]→L[ℝ] A := fun t ↦ Ω₀ + t • B + (t ^ 2) • C
    let Ωdot : ℝ → E [⋀^Fin 2]→L[ℝ] A := fun t ↦ B + (2 * t) • C
    tr (algWedgePow (Ω 1) (m + 1) v) - tr (algWedgePow (Ω 0) (m + 1) v) =
      ∑ i : Fin (2 * m + 1), lagrangeWeight (2 * m) i *
        ((m + 1 : ℝ) * tr ((algWedgePow (Ω (i : ℝ)) m).wedgeMul (Ωdot (i : ℝ)) v)) := by
  classical
  intro C Ω Ωdot
  obtain ⟨c, hc_eval, hc_top⟩ := exists_poly_algWedgePow_quad Ω₀ B C (m + 1)
  let P : ℝ[X] := ∑ k ∈ Finset.range (2 * (m + 1) + 1),
    Polynomial.C (tr (c k v)) * Polynomial.X ^ k
  have hdeg : P.natDegree ≤ 2 * (m + 1) := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hlt := Finset.mem_range.mp hk
    have h1 : (Polynomial.C (tr (c k v)) * Polynomial.X ^ k).natDegree ≤ k :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    omega
  have hPeval (t : ℝ) : P.eval t = tr (algWedgePow (Ω t) (m + 1) v) := by
    rw [hc_eval t, ContinuousAlternatingMap.sum_apply, map_sum]
    have h1 : P.eval t = ∑ k ∈ Finset.range (2 * (m + 1) + 1), tr (c k v) * t ^ k := by
      change Polynomial.evalRingHom t P = _; simp [P]
    rw [h1]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [ContinuousAlternatingMap.smul_apply, map_smul, smul_eq_mul, mul_comm]
  have htop0 : P.coeff (2 * (m + 1)) = 0 := by
    have hcoeff : P.coeff (2 * (m + 1)) = tr (c (2 * (m + 1)) v) := by
      change Polynomial.lcoeff ℝ (2 * (m + 1)) P = _
      simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single (2 * (m + 1))]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hcoeff, hc_top]
    exact tr_algWedgePow_wedgeMul_self_eq_zero tr htr α₀ (by omega) v
  have hddeg : (Polynomial.derivative P).natDegree ≤ 2 * m := by
    have hlt : P.natDegree ≤ 2 * m + 1 := by
      by_cases h0 : P = 0
      · simp [h0]
      · have hne : P.natDegree ≠ 2 * (m + 1) := fun heq ↦ by
          have hlc := Polynomial.leadingCoeff_ne_zero.mpr h0
          rw [Polynomial.leadingCoeff, heq] at hlc; exact hlc htop0
        omega
    have := Polynomial.natDegree_derivative_le P; omega
  have hderiv_eval (t : ℝ) : (Polynomial.derivative P).eval t =
      (m + 1 : ℝ) * tr ((algWedgePow (Ω t) m).wedgeMul (Ωdot t) v) :=
    (P.hasDerivAt t).unique (by
      rw [show (fun s : ℝ ↦ P.eval s) = fun s ↦ tr (algWedgePow (Ω s) (m + 1) v) from
        funext hPeval]
      exact hasDerivAt_tr_algWedgePow_quad tr htr Ω₀ B C m t v)
  rw [← hPeval 1, ← hPeval 0, ← polyInt01_derivative P, polyInt01_eq_sum_lagrangeWeight hddeg]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hderiv_eval (i : ℝ)]

end LocalCartanAlgebra

end ChernWeil
