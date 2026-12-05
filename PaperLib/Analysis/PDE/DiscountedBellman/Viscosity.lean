/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ScalarLagrangian
public import PaperLib.Analysis.PDE.DiscountedBellman.Control

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stationary and Evolutive Discounted Bellman Viscosity Solutions

Crandall–Lions viscosity solution theory for the 1D discounted stationary Hamilton–Jacobi–Bellman
equation $\lambda V(s) + c V'(s) - H(V'(s)) = \Theta(s)$ on $\mathbb{R}$, its evolutive
counterpart $\lambda u(t, x) - \partial_t u(t, x) - H(\partial_x u(t, x)) = \theta(t, x)$ on
$(0, \infty) \times \mathbb{R}$, and finite-horizon restrictions on $(0, T) \times \mathbb{R}$.

## Main declarations

* **Stationary predicates & duality**: `IsBellmanViscositySubsol`, `IsBellmanViscositySupersol`,
  `IsBellmanViscositySol`, `isBellmanViscositySubsol_def`, `isBellmanViscositySubsol_iff`,
  `isBellmanViscositySupersol_def`, `isBellmanViscositySupersol_iff`, `isBellmanViscositySol_def`,
  `isBellmanViscositySol_iff`, `isBellmanViscositySupersol_iff_subsol_neg`,
  `isBellmanViscositySubsol_congr`, `isBellmanViscositySupersol_congr`,
  `isBellmanViscositySol_congr`.
* **Classical & affine bridges**: `le_of_isBellmanViscositySubsol_hasDerivAt`,
  `ge_of_isBellmanViscositySupersol_hasDerivAt`, `eq_of_isBellmanViscositySol_hasDerivAt`,
  `eq_of_isBellmanViscositySol_differentiableAt`, `isBellmanViscositySubsol_of_classical`,
  `isBellmanViscositySupersol_of_classical`, `isBellmanViscositySol_of_classical`,
  `isBellmanViscositySol_affine`, `isBellmanViscositySol_const`.
* **Value function bounds & Lipschitz regularity**: `le_similarityValueFun_of_const_self`,
  `similarityValueFun_le_div_of_ge`, `lipschitzWith_similarityValueFun`,
  `abs_deriv_le_div_of_lipschitz_similarityValueFun`.
* **Value function as stationary viscosity solution**:
  `isBellmanViscositySupersol_similarityValueFun_at`,
  `isBellmanViscositySupersol_similarityValueFun`,
  `isBellmanViscositySubsol_similarityValueFun_at`,
  `isBellmanViscositySubsol_similarityValueFun`,
  `isBellmanViscositySol_similarityValueFun`,
  `isBellmanViscositySol_similarityValueFun_of_lipschitz`.
* **Unconditional differentiability at optimal equilibrium points**:
  `hasDerivAt_similarityValueFun_of_isOptimal_const_self`,
  `deriv_similarityValueFun_of_isOptimal_const_self`.
* **Evolutive & finite-horizon predicates**: `IsEvolutiveBellmanViscositySubsol`,
  `IsEvolutiveBellmanViscositySupersol`, `IsEvolutiveBellmanViscositySol`,
  `IsFiniteHorizonBellmanSubsol`, `IsFiniteHorizonBellmanSupersol`, `IsFiniteHorizonBellmanSol`,
  `isEvolutiveBellmanViscositySupersol_iff_subsol_neg`,
  `IsEvolutiveBellmanViscositySubsol.toFiniteHorizon`,
  `IsEvolutiveBellmanViscositySupersol.toFiniteHorizon`,
  `IsEvolutiveBellmanViscositySol.toFiniteHorizon`,
  `isEvolutiveBellmanViscositySol_congr`,
  `eq_of_isEvolutiveBellmanViscositySol_differentiableAt`,
  `isEvolutiveBellmanViscositySol_affine`.
* **Moving-frame traveling-wave equivalence**:
  `isEvolutiveBellmanViscositySubsol_travelingWave_iff`,
  `isEvolutiveBellmanViscositySupersol_travelingWave_iff`,
  `isEvolutiveBellmanViscositySol_travelingWave_iff`,
  `isEvolutiveBellmanViscositySol_discountedValueFun_travelingWave`.
* **Concrete positive & negative witnesses**: `isBellmanViscositySol_const_inv_half_sq`,
  `not_isBellmanViscositySupersol_zero_const_one`, `not_isBellmanViscositySubsol_two_div_const_one`,
  `exists_isBellmanViscositySubsol_and_not`, `exists_isBellmanViscositySupersol_and_not`,
  `exists_isBellmanViscositySol_and_not`, `isEvolutiveBellmanViscositySol_const_inv_half_sq`,
  `exists_isEvolutiveBellmanViscositySol_and_not`, `exists_isFiniteHorizonBellmanSol_and_not`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.PDE

/-! ### Stationary Bellman viscosity solutions -/

section StationaryDefs

/-- Crandall–Lions viscosity subsolution of `λ V + c V' - H(V') = Θ` on `ℝ`. -/
def IsBellmanViscositySubsol (lam c : ℝ) (H Θ V : ℝ → ℝ) : Prop :=
  Continuous V ∧ ∀ (s₀ : ℝ) (φ : ℝ → ℝ), DifferentiableAt ℝ φ s₀ →
    IsLocalMax (fun s ↦ V s - φ s) s₀ → lam * V s₀ + c * deriv φ s₀ - H (deriv φ s₀) ≤ Θ s₀

theorem isBellmanViscositySubsol_def (lam c : ℝ) (H Θ V : ℝ → ℝ) :
    IsBellmanViscositySubsol lam c H Θ V = (Continuous V ∧ ∀ (s₀ : ℝ) (φ : ℝ → ℝ),
      DifferentiableAt ℝ φ s₀ → IsLocalMax (fun s ↦ V s - φ s) s₀ →
        lam * V s₀ + c * deriv φ s₀ - H (deriv φ s₀) ≤ Θ s₀) := rfl

@[simp, grind =]
theorem isBellmanViscositySubsol_iff {lam c : ℝ} {H Θ V : ℝ → ℝ} :
    IsBellmanViscositySubsol lam c H Θ V ↔ Continuous V ∧ ∀ (s₀ : ℝ) (φ : ℝ → ℝ),
      DifferentiableAt ℝ φ s₀ → IsLocalMax (fun s ↦ V s - φ s) s₀ →
        lam * V s₀ + c * deriv φ s₀ - H (deriv φ s₀) ≤ Θ s₀ := Iff.rfl

/-- Crandall–Lions viscosity supersolution of `λ V + c V' - H(V') = Θ` on `ℝ`. -/
def IsBellmanViscositySupersol (lam c : ℝ) (H Θ V : ℝ → ℝ) : Prop :=
  Continuous V ∧ ∀ (s₀ : ℝ) (φ : ℝ → ℝ), DifferentiableAt ℝ φ s₀ →
    IsLocalMin (fun s ↦ V s - φ s) s₀ → Θ s₀ ≤ lam * V s₀ + c * deriv φ s₀ - H (deriv φ s₀)

theorem isBellmanViscositySupersol_def (lam c : ℝ) (H Θ V : ℝ → ℝ) :
    IsBellmanViscositySupersol lam c H Θ V = (Continuous V ∧ ∀ (s₀ : ℝ) (φ : ℝ → ℝ),
      DifferentiableAt ℝ φ s₀ → IsLocalMin (fun s ↦ V s - φ s) s₀ →
        Θ s₀ ≤ lam * V s₀ + c * deriv φ s₀ - H (deriv φ s₀)) := rfl

@[simp, grind =]
theorem isBellmanViscositySupersol_iff {lam c : ℝ} {H Θ V : ℝ → ℝ} :
    IsBellmanViscositySupersol lam c H Θ V ↔ Continuous V ∧ ∀ (s₀ : ℝ) (φ : ℝ → ℝ),
      DifferentiableAt ℝ φ s₀ → IsLocalMin (fun s ↦ V s - φ s) s₀ →
        Θ s₀ ≤ lam * V s₀ + c * deriv φ s₀ - H (deriv φ s₀) := Iff.rfl

/-- Crandall–Lions viscosity solution of `λ V + c V' - H(V') = Θ` on `ℝ`. -/
def IsBellmanViscositySol (lam c : ℝ) (H Θ V : ℝ → ℝ) : Prop :=
  IsBellmanViscositySubsol lam c H Θ V ∧ IsBellmanViscositySupersol lam c H Θ V

theorem isBellmanViscositySol_def (lam c : ℝ) (H Θ V : ℝ → ℝ) :
    IsBellmanViscositySol lam c H Θ V =
      (IsBellmanViscositySubsol lam c H Θ V ∧ IsBellmanViscositySupersol lam c H Θ V) := rfl

@[simp, grind =]
theorem isBellmanViscositySol_iff {lam c : ℝ} {H Θ V : ℝ → ℝ} :
    IsBellmanViscositySol lam c H Θ V ↔
      IsBellmanViscositySubsol lam c H Θ V ∧ IsBellmanViscositySupersol lam c H Θ V := Iff.rfl

namespace IsBellmanViscositySubsol
variable {lam c : ℝ} {H Θ V : ℝ → ℝ}
theorem continuous (h : IsBellmanViscositySubsol lam c H Θ V) : Continuous V := h.1

theorem le_at (h : IsBellmanViscositySubsol lam c H Θ V) {s₀ : ℝ} {φ : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ s₀) (hmax : IsLocalMax (fun s ↦ V s - φ s) s₀) :
    lam * V s₀ + c * deriv φ s₀ - H (deriv φ s₀) ≤ Θ s₀ := h.2 s₀ φ hφ hmax
end IsBellmanViscositySubsol

namespace IsBellmanViscositySupersol
variable {lam c : ℝ} {H Θ V : ℝ → ℝ}
theorem continuous (h : IsBellmanViscositySupersol lam c H Θ V) : Continuous V := h.1

theorem ge_at (h : IsBellmanViscositySupersol lam c H Θ V) {s₀ : ℝ} {φ : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ s₀) (hmin : IsLocalMin (fun s ↦ V s - φ s) s₀) :
    Θ s₀ ≤ lam * V s₀ + c * deriv φ s₀ - H (deriv φ s₀) := h.2 s₀ φ hφ hmin
end IsBellmanViscositySupersol

namespace IsBellmanViscositySol
variable {lam c : ℝ} {H Θ V : ℝ → ℝ}
theorem subsol (h : IsBellmanViscositySol lam c H Θ V) :
    IsBellmanViscositySubsol lam c H Θ V := h.1

theorem supersol (h : IsBellmanViscositySol lam c H Θ V) :
    IsBellmanViscositySupersol lam c H Θ V := h.2

theorem continuous (h : IsBellmanViscositySol lam c H Θ V) : Continuous V := h.1.1
end IsBellmanViscositySol

/-- Negation duality between stationary viscosity supersolutions and subsolutions: `V` is a
supersolution for `(H, Θ)` iff `-V` is a subsolution for `(fun p ↦ -H (-p), -Θ)`. -/
theorem isBellmanViscositySupersol_iff_subsol_neg {lam c : ℝ} {H Θ V : ℝ → ℝ} :
    IsBellmanViscositySupersol lam c H Θ V ↔
      IsBellmanViscositySubsol lam c (fun p ↦ -H (-p)) (fun s ↦ -Θ s) (fun s ↦ -V s) := by
  rw [isBellmanViscositySupersol_iff, isBellmanViscositySubsol_iff]
  refine ⟨fun ⟨hV, hge⟩ ↦ ⟨hV.neg, fun s₀ φ hφ hmax ↦ ?_⟩,
    fun ⟨hV, hle⟩ ↦ ⟨by convert hV.neg using 1; ext s; simp, fun s₀ φ hφ hmin ↦ ?_⟩⟩
  · have hmin : IsLocalMin (fun s ↦ V s - (-φ s)) s₀ := by
      have := hmax.neg
      filter_upwards [this] with s hs; linarith
    have hd : deriv (fun s ↦ -φ s) s₀ = -deriv φ s₀ := hφ.hasDerivAt.neg.deriv
    have h := hge s₀ (fun s ↦ -φ s) hφ.neg hmin
    rw [hd] at h; linarith
  · have hmax : IsLocalMax (fun s ↦ -V s - (-φ s)) s₀ := by
      have := hmin.neg
      filter_upwards [this] with s hs; linarith
    have hd : deriv (fun s ↦ -φ s) s₀ = -deriv φ s₀ := hφ.hasDerivAt.neg.deriv
    have h := hle s₀ (fun s ↦ -φ s) hφ.neg hmax
    rw [hd, neg_neg] at h; linarith

theorem isBellmanViscositySubsol_congr {lam c : ℝ} {H₁ H₂ Θ₁ Θ₂ V₁ V₂ : ℝ → ℝ}
    (hH : ∀ p, H₁ p = H₂ p) (hΘ : ∀ s, Θ₁ s = Θ₂ s) (hV : ∀ s, V₁ s = V₂ s) :
    IsBellmanViscositySubsol lam c H₁ Θ₁ V₁ ↔ IsBellmanViscositySubsol lam c H₂ Θ₂ V₂ := by
  rw [funext hH, funext hΘ, funext hV]

theorem isBellmanViscositySupersol_congr {lam c : ℝ} {H₁ H₂ Θ₁ Θ₂ V₁ V₂ : ℝ → ℝ}
    (hH : ∀ p, H₁ p = H₂ p) (hΘ : ∀ s, Θ₁ s = Θ₂ s) (hV : ∀ s, V₁ s = V₂ s) :
    IsBellmanViscositySupersol lam c H₁ Θ₁ V₁ ↔ IsBellmanViscositySupersol lam c H₂ Θ₂ V₂ := by
  rw [funext hH, funext hΘ, funext hV]

theorem isBellmanViscositySol_congr {lam c : ℝ} {H₁ H₂ Θ₁ Θ₂ V₁ V₂ : ℝ → ℝ}
    (hH : ∀ p, H₁ p = H₂ p) (hΘ : ∀ s, Θ₁ s = Θ₂ s) (hV : ∀ s, V₁ s = V₂ s) :
    IsBellmanViscositySol lam c H₁ Θ₁ V₁ ↔ IsBellmanViscositySol lam c H₂ Θ₂ V₂ := by
  rw [funext hH, funext hΘ, funext hV]

end StationaryDefs

/-! ### Classical and affine bridges for stationary Bellman viscosity solutions -/

section StationaryBridges

/-- Pointwise stationary HJB subsolution inequality at a point of differentiability. -/
theorem le_of_isBellmanViscositySubsol_hasDerivAt {lam c s₀ p : ℝ} {H Θ V : ℝ → ℝ}
    (hsub : IsBellmanViscositySubsol lam c H Θ V) (hd : HasDerivAt V p s₀) :
    lam * V s₀ + c * p - H p ≤ Θ s₀ := by
  have hmax : IsLocalMax (fun s ↦ V s - V s) s₀ := by simp only [sub_self]; exact isLocalMax_const
  simpa only [hd.deriv] using hsub.le_at hd.differentiableAt hmax

/-- Pointwise stationary HJB supersolution inequality at a point of differentiability. -/
theorem ge_of_isBellmanViscositySupersol_hasDerivAt {lam c s₀ p : ℝ} {H Θ V : ℝ → ℝ}
    (hsup : IsBellmanViscositySupersol lam c H Θ V) (hd : HasDerivAt V p s₀) :
    Θ s₀ ≤ lam * V s₀ + c * p - H p := by
  have hmin : IsLocalMin (fun s ↦ V s - V s) s₀ := by simp only [sub_self]; exact isLocalMin_const
  simpa only [hd.deriv] using hsup.ge_at hd.differentiableAt hmin

/-- Pointwise stationary HJB equation at a point where a viscosity solution is differentiable. -/
theorem eq_of_isBellmanViscositySol_hasDerivAt {lam c s₀ p : ℝ} {H Θ V : ℝ → ℝ}
    (hsol : IsBellmanViscositySol lam c H Θ V) (hd : HasDerivAt V p s₀) :
    lam * V s₀ + c * p - H p = Θ s₀ :=
  le_antisymm (le_of_isBellmanViscositySubsol_hasDerivAt hsol.subsol hd)
    (ge_of_isBellmanViscositySupersol_hasDerivAt hsol.supersol hd)

/-- Differentiable-at variant of `eq_of_isBellmanViscositySol_hasDerivAt`. -/
theorem eq_of_isBellmanViscositySol_differentiableAt {lam c s₀ : ℝ} {H Θ V : ℝ → ℝ}
    (hsol : IsBellmanViscositySol lam c H Θ V) (hd : DifferentiableAt ℝ V s₀) :
    lam * V s₀ + c * deriv V s₀ - H (deriv V s₀) = Θ s₀ :=
  eq_of_isBellmanViscositySol_hasDerivAt hsol hd.hasDerivAt

/-- A globally differentiable classical subsolution is a stationary Bellman viscosity
subsolution. -/
theorem isBellmanViscositySubsol_of_classical {lam c : ℝ} {H Θ V : ℝ → ℝ}
    (hV : Differentiable ℝ V)
    (hle : ∀ s : ℝ, lam * V s + c * deriv V s - H (deriv V s) ≤ Θ s) :
    IsBellmanViscositySubsol lam c H Θ V := by
  refine ⟨hV.continuous, fun s₀ φ hφ hmax ↦ ?_⟩
  have hzero : deriv (fun s ↦ V s - φ s) s₀ = 0 := hmax.deriv_eq_zero
  have hd_sub : HasDerivAt (fun s ↦ V s - φ s) (deriv V s₀ - deriv φ s₀) s₀ :=
    (hV s₀).hasDerivAt.sub hφ.hasDerivAt
  have heq : deriv φ s₀ = deriv V s₀ := by linarith [hd_sub.deriv]
  rw [heq]; exact hle s₀

/-- A globally differentiable classical supersolution is a stationary Bellman viscosity
supersolution. -/
theorem isBellmanViscositySupersol_of_classical {lam c : ℝ} {H Θ V : ℝ → ℝ}
    (hV : Differentiable ℝ V)
    (hge : ∀ s : ℝ, Θ s ≤ lam * V s + c * deriv V s - H (deriv V s)) :
    IsBellmanViscositySupersol lam c H Θ V := by
  rw [isBellmanViscositySupersol_iff_subsol_neg]
  refine isBellmanViscositySubsol_of_classical hV.neg fun s ↦ ?_
  have hd : deriv (fun x ↦ -V x) s = -deriv V s := (hV s).hasDerivAt.neg.deriv
  rw [hd, neg_neg]; linarith [hge s]

/-- A globally differentiable classical solution is a stationary Bellman viscosity solution. -/
theorem isBellmanViscositySol_of_classical {lam c : ℝ} {H Θ V : ℝ → ℝ}
    (hV : Differentiable ℝ V)
    (heq : ∀ s : ℝ, lam * V s + c * deriv V s - H (deriv V s) = Θ s) :
    IsBellmanViscositySol lam c H Θ V :=
  ⟨isBellmanViscositySubsol_of_classical hV fun s ↦ (heq s).le,
    isBellmanViscositySupersol_of_classical hV fun s ↦ (heq s).ge⟩

/-- Affine functions `V(s) = p * s + q` solve `λ V + c V' - H(V') = Θ` for the matching affine
potential `Θ(s) = lam * (p * s + q) + c * p - H p`. -/
theorem isBellmanViscositySol_affine (lam c p q : ℝ) (H : ℝ → ℝ) :
    IsBellmanViscositySol lam c H (fun s ↦ lam * (p * s + q) + c * p - H p)
      (fun s ↦ p * s + q) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ p * x + q) p s := fun s ↦ by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul p).add_const q
  exact isBellmanViscositySol_of_classical (fun s ↦ (hd s).differentiableAt) fun s ↦ by
    rw [(hd s).deriv]

/-- Constant functions `V(s) = q` solve `λ V + c V' - H(V') = Θ` for `Θ ≡ lam * q - H 0`. -/
theorem isBellmanViscositySol_const (lam c q : ℝ) (H : ℝ → ℝ) :
    IsBellmanViscositySol lam c H (Function.const ℝ (lam * q - H 0)) (Function.const ℝ q) :=
  (isBellmanViscositySol_congr (fun _ ↦ rfl)
    (fun _ ↦ by simp only [zero_mul, zero_add, mul_zero, add_zero, Function.const_apply])
    (fun _ ↦ by simp only [zero_mul, zero_add, Function.const_apply])).1
    (isBellmanViscositySol_affine lam c 0 q H)

end StationaryBridges

/-! ### Value function bounds and a priori Lipschitz regularity -/

section ValueFunctionBounds

/-- Lower bound on `similarityValueFun` from the constant equilibrium control `α ≡ c`. -/
theorem le_similarityValueFun_of_const_self {lam M C_L : ℝ} (hlam : 0 < lam) {L Θ : ℝ → ℝ}
    (hL : Continuous L) (hL_ge : ∀ a : ℝ, C_L ≤ L a)
    (hΘ : Continuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (c s₀ : ℝ) :
    (Θ s₀ - L c) / lam ≤ similarityValueFun lam c s₀ L Θ := by
  have hb := bddAbove_similarityPayoffSet_of_ge hlam hL hL_ge hΘ hΘ_bdd c s₀
  rw [← similarityPayoff_const_self hlam c s₀ L Θ]
  exact le_similarityValueFun hb (isAdmissibleControl_const c)

/-- Uniform upper bound `similarityValueFun lam c s₀ L Θ ≤ (M - C_L) / lam`. -/
theorem similarityValueFun_le_div_of_ge {lam M C_L : ℝ} (hlam : 0 < lam) {L Θ : ℝ → ℝ}
    (hL : Continuous L) (hL_ge : ∀ a : ℝ, C_L ≤ L a)
    (hΘ : Continuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (c s₀ : ℝ) :
    similarityValueFun lam c s₀ L Θ ≤ (M - C_L) / lam := by
  have hb := bddAbove_similarityPayoffSet_of_ge hlam hL hL_ge hΘ hΘ_bdd c s₀
  refine (similarityValueFun_le_iff hb).2 fun α hα ↦ ?_
  rw [similarityPayoff_apply]
  calc _ ≤ ∫ t in Ioi (0 : ℝ), (M - C_L) * Real.exp (-lam * t) :=
        setIntegral_mono (integrableOn_similarityPayoff_of_bounded hlam hL hΘ hΘ_bdd hα c s₀)
          ((integrableOn_exp_neg_mul_Ioi hlam 0).const_mul (M - C_L)) fun t ↦ by
            nlinarith [(abs_le.1 (hΘ_bdd (similarityTrajectory c s₀ α t))).2,
              hL_ge (α t), Real.exp_pos (-lam * t)]
    _ = (M - C_L) / lam := by rw [integral_const_mul, integral_exp_neg_mul_Ioi hlam]; ring

private lemma uniformContinuous_of_abs_sub_le {K : ℝ} {Θ : ℝ → ℝ}
    (hΘ_lip : ∀ x y : ℝ, |Θ x - Θ y| ≤ K * |x - y|) : UniformContinuous Θ := by
  have hK0 : 0 ≤ K := by
    have h := hΘ_lip 1 0; simp only [sub_zero, abs_one, mul_one] at h
    linarith [abs_nonneg (Θ 1 - Θ 0)]
  exact Metric.uniformContinuous_iff.2 fun ε hε ↦
    ⟨ε / (K + 1), by positivity, fun {x y} hxy ↦ by
      rw [Real.dist_eq] at hxy ⊢; refine (hΘ_lip x y).trans_lt ?_
      have hmul : K * |x - y| < (K + 1) * (ε / (K + 1)) := by nlinarith [abs_nonneg (x - y)]
      rwa [mul_div_cancel₀ ε (by linarith)] at hmul⟩

/-- Global `LipschitzWith` regularity of `similarityValueFun` under a `K`-Lipschitz bounded
potential `Θ` and lower-bounded continuous `L`. -/
theorem lipschitzWith_similarityValueFun {lam K M C_L : ℝ} (hlam : 0 < lam) {L Θ : ℝ → ℝ}
    (hL : Continuous L) (hL_ge : ∀ a : ℝ, C_L ≤ L a)
    (hΘ_lip : ∀ x y : ℝ, |Θ x - Θ y| ≤ K * |x - y|) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (c : ℝ) :
    LipschitzWith (Real.toNNReal (K / lam))
      (fun s₀ : ℝ ↦ similarityValueFun lam c s₀ L Θ) := by
  have hK0 : 0 ≤ K := by
    have h := hΘ_lip 1 0; simp only [sub_zero, abs_one, mul_one] at h
    linarith [abs_nonneg (Θ 1 - Θ 0)]
  have hΘ_cont := (uniformContinuous_of_abs_sub_le hΘ_lip).continuous
  have hkl : 0 ≤ K / lam := div_nonneg hK0 hlam.le
  intro s₁ s₂
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ hkl, ← ENNReal.ofReal_mul hkl]
  exact ENNReal.ofReal_le_ofReal (abs_similarityValueFun_sub_le_of_lipschitz hlam hL hΘ_lip c
    s₁ s₂ (bddAbove_similarityPayoffSet_of_ge hlam hL hL_ge hΘ_cont hΘ_bdd c s₁)
    (bddAbove_similarityPayoffSet_of_ge hlam hL hL_ge hΘ_cont hΘ_bdd c s₂))

/-- A priori derivative bound (Bernstein estimate): at any point where `similarityValueFun` has
derivative `p`, `|p| ≤ K / lam` whenever `Θ` is `K`-Lipschitz and bounded. -/
theorem abs_deriv_le_div_of_lipschitz_similarityValueFun {lam K M C_L s₀ p : ℝ} (hlam : 0 < lam)
    {L Θ : ℝ → ℝ} (hL : Continuous L) (hL_ge : ∀ a : ℝ, C_L ≤ L a)
    (hΘ_lip : ∀ x y : ℝ, |Θ x - Θ y| ≤ K * |x - y|) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (c : ℝ)
    (hd : HasDerivAt (fun s : ℝ ↦ similarityValueFun lam c s L Θ) p s₀) :
    |p| ≤ K / lam := by
  have hΘ_cont := (uniformContinuous_of_abs_sub_le hΘ_lip).continuous
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.1 hd).abs ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  have hbd := abs_similarityValueFun_sub_le_of_lipschitz hlam hL hΘ_lip c (s₀ + t) s₀
    (bddAbove_similarityPayoffSet_of_ge hlam hL hL_ge hΘ_cont hΘ_bdd c (s₀ + t))
    (bddAbove_similarityPayoffSet_of_ge hlam hL hL_ge hΘ_cont hΘ_bdd c s₀)
  rw [add_sub_cancel_left] at hbd
  rw [smul_eq_mul, abs_mul, abs_inv]
  calc |t|⁻¹ * |similarityValueFun lam c (s₀ + t) L Θ - similarityValueFun lam c s₀ L Θ|
      ≤ |t|⁻¹ * ((K / lam) * |t|) := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = K / lam := by field_simp [abs_pos.2 ht]

end ValueFunctionBounds

/-! ### Value function as a stationary Bellman viscosity solution -/

section ValueFunctionViscosity

/-- Pointwise viscosity supersolution inequality for `similarityValueFun` under mere continuity and
boundedness of `Θ` and continuity + lower bound of `L` (no convexity or superlinearity needed). -/
theorem isBellmanViscositySupersol_similarityValueFun_at {lam M C_L s₀ : ℝ} (hlam : 0 < lam)
    {L Θ φ : ℝ → ℝ} (hL : Continuous L) (hL_ge : ∀ a : ℝ, C_L ≤ L a)
    (hΘ : Continuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (c : ℝ)
    (hφ : DifferentiableAt ℝ φ s₀)
    (hmin : IsLocalMin (fun s ↦ similarityValueFun lam c s L Θ - φ s) s₀) :
    Θ s₀ ≤ lam * similarityValueFun lam c s₀ L Θ + c * deriv φ s₀ -
      TauCeti.scalarLegendre L (deriv φ s₀) := by
  let V : ℝ → ℝ := fun s ↦ similarityValueFun lam c s L Θ
  suffices hsup : ∀ a : ℝ, deriv φ s₀ * a - L a ≤ lam * V s₀ + c * deriv φ s₀ - Θ s₀ by
    have hle : TauCeti.scalarLegendre L (deriv φ s₀) ≤ lam * V s₀ + c * deriv φ s₀ - Θ s₀ := by
      rw [TauCeti.scalarLegendre_apply]
      exact csSup_le (range_nonempty _) fun _ ⟨a, ha⟩ ↦ ha ▸ hsup a
    linarith
  intro a
  set v : ℝ := a - c
  let g : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * (Θ (s₀ + v * t) - L a)
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((hΘ.comp (continuous_const.add (continuous_const.mul continuous_id))).sub continuous_const)
  have hsub_compl : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ hx ↦ ne_of_gt hx
  have hI_deriv : HasDerivAt (fun h : ℝ ↦ ∫ t in (0 : ℝ)..h, g t) (Θ s₀ - L a) 0 := by
    simpa only [g, mul_zero, Real.exp_zero, one_mul, add_zero] using
      intervalIntegral.integral_hasDerivAt_right (f := g) (a := (0 : ℝ)) (b := (0 : ℝ))
        (hg_cont.intervalIntegrable 0 0) (hg_cont.stronglyMeasurableAtFilter _ _)
        hg_cont.continuousAt
  have hI_tend : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ t in (0 : ℝ)..h, g t)
      (𝓝[>] (0 : ℝ)) (𝓝 (Θ s₀ - L a)) := by
    simpa only [zero_add, intervalIntegral.integral_same, sub_zero, smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.1 hI_deriv).mono_left (nhdsWithin_mono (0 : ℝ) hsub_compl)
  have hφ_comp : HasDerivAt (fun h : ℝ ↦ φ (s₀ + v * h)) (deriv φ s₀ * v) 0 := by
    have hlin : HasDerivAt (fun h : ℝ ↦ s₀ + v * h) v 0 := by
      simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul v).const_add s₀
    exact (show HasDerivAt φ (deriv φ s₀) (s₀ + v * 0) by
      simpa only [mul_zero, add_zero] using hφ.hasDerivAt).comp (0 : ℝ) hlin
  have hφ_tend : Tendsto (fun h : ℝ ↦ h⁻¹ * (φ (s₀ + v * h) - φ s₀))
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv φ s₀ * v)) := by
    simpa only [zero_add, mul_zero, add_zero, smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.1 hφ_comp).mono_left (nhdsWithin_mono (0 : ℝ) hsub_compl)
  have hexp_deriv : HasDerivAt (fun h : ℝ ↦ Real.exp (-lam * h)) (-lam) 0 := by
    simpa only [mul_zero, Real.exp_zero, one_mul] using
      (show HasDerivAt (fun h : ℝ ↦ -lam * h) (-lam) 0 by
        simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul (-lam)).exp
  have hexp_tend : Tendsto (fun h : ℝ ↦ h⁻¹ * (Real.exp (-lam * h) - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (-lam)) := by
    simpa only [zero_add, mul_zero, Real.exp_zero, smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.1 hexp_deriv).mono_left
        (nhdsWithin_mono (0 : ℝ) hsub_compl)
  have hexp_cont : Tendsto (fun h : ℝ ↦ Real.exp (-lam * h)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [mul_zero, Real.exp_zero] using
      hexp_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcont_line : Tendsto (fun h : ℝ ↦ s₀ + v * h) (𝓝[>] (0 : ℝ)) (𝓝 s₀) := by
    have hcont : Continuous (fun h : ℝ ↦ s₀ + v * h) :=
      continuous_const.add (continuous_const.mul continuous_id)
    simpa only [mul_zero, add_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hle_lim : (Θ s₀ - L a) + 1 * (deriv φ s₀ * v) + (-lam) * V s₀ ≤ 0 := by
    refine le_of_tendsto ((hI_tend.add (hexp_cont.mul hφ_tend)).add (hexp_tend.mul_const (V s₀))) ?_
    filter_upwards [self_mem_nhdsWithin, hcont_line.eventually hmin] with h hh hloc
    have hh0 : 0 < h := hh
    have hdpp := split_le_similarityValueFun hlam hh0.le hL hL_ge hΘ hΘ_bdd c s₀
      (isAdmissibleControl_const a)
    have hioo : (∫ t in Ioo (0 : ℝ) h, Real.exp (-lam * t) *
          (Θ (similarityTrajectory c s₀ (Function.const ℝ a) t) - L (Function.const ℝ a t))) =
        ∫ t in (0 : ℝ)..h, g t := by
      rw [intervalIntegral.integral_of_le hh0.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        simp only [g, similarityTrajectory_const, Function.const_apply, v]
    rw [hioo, similarityTrajectory_const] at hdpp
    have hVge : V s₀ + (φ (s₀ + v * h) - φ s₀) ≤ V (s₀ + v * h) := by
      dsimp only [V] at hloc ⊢; linarith
    have hstep : (∫ t in (0 : ℝ)..h, g t) + Real.exp (-lam * h) * (φ (s₀ + v * h) - φ s₀) +
        (Real.exp (-lam * h) - 1) * V s₀ ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_left hVge (Real.exp_pos (-lam * h)).le
      dsimp only [V] at hmul hdpp ⊢; linarith
    convert mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hh0.le) hstep using 1; ring
  simp only [v] at hle_lim; linarith

/-- `similarityValueFun` is a stationary Bellman viscosity supersolution for any continuous
lower-bounded Lagrangian `L` and any bounded uniformly continuous potential `Θ`. -/
theorem isBellmanViscositySupersol_similarityValueFun {lam M C_L : ℝ} (hlam : 0 < lam)
    {L Θ : ℝ → ℝ} (hL : Continuous L) (hL_ge : ∀ a : ℝ, C_L ≤ L a)
    (hΘ_uc : UniformContinuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (c : ℝ) :
    IsBellmanViscositySupersol lam c (TauCeti.scalarLegendre L) Θ
      (fun s : ℝ ↦ similarityValueFun lam c s L Θ) :=
  ⟨continuous_similarityValueFun hlam hL hL_ge hΘ_uc hΘ_bdd c, fun _ _ hφ hmin ↦
    isBellmanViscositySupersol_similarityValueFun_at hlam hL hL_ge hΘ_uc.continuous hΘ_bdd c hφ
      hmin⟩

private lemma exists_exit_time_for_continuousOn {f : ℝ → ℝ} {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hf : ContinuousOn f (Ici (0 : ℝ))) (hf0 : f 0 = 0) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧ (∀ t ∈ Icc (0 : ℝ) τ, |f t| ≤ δ) ∧ (τ = T ∨ |f τ| = δ) := by
  by_cases hall : ∀ t ∈ Icc (0 : ℝ) T, |f t| < δ
  · exact ⟨T, hT, le_rfl, fun t ht ↦ (hall t ht).le, Or.inl rfl⟩
  · push Not at hall
    obtain ⟨t₁, ht₁_mem, ht₁_ge⟩ := hall
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) T | δ ≤ |f t|}
    have hf_icc : ContinuousOn (fun t ↦ |f t|) (Icc (0 : ℝ) T) := (hf.mono Icc_subset_Ici_self).abs
    have hS_closed : IsClosed S :=
      hf_icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    obtain ⟨τ, hτ_mem, hτ_least⟩ := (isCompact_Icc.of_isClosed_subset hS_closed
      fun _ h ↦ h.1).exists_isLeast ⟨t₁, ht₁_mem, ht₁_ge⟩
    have hτ0 : 0 < τ := lt_of_le_of_ne hτ_mem.1.1 fun heq ↦ by
      have h := hτ_mem.2; rw [← heq, hf0, abs_zero] at h; linarith
    have hlt_left : ∀ t ∈ Ico (0 : ℝ) τ, |f t| < δ := fun t ht ↦ by
      by_contra hge
      exact not_lt.2 (hτ_least ⟨⟨ht.1, ht.2.le.trans hτ_mem.1.2⟩, not_lt.1 hge⟩) ht.2
    have hτ_le_δ : |f τ| ≤ δ := by
      by_contra hgt; push Not at hgt
      have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) T] τ, δ < |f t| :=
        (tendsto_nhds.1 (hf_icc τ hτ_mem.1)) (Ioi δ) isOpen_Ioi hgt
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨r, hr, hr_spec⟩ := hev
      set t' : ℝ := max (τ / 2) (τ - r / 2)
      have ht'_lt : t' < τ := max_lt (by linarith) (by linarith)
      have ht'_nn : 0 ≤ t' := le_trans (by positivity) (le_max_left _ _)
      have ht'_dist : dist t' τ < r := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 ht'_lt)]
        linarith [le_max_right (τ / 2) (τ - r / 2)]
      linarith [hr_spec ht'_dist ⟨ht'_nn, ht'_lt.le.trans hτ_mem.1.2⟩, hlt_left t' ⟨ht'_nn, ht'_lt⟩]
    have hτ_eq : |f τ| = δ := le_antisymm hτ_le_δ hτ_mem.2
    exact ⟨τ, hτ0, hτ_mem.1.2, fun t ht ↦ (eq_or_lt_of_le ht.2).elim (fun e ↦ e ▸ hτ_eq.le)
      (fun hlt ↦ (hlt_left t ⟨ht.1, hlt⟩).le), Or.inr hτ_eq⟩

private lemma similarityPayoff_split_subsol_bound {lam c s₀ τ q η M : ℝ} (hlam : 0 < lam)
    (hτ : 0 ≤ τ) {L Θ α : ℝ → ℝ} (hL : TauCeti.IsStrictlyConvexSuperlinearLagrangian L)
    (hΘ : Continuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (hα : IsAdmissibleControl α)
    (hVτ : similarityValueFun lam c (similarityTrajectory c s₀ α τ) L Θ ≤
      similarityValueFun lam c s₀ L Θ + q * (similarityTrajectory c s₀ α τ - s₀) -
        (η / 2) * |similarityTrajectory c s₀ α τ - s₀|)
    {ε : ℝ}
    (hbd_int : ∀ t ∈ Icc (0 : ℝ) τ,
      Θ (similarityTrajectory c s₀ α t) - L (α t) -
        lam * similarityValueFun lam c s₀ L Θ + q * (α t - c) -
        lam * q * (similarityTrajectory c s₀ α t - s₀) ≤ -ε) :
    similarityPayoff lam c s₀ L Θ α ≤
      similarityValueFun lam c s₀ L Θ -
        Real.exp (-lam * τ) * (η / 2) * |similarityTrajectory c s₀ α τ - s₀| -
        ε * (1 - Real.exp (-lam * τ)) / lam := by
  let V₀ : ℝ := similarityValueFun lam c s₀ L Θ
  set s_α := similarityTrajectory c s₀ α
  have hint := integrableOn_similarityPayoff_of_bounded hlam hL.continuous hΘ hΘ_bdd hα c s₀
  have hsplit := similarityPayoff_split hτ hα hint
  have htail_le : similarityPayoff lam c (s_α τ) L Θ (fun t ↦ α (t + τ)) ≤
      similarityValueFun lam c (s_α τ) L Θ :=
    le_similarityValueFun
      (bddAbove_similarityPayoffSet hlam hL.continuous hL.nonneg hΘ hΘ_bdd c (s_α τ))
      (isAdmissibleControl_shift hα hτ)
  have hioo : (∫ t in Ioo (0 : ℝ) τ, Real.exp (-lam * t) * (Θ (s_α t) - L (α t))) =
      ∫ t in (0 : ℝ)..τ, Real.exp (-lam * t) * (Θ (s_α t) - L (α t)) := by
    rw [intervalIntegral.integral_of_le hτ, integral_Ioc_eq_integral_Ioo]
  have hcexp : ContinuousOn (fun t : ℝ ↦ Real.exp (-lam * t)) (uIcc (0 : ℝ) τ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hi_exp : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-lam * t)) volume 0 τ :=
    hcexp.intervalIntegrable
  have hi_pay : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-lam * t) * (Θ (s_α t) - L (α t))) volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).2 (hint.mono_set Ioc_subset_Ioi_self)
  have hi_s : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-lam * t) * (s_α t - s₀)) volume 0 τ :=
    (hcexp.mul (by rw [uIcc_of_le hτ]; exact ((continuousOn_similarityTrajectory hα c s₀).mono
      Icc_subset_Ici_self).sub continuousOn_const)).intervalIntegrable
  have hi_a : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-lam * t) * (α t - c)) volume 0 τ :=
    ((isAdmissibleControl_sub hα (isAdmissibleControl_const c)).intervalIntegrable le_rfl
      hτ).continuousOn_mul hcexp
  have hfun : (fun t : ℝ ↦ Real.exp (-lam * t) *
        (Θ (s_α t) - L (α t) - lam * V₀ + q * (α t - c) - lam * q * (s_α t - s₀))) =
      fun t ↦ (Real.exp (-lam * t) * (Θ (s_α t) - L (α t)) - (lam * V₀) * Real.exp (-lam * t)) +
        (q * (Real.exp (-lam * t) * (α t - c)) -
          (lam * q) * (Real.exp (-lam * t) * (s_α t - s₀))) :=
    funext fun _ ↦ by ring
  have hexp_int : (∫ t in (0 : ℝ)..τ, Real.exp (-lam * t)) = (1 - Real.exp (-lam * τ)) / lam :=
    integral_exp_neg_mul_interval hlam.ne' τ
  have hlhs_eq : (∫ t in (0 : ℝ)..τ, Real.exp (-lam * t) * (Θ (s_α t) - L (α t))) +
        Real.exp (-lam * τ) * (V₀ + q * (s_α τ - s₀)) - V₀ =
      ∫ t in (0 : ℝ)..τ, Real.exp (-lam * t) *
        (Θ (s_α t) - L (α t) - lam * V₀ + q * (α t - c) - lam * q * (s_α t - s₀)) := by
    rw [hfun,
      intervalIntegral.integral_add (hi_pay.sub (hi_exp.const_mul _))
        ((hi_a.const_mul _).sub (hi_s.const_mul _)),
      intervalIntegral.integral_sub hi_pay (hi_exp.const_mul _),
      intervalIntegral.integral_sub (hi_a.const_mul _) (hi_s.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hexp_int]
    have hibp := integral_exp_neg_mul_similarityTrajectory_sub_interval lam c s₀ hα hτ
    have h1 : lam * q * (∫ t in (0 : ℝ)..τ, Real.exp (-lam * t) * (s_α t - s₀)) +
        q * (Real.exp (-lam * τ) * (s_α τ - s₀)) =
        q * (∫ t in (0 : ℝ)..τ, Real.exp (-lam * t) * (α t - c)) := by
      calc _ = q * (lam * (∫ t in (0 : ℝ)..τ, Real.exp (-lam * t) * (s_α t - s₀)) +
            Real.exp (-lam * τ) * (s_α τ - s₀)) := by ring
        _ = _ := by rw [hibp]
    have hV0_id : lam * V₀ * ((1 - Real.exp (-lam * τ)) / lam) =
        V₀ - Real.exp (-lam * τ) * V₀ := by field_simp [hlam.ne']
    linarith
  have hi_comb : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-lam * t) *
        (Θ (s_α t) - L (α t) - lam * V₀ + q * (α t - c) - lam * q * (s_α t - s₀)))
      volume 0 τ :=
    hfun ▸ (hi_pay.sub (hi_exp.const_mul _)).add ((hi_a.const_mul _).sub (hi_s.const_mul _))
  have hint_le : (∫ t in (0 : ℝ)..τ, Real.exp (-lam * t) *
        (Θ (s_α t) - L (α t) - lam * V₀ + q * (α t - c) - lam * q * (s_α t - s₀))) ≤
      -ε * ((1 - Real.exp (-lam * τ)) / lam) := calc
    _ ≤ ∫ t in (0 : ℝ)..τ, (-ε) * Real.exp (-lam * t) :=
          intervalIntegral.integral_mono_on hτ hi_comb (hi_exp.const_mul (-ε)) fun t ht ↦ by
            have := hbd_int t ht; nlinarith [Real.exp_pos (-lam * t)]
    _ = (-ε) * ∫ t in (0 : ℝ)..τ, Real.exp (-lam * t) := intervalIntegral.integral_const_mul _ _
    _ = _ := by rw [hexp_int]
  have hstep1 : similarityPayoff lam c s₀ L Θ α ≤
      (∫ t in (0 : ℝ)..τ, Real.exp (-lam * t) * (Θ (s_α t) - L (α t))) +
        Real.exp (-lam * τ) * (V₀ + q * (s_α τ - s₀) - (η / 2) * |s_α τ - s₀|) := by
    rw [hsplit, hioo]; nlinarith [htail_le, hVτ, Real.exp_pos (-lam * τ)]
  linarith [show -ε * ((1 - Real.exp (-lam * τ)) / lam) =
    -(ε * (1 - Real.exp (-lam * τ)) / lam) by ring]

/-- Pointwise viscosity subsolution inequality for `similarityValueFun` when `L` is a strictly
convex superlinear Lagrangian and `Θ` is bounded and continuous. -/
theorem isBellmanViscositySubsol_similarityValueFun_at {lam M s₀ : ℝ} (hlam : 0 < lam)
    {L Θ φ : ℝ → ℝ} (hL : TauCeti.IsStrictlyConvexSuperlinearLagrangian L)
    (hΘ : Continuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (c : ℝ)
    (hφ : DifferentiableAt ℝ φ s₀)
    (hmax : IsLocalMax (fun s ↦ similarityValueFun lam c s L Θ - φ s) s₀) :
    lam * similarityValueFun lam c s₀ L Θ + c * deriv φ s₀ -
      TauCeti.scalarLegendre L (deriv φ s₀) ≤ Θ s₀ := by
  let V : ℝ → ℝ := fun s ↦ similarityValueFun lam c s L Θ
  let H : ℝ → ℝ := TauCeti.scalarLegendre L
  set p : ℝ := deriv φ s₀
  by_contra hgt; push Not at hgt
  set ε : ℝ := (lam * V s₀ + c * p - H p - Θ s₀) / 5
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨η₀, hη₀, hη₀_spec⟩ :=
    Metric.continuous_iff.1 (TauCeti.contDiff_one_scalarLegendre hL).continuous p ε hε
  set η : ℝ := min (η₀ / 2) (ε / (|c| + 1))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hH_bd : ∀ q : ℝ, |q - p| = η → H q ≤ H p + ε := fun q hq ↦ by
    have hlt := hη₀_spec q
      (by rw [Real.dist_eq, hq]; exact (min_le_left _ _).trans_lt (by linarith))
    rw [Real.dist_eq, abs_lt] at hlt; linarith
  have hc_bd : |c| * η ≤ ε := calc
    |c| * η ≤ |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg c)
    _ ≤ (|c| + 1) * (ε / (|c| + 1)) := by
          nlinarith [div_nonneg hε.le (by positivity : (0 : ℝ) ≤ |c| + 1)]
    _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.eventually_nhds_iff.1
    ((hasDerivAt_iff_isLittleO.1 hφ.hasDerivAt).bound (show 0 < η / 2 by positivity))
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.eventually_nhds_iff.1 hmax
  obtain ⟨δ₃, hδ₃, hδ₃_spec⟩ := Metric.continuous_iff.1 hΘ s₀ ε hε
  set δ₄ : ℝ := ε / (lam * (|p| + η) + 1)
  have hδ₄ : 0 < δ₄ := by positivity
  set δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (min (δ₃ / 2) δ₄)
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) hδ₄)
  have hexp_lt : Real.exp (-lam * 1) < 1 :=
    calc Real.exp (-lam * 1) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  set m : ℝ := min (ε * (1 - Real.exp (-lam * 1)) / lam) ((η / 2) * Real.exp (-lam * 1) * δ)
  have hm : 0 < m := lt_min (div_pos (mul_pos hε (by linarith)) hlam)
    (mul_pos (mul_pos (by positivity) (Real.exp_pos _)) hδ)
  have hb := bddAbove_similarityPayoffSet hlam hL.continuous hL.nonneg hΘ hΘ_bdd c s₀
  have hV_le : V s₀ ≤ V s₀ - m := (similarityValueFun_le_iff hb).2 fun α hα ↦ by
    let f : ℝ → ℝ := fun t ↦ similarityTrajectory c s₀ α t - s₀
    have hf_cont : ContinuousOn f (Ici (0 : ℝ)) :=
      (continuousOn_similarityTrajectory hα c s₀).sub continuousOn_const
    have hf0 : f 0 = 0 := by simp [f]
    obtain ⟨τ, hτ0, hτ_le1, hτ_ball, hτ_exit⟩ :=
      exists_exit_time_for_continuousOn zero_lt_one hδ hf_cont hf0
    set dτ : ℝ := similarityTrajectory c s₀ α τ - s₀
    set q : ℝ := if 0 ≤ dτ then p + η else p - η
    have hq_dist : |q - p| = η := by
      dsimp only [q]; split_ifs
      · simp only [add_sub_cancel_left, abs_of_pos hη]
      · simp only [sub_sub_cancel_left, abs_neg, abs_of_pos hη]
    have hq_abs : |q| ≤ |p| + η := by
      have : |q| ≤ |q - p| + |p| := by simpa [sub_add_cancel] using abs_add_le (q - p) p
      linarith
    have hτ_δ : |dτ| ≤ δ := hτ_ball τ ⟨hτ0.le, le_rfl⟩
    have hdist_τ : ∀ {r : ℝ}, δ < r → dist (similarityTrajectory c s₀ α τ) s₀ < r := fun hr ↦ by
      rw [Real.dist_eq]; exact hτ_δ.trans_lt hr
    have hV_loc := hδ₂_spec (hdist_τ ((min_le_left _ _).trans_lt
      ((min_le_right _ _).trans_lt (by linarith))))
    have hφ_err := hδ₁_spec (hdist_τ ((min_le_left _ _).trans_lt
      ((min_le_left _ _).trans_lt (by linarith))))
    simp only [Real.norm_eq_abs, smul_eq_mul] at hφ_err
    have hq_id : p * dτ + (η / 2) * |dτ| = q * dτ - (η / 2) * |dτ| := by
      dsimp only [q]; split_ifs with hd
      · rw [abs_of_nonneg hd]; ring
      · rw [abs_of_neg (lt_of_not_ge hd)]; ring
    have hVτ : V (similarityTrajectory c s₀ α τ) ≤ V s₀ + q * dτ - (η / 2) * |dτ| := by
      have h1 := (abs_le.1 hφ_err).2; dsimp only [V, dτ] at h1 hV_loc ⊢; linarith
    have hbd_int : ∀ t ∈ Icc (0 : ℝ) τ,
        Θ (similarityTrajectory c s₀ α t) - L (α t) - lam * V s₀ + q * (α t - c) -
          lam * q * (similarityTrajectory c s₀ α t - s₀) ≤ -ε := fun t ht ↦ by
      have ht_δ : |similarityTrajectory c s₀ α t - s₀| ≤ δ := hτ_ball t ht
      have hΘ_t : Θ (similarityTrajectory c s₀ α t) ≤ Θ s₀ + ε := by
        have hlt := hδ₃_spec _ (by
          rw [Real.dist_eq]
          exact ht_δ.trans_lt
            ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))))
        rw [Real.dist_eq, abs_lt] at hlt; linarith
      have hfy : q * α t - L (α t) ≤ H p + ε :=
        by linarith [TauCeti.mul_le_add_scalarLegendre hL q (α t), hH_bd q hq_dist]
      have hqc : -q * c ≤ -c * p + ε := by
        have h1 : (p - q) * c ≤ |p - q| * |c| := by
          simpa only [abs_mul] using le_abs_self ((p - q) * c)
        rw [abs_sub_comm, hq_dist] at h1; linarith
      have hlamq : -lam * q * (similarityTrajectory c s₀ α t - s₀) ≤ ε := by
        have habs := le_abs_self (-(lam * q * (similarityTrajectory c s₀ α t - s₀)))
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos hlam] at habs
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hq_abs hlam.le)
          (ht_δ.trans ((min_le_right _ _).trans (min_le_right _ _))) (abs_nonneg _) (by positivity)
        have h5 : lam * (|p| + η) * δ₄ ≤ ε := by
          dsimp only [δ₄]; have hpos : 0 < lam * (|p| + η) + 1 := by positivity
          calc lam * (|p| + η) * (ε / (lam * (|p| + η) + 1))
              ≤ (lam * (|p| + η) + 1) * (ε / (lam * (|p| + η) + 1)) := by
                nlinarith [div_nonneg hε.le hpos.le]
            _ = ε := mul_div_cancel₀ ε hpos.ne'
        linarith
      have h5ε : lam * V s₀ + c * p - H p - Θ s₀ = 5 * ε := by dsimp only [ε]; ring
      linarith
    have hsplit_bd := similarityPayoff_split_subsol_bound hlam hτ0.le hL hΘ hΘ_bdd hα hVτ hbd_int
    have hterm1_nn : 0 ≤ Real.exp (-lam * τ) * (η / 2) * |dτ| := by positivity
    have hterm2_nn : 0 ≤ ε * (1 - Real.exp (-lam * τ)) / lam := by
      have : Real.exp (-lam * τ) ≤ 1 :=
        calc Real.exp (-lam * τ) ≤ Real.exp 0 := Real.exp_le_exp.2 (by nlinarith)
          _ = 1 := Real.exp_zero
      exact div_nonneg (mul_nonneg hε.le (by linarith)) hlam.le
    rcases hτ_exit with rfl | h_eq
    · linarith [min_le_left (ε * (1 - Real.exp (-lam * 1)) / lam)
        ((η / 2) * Real.exp (-lam * 1) * δ)]
    · have hexp_ge : Real.exp (-lam * 1) ≤ Real.exp (-lam * τ) := Real.exp_le_exp.2 (by nlinarith)
      have hmul := mul_le_mul_of_nonneg_right hexp_ge (show 0 ≤ (η / 2) * δ by positivity)
      have hm_le : m ≤ (η / 2) * Real.exp (-lam * 1) * δ := min_le_right _ _
      rw [show |dτ| = δ from h_eq] at hsplit_bd; linarith
  linarith

/-- `similarityValueFun` is a stationary Bellman viscosity subsolution whenever `L` is a strictly
convex superlinear Lagrangian and `Θ` is bounded and uniformly continuous. -/
theorem isBellmanViscositySubsol_similarityValueFun {lam M : ℝ} (hlam : 0 < lam)
    {L Θ : ℝ → ℝ} (hL : TauCeti.IsStrictlyConvexSuperlinearLagrangian L)
    (hΘ_uc : UniformContinuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (c : ℝ) :
    IsBellmanViscositySubsol lam c (TauCeti.scalarLegendre L) Θ
      (fun s : ℝ ↦ similarityValueFun lam c s L Θ) :=
  ⟨continuous_similarityValueFun hlam hL.continuous hL.nonneg hΘ_uc hΘ_bdd c, fun _ _ hφ hmax ↦
    isBellmanViscositySubsol_similarityValueFun_at hlam hL hΘ_uc.continuous hΘ_bdd c hφ hmax⟩

/-- **Main stationary existence theorem**: under `0 < lam`, strictly convex superlinear `L`, and
bounded uniformly continuous `Θ`, the value function `similarityValueFun lam c · L Θ` is a
Crandall–Lions viscosity solution of `λ V + c V' - H(V') = Θ` with `H = scalarLegendre L`. -/
theorem isBellmanViscositySol_similarityValueFun {lam M : ℝ} (hlam : 0 < lam)
    {L Θ : ℝ → ℝ} (hL : TauCeti.IsStrictlyConvexSuperlinearLagrangian L)
    (hΘ_uc : UniformContinuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (c : ℝ) :
    IsBellmanViscositySol lam c (TauCeti.scalarLegendre L) Θ
      (fun s : ℝ ↦ similarityValueFun lam c s L Θ) :=
  ⟨isBellmanViscositySubsol_similarityValueFun hlam hL hΘ_uc hΘ_bdd c,
    isBellmanViscositySupersol_similarityValueFun hlam hL.continuous hL.nonneg hΘ_uc hΘ_bdd c⟩

/-- Convenience specialization of `isBellmanViscositySol_similarityValueFun` for bounded
`K`-Lipschitz potentials `Θ`. -/
theorem isBellmanViscositySol_similarityValueFun_of_lipschitz {lam K M : ℝ} (hlam : 0 < lam)
    {L Θ : ℝ → ℝ} (hL : TauCeti.IsStrictlyConvexSuperlinearLagrangian L)
    (hΘ_lip : ∀ x y : ℝ, |Θ x - Θ y| ≤ K * |x - y|) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (c : ℝ) :
    IsBellmanViscositySol lam c (TauCeti.scalarLegendre L) Θ
      (fun s : ℝ ↦ similarityValueFun lam c s L Θ) :=
  isBellmanViscositySol_similarityValueFun hlam hL (uniformContinuous_of_abs_sub_le hΘ_lip)
    hΘ_bdd c

end ValueFunctionViscosity

/-! ### Unconditional differentiability at optimal equilibrium points -/

section OptimalEquilibriumDeriv

private lemma similarityValueFun_sub_le_of_isOptimal_const_self {lam M C_L c s₀ v T η : ℝ}
    (hlam : 0 < lam) (hT : 0 ≤ T) {L Θ : ℝ → ℝ} (hL : Continuous L)
    (hL_ge : ∀ a : ℝ, C_L ≤ L a) (hΘ : Continuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M)
    (hopt : IsOptimalSimilarityControl lam c s₀ L Θ (Function.const ℝ c))
    (hΘ_loc : ∀ t ∈ Icc (0 : ℝ) T, Θ s₀ - Θ (s₀ + v * t) ≤ η) :
    similarityValueFun lam c (s₀ + v * T) L Θ - similarityValueFun lam c s₀ L Θ ≤
      Real.exp (lam * T) * ((1 - Real.exp (-lam * T)) / lam) * (L (c + v) - L c + η) := by
  have hV0 : similarityValueFun lam c s₀ L Θ = (Θ s₀ - L c) / lam := by
    rw [← hopt.eq_similarityValueFun, similarityPayoff_const_self hlam c s₀ L Θ]
  have hdpp := split_le_similarityValueFun hlam hT hL hL_ge hΘ hΘ_bdd c s₀
    (isAdmissibleControl_const (c + v))
  have htraj : ∀ t, similarityTrajectory c s₀ (Function.const ℝ (c + v)) t = s₀ + v * t :=
    fun t ↦ by rw [similarityTrajectory_const]; ring
  have hioo : (∫ t in Ioo (0 : ℝ) T, Real.exp (-lam * t) *
        (Θ (similarityTrajectory c s₀ (Function.const ℝ (c + v)) t) -
          L (Function.const ℝ (c + v) t))) =
      ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (Θ (s₀ + v * t) - L (c + v)) := by
    rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      simp only [htraj, Function.const_apply]
  rw [hioo, htraj T] at hdpp
  have hcexp : Continuous (fun t : ℝ ↦ Real.exp (-lam * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hexp_int := integral_exp_neg_mul_interval hlam.ne' T
  have hconst : (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (Θ s₀ - L c)) =
      (1 - Real.exp (-lam * T)) * similarityValueFun lam c s₀ L Θ := by
    rw [show (fun t : ℝ ↦ Real.exp (-lam * t) * (Θ s₀ - L c)) =
        fun t ↦ (Θ s₀ - L c) * Real.exp (-lam * t) by ext t; ring,
      intervalIntegral.integral_const_mul, hexp_int, hV0]; ring
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-lam * t) * (Θ s₀ - L c)) volume 0 T :=
    (hcexp.mul continuous_const).intervalIntegrable 0 T
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-lam * t) * (Θ (s₀ + v * t) - L (c + v))) volume 0 T :=
    (hcexp.mul ((hΘ.comp (continuous_const.add
      (continuous_const.mul continuous_id))).sub continuous_const)).intervalIntegrable 0 T
  have hi_low : (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (Θ s₀ - L c)) -
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (Θ (s₀ + v * t) - L (c + v))) ≤
      (L (c + v) - L c + η) * ((1 - Real.exp (-lam * T)) / lam) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    calc _ ≤ ∫ t in (0 : ℝ)..T, (L (c + v) - L c + η) * Real.exp (-lam * t) :=
          intervalIntegral.integral_mono_on hT (hi1.sub hi2)
            ((hcexp.intervalIntegrable 0 T).const_mul _) fun t ht ↦ by
              have := hΘ_loc t ht; nlinarith [Real.exp_pos (-lam * t)]
      _ = _ := by rw [intervalIntegral.integral_const_mul, hexp_int]
  have he : Real.exp (lam * T) * Real.exp (-lam * T) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hmul := mul_le_mul_of_nonneg_left
    (show Real.exp (-lam * T) * (similarityValueFun lam c (s₀ + v * T) L Θ -
        similarityValueFun lam c s₀ L Θ) ≤
      (L (c + v) - L c + η) * ((1 - Real.exp (-lam * T)) / lam) by linarith)
    (Real.exp_pos (lam * T)).le
  calc similarityValueFun lam c (s₀ + v * T) L Θ - similarityValueFun lam c s₀ L Θ
      = (Real.exp (lam * T) * Real.exp (-lam * T)) *
          (similarityValueFun lam c (s₀ + v * T) L Θ - similarityValueFun lam c s₀ L Θ) := by
        rw [he, one_mul]
    _ = Real.exp (lam * T) * (Real.exp (-lam * T) *
          (similarityValueFun lam c (s₀ + v * T) L Θ - similarityValueFun lam c s₀ L Θ)) := by
        ring
    _ ≤ Real.exp (lam * T) * ((L (c + v) - L c + η) * ((1 - Real.exp (-lam * T)) / lam)) := hmul
    _ = Real.exp (lam * T) * ((1 - Real.exp (-lam * T)) / lam) * (L (c + v) - L c + η) := by ring

private lemma le_similarityValueFun_sub_of_isOptimal_const_self {lam M C_L c s₀ v T η : ℝ}
    (hlam : 0 < lam) (hT : 0 ≤ T) {L Θ : ℝ → ℝ} (hL : Continuous L)
    (hL_ge : ∀ a : ℝ, C_L ≤ L a) (hΘ : Continuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M)
    (hopt : IsOptimalSimilarityControl lam c s₀ L Θ (Function.const ℝ c))
    (hΘ_loc : ∀ t ∈ Icc (0 : ℝ) T, -η ≤ Θ (s₀ + v * T - v * t) - Θ s₀) :
    ((1 - Real.exp (-lam * T)) / lam) * (L c - L (c - v) - η) ≤
      similarityValueFun lam c (s₀ + v * T) L Θ - similarityValueFun lam c s₀ L Θ := by
  have hV0 : similarityValueFun lam c s₀ L Θ = (Θ s₀ - L c) / lam := by
    rw [← hopt.eq_similarityValueFun, similarityPayoff_const_self hlam c s₀ L Θ]
  have hdpp := split_le_similarityValueFun hlam hT hL hL_ge hΘ hΘ_bdd c (s₀ + v * T)
    (isAdmissibleControl_const (c - v))
  have htraj : ∀ t, similarityTrajectory c (s₀ + v * T) (Function.const ℝ (c - v)) t =
      s₀ + v * T - v * t := fun t ↦ by rw [similarityTrajectory_const]; ring
  have hioo : (∫ t in Ioo (0 : ℝ) T, Real.exp (-lam * t) *
        (Θ (similarityTrajectory c (s₀ + v * T) (Function.const ℝ (c - v)) t) -
          L (Function.const ℝ (c - v) t))) =
      ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (Θ (s₀ + v * T - v * t) - L (c - v)) := by
    rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      simp only [htraj, Function.const_apply]
  rw [hioo, show similarityTrajectory c (s₀ + v * T) (Function.const ℝ (c - v)) T = s₀ by
    rw [htraj T]; ring] at hdpp
  have hcexp : Continuous (fun t : ℝ ↦ Real.exp (-lam * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hexp_int := integral_exp_neg_mul_interval hlam.ne' T
  have hconst : (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (Θ s₀ - L c)) =
      (1 - Real.exp (-lam * T)) * similarityValueFun lam c s₀ L Θ := by
    rw [show (fun t : ℝ ↦ Real.exp (-lam * t) * (Θ s₀ - L c)) =
        fun t ↦ (Θ s₀ - L c) * Real.exp (-lam * t) by ext t; ring,
      intervalIntegral.integral_const_mul, hexp_int, hV0]; ring
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-lam * t) * (Θ (s₀ + v * T - v * t) - L (c - v))) volume 0 T :=
    (hcexp.mul ((hΘ.comp (continuous_const.sub
      (continuous_const.mul continuous_id))).sub continuous_const)).intervalIntegrable 0 T
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-lam * t) * (Θ s₀ - L c)) volume 0 T :=
    (hcexp.mul continuous_const).intervalIntegrable 0 T
  have hi_ge : ((1 - Real.exp (-lam * T)) / lam) * (L c - L (c - v) - η) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (Θ (s₀ + v * T - v * t) - L (c - v))) -
        (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (Θ s₀ - L c)) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    calc _ = (L c - L (c - v) - η) * ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) := by
          rw [hexp_int]; ring
      _ = ∫ t in (0 : ℝ)..T, (L c - L (c - v) - η) * Real.exp (-lam * t) :=
            (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ _ := intervalIntegral.integral_mono_on hT
            ((hcexp.intervalIntegrable 0 T).const_mul _) (hi1.sub hi2) fun t ht ↦ by
              have := hΘ_loc t ht; nlinarith [Real.exp_pos (-lam * t)]
  linarith

private lemma tendsto_exp_sub_one_div_lam_zero {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun T : ℝ ↦ (Real.exp (lam * T) - 1) / (lam * T)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hd : HasDerivAt (fun T : ℝ ↦ Real.exp (lam * T)) lam 0 := by
    simpa only [mul_zero, Real.exp_zero, one_mul] using
      (show HasDerivAt (fun T : ℝ ↦ lam * T) lam 0 by
        simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul lam).exp
  have ht := (hasDerivAt_iff_tendsto_slope_zero.1 hd).div_const lam
  rw [div_self hlam.ne'] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  simp only [zero_add, mul_zero, Real.exp_zero, smul_eq_mul]; field_simp [hlam.ne', hT]

private lemma tendsto_one_sub_exp_neg_div_lam_zero {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun T : ℝ ↦ (1 - Real.exp (-lam * T)) / (lam * T)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hd : HasDerivAt (fun T : ℝ ↦ Real.exp (-lam * T)) (-lam) 0 := by
    simpa only [mul_zero, Real.exp_zero, one_mul] using
      (show HasDerivAt (fun T : ℝ ↦ -lam * T) (-lam) 0 by
        simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul (-lam)).exp
  have ht := (hasDerivAt_iff_tendsto_slope_zero.1 hd).div_const (-lam)
  rw [div_self (neg_ne_zero.2 hlam.ne')] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  simp only [zero_add, mul_zero, Real.exp_zero, smul_eq_mul]; field_simp [hlam.ne', hT]; ring

private lemma mul_near_one_bounds {α U W d ε : ℝ} (hU : U < d + ε / 2) (hW : d - ε / 2 < W)
    (hα : |α - 1| * (|U| + |W| + 1) < ε / 4) : α * U < d + ε ∧ d - ε < α * W := by
  have hnn : 0 ≤ |α - 1| * (|U| + |W| + 1) := by positivity
  have h1 : |α * U - U| ≤ |α - 1| * (|U| + |W| + 1) := by
    rw [show α * U - U = (α - 1) * U by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg W]) (abs_nonneg _)
  have h2 : |α * W - W| ≤ |α - 1| * (|U| + |W| + 1) := by
    rw [show α * W - W = (α - 1) * W by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg U]) (abs_nonneg _)
  exact ⟨by linarith [(abs_le.1 h1).2], by linarith [(abs_le.1 h2).1]⟩

/-- **Unconditional differentiability at optimal equilibrium points**: if `0 < lam`, `L` is
continuous, bounded below, and differentiable at `c`, `Θ` is continuous and bounded (with zero
extra regularity on `Θ`), and the constant control `α ≡ c` is optimal at `s₀`, then the value
function `s ↦ similarityValueFun lam c s L Θ` is differentiable at `s₀` with derivative
`deriv L c`. -/
theorem hasDerivAt_similarityValueFun_of_isOptimal_const_self {lam M C_L c s₀ : ℝ}
    (hlam : 0 < lam) {L Θ : ℝ → ℝ} (hL : Continuous L) (hL_ge : ∀ a : ℝ, C_L ≤ L a)
    (hL_diff : DifferentiableAt ℝ L c) (hΘ : Continuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M)
    (hopt : IsOptimalSimilarityControl lam c s₀ L Θ (Function.const ℝ c)) :
    HasDerivAt (fun s : ℝ ↦ similarityValueFun lam c s L Θ) (deriv L c) s₀ := by
  let V : ℝ → ℝ := fun s ↦ similarityValueFun lam c s L Θ
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]; intro ε hε
  have hL_slope := Metric.tendsto_nhds.1 (hasDerivAt_iff_tendsto_slope_zero.1 hL_diff.hasDerivAt)
    (ε / 4) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hL_slope
  obtain ⟨h₀, hh₀, hh₀_spec⟩ := hL_slope
  set h : ℝ := h₀ / 2; have hh : 0 < h := by positivity
  have hh_lt : h < h₀ := by dsimp only [h]; linarith
  have hpos_slope : |(L (c + h) - L c) / h - deriv L c| < ε / 4 := by
    simpa only [Real.dist_eq, smul_eq_mul, inv_mul_eq_div] using
      hh₀_spec (y := h) (by rw [Real.dist_eq, sub_zero, abs_of_pos hh]; exact hh_lt) hh.ne'
  have hneg_slope : |(L c - L (c - h)) / h - deriv L c| < ε / 4 := by
    have hs := hh₀_spec (y := -h)
      (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh]; exact hh_lt) (neg_ne_zero.2 hh.ne')
    simp only [Real.dist_eq, smul_eq_mul] at hs
    have heq : (-h)⁻¹ * (L (c + -h) - L c) = (L c - L (c - h)) / h := by
      rw [show c + -h = c - h by ring]; field_simp [hh.ne']; ring
    rwa [← heq]
  set U : ℝ := (L (c + h) - L c) / h + ε / 4
  set W : ℝ := (L c - L (c - h)) / h - ε / 4
  have hU_lt : U < deriv L c + ε / 2 := by dsimp only [U]; linarith [(abs_lt.1 hpos_slope).2]
  have hW_gt : deriv L c - ε / 2 < W := by dsimp only [W]; linarith [(abs_lt.1 hneg_slope).1]
  obtain ⟨δ_Θ, hδ_Θ, hδ_Θ_spec⟩ := Metric.continuous_iff.1 hΘ s₀ (ε / 4 * h) (by positivity)
  have ht1 := Metric.tendsto_nhds.1 (tendsto_exp_sub_one_div_lam_zero hlam)
    ((ε / 4) / (|U| + |W| + 1)) (by positivity)
  have ht2 := Metric.tendsto_nhds.1 (tendsto_one_sub_exp_neg_div_lam_zero hlam)
    ((ε / 4) / (|U| + |W| + 1)) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ht1 ht2
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := ht1; obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := ht2
  set δ : ℝ := min δ_Θ (min (δ₁ * h) (δ₂ * h))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, lt_min hδ_Θ (lt_min (by positivity) (by positivity)), fun r hr hne ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hr
  have hr_Θ : |r| < δ_Θ := hr.trans_le (min_le_left _ _)
  set T : ℝ := |r| / h; have hT : 0 < T := div_pos (abs_pos.2 hne) hh
  set α₁ : ℝ := (Real.exp (lam * T) - 1) / (lam * T)
  set α₂ : ℝ := (1 - Real.exp (-lam * T)) / (lam * T)
  have hα1_b := mul_near_one_bounds hU_lt hW_gt <| (lt_div_iff₀ (by positivity)).1 <| by
    have hT1 : dist T 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hT, div_lt_iff₀ hh]
      exact hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    simpa only [Real.dist_eq] using hδ₁_spec hT1 hT.ne'
  have hα2_b := mul_near_one_bounds hU_lt hW_gt <| (lt_div_iff₀ (by positivity)).1 <| by
    have hT2 : dist T 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hT, div_lt_iff₀ hh]
      exact hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [Real.dist_eq] using hδ₂_spec hT2 hT.ne'
  have hα1_eq : Real.exp (lam * T) * ((1 - Real.exp (-lam * T)) / lam) = α₁ * T := by
    have he : Real.exp (lam * T) * Real.exp (-lam * T) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hmul : Real.exp (lam * T) * (1 - Real.exp (-lam * T)) = Real.exp (lam * T) - 1 := by
      rw [mul_sub, mul_one, he]
    dsimp only [α₁]
    rw [show Real.exp (lam * T) * ((1 - Real.exp (-lam * T)) / lam) =
      (Real.exp (lam * T) * (1 - Real.exp (-lam * T))) / lam by ring, hmul]
    field_simp [hlam.ne', hT.ne']
  have hα2_eq : (1 - Real.exp (-lam * T)) / lam = α₂ * T := by
    dsimp only [α₂]; field_simp [hlam.ne', hT.ne']
  have hΘ_ball : ∀ s, |s - s₀| ≤ |r| → |Θ s - Θ s₀| ≤ ε / 4 * h := fun s hs ↦
    (Real.dist_eq _ _ ▸ hδ_Θ_spec s (by rw [Real.dist_eq]; exact hs.trans_lt hr_Θ)).le
  have hseg : ∀ {v : ℝ}, |v| = h → ∀ t ∈ Icc (0 : ℝ) T,
      |s₀ + v * t - s₀| ≤ |r| ∧ |s₀ + v * T - v * t - s₀| ≤ |r| := fun {v} hv t ht ↦ by
    constructor
    · rw [add_sub_cancel_left, abs_mul, hv, abs_of_nonneg ht.1]
      calc h * t ≤ h * T := mul_le_mul_of_nonneg_left ht.2 hh.le
        _ = |r| := by dsimp only [T]; field_simp [hh.ne']
    · rw [show s₀ + v * T - v * t - s₀ = v * (T - t) by ring, abs_mul, hv,
        abs_of_nonneg (sub_nonneg.2 ht.2)]
      calc h * (T - t) ≤ h * T := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hh.le
        _ = |r| := by dsimp only [T]; field_simp [hh.ne']
  rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div, abs_lt]
  rcases lt_or_gt_of_ne hne with hr_neg | hr_pos
  · have hT_eq : (-h) * T = r := by dsimp only [T]; rw [abs_of_neg hr_neg]; field_simp [hh.ne']
    have hv : |-h| = h := by rw [abs_neg, abs_of_pos hh]
    have hup := similarityValueFun_sub_le_of_isOptimal_const_self (v := -h) (η := ε / 4 * h)
      hlam hT.le hL hL_ge hΘ hΘ_bdd hopt fun t ht ↦ by
        linarith [(abs_le.1 (hΘ_ball _ (hseg hv t ht).1)).1]
    have hlo := le_similarityValueFun_sub_of_isOptimal_const_self (v := -h) (η := ε / 4 * h)
      hlam hT.le hL hL_ge hΘ hΘ_bdd hopt fun t ht ↦ by
        linarith [(abs_le.1 (hΘ_ball _ (hseg hv t ht).2)).1]
    rw [hT_eq, hα1_eq, show c + -h = c - h by ring] at hup
    rw [hT_eq, hα2_eq, show c - -h = c + h by ring] at hlo
    have hlower : α₁ * W ≤ (V (s₀ + r) - V s₀) / r := by
      rw [le_div_iff_of_neg hr_neg]
      have hrew : α₁ * W * r = α₁ * T * (L (c - h) - L c + ε / 4 * h) := by
        rw [← hT_eq]; dsimp only [W]; field_simp [hh.ne']; ring
      linarith [hup, hrew]
    have hupper : (V (s₀ + r) - V s₀) / r ≤ α₂ * U := by
      rw [div_le_iff_of_neg hr_neg]
      have hrew : α₂ * U * r = α₂ * T * (L c - L (c + h) - ε / 4 * h) := by
        rw [← hT_eq]; dsimp only [U]; field_simp [hh.ne']; ring
      linarith [hlo, hrew]
    exact ⟨by linarith [hα1_b.2], by linarith [hα2_b.1]⟩
  · have hT_eq : h * T = r := by dsimp only [T]; rw [abs_of_pos hr_pos]; field_simp [hh.ne']
    have hv : |h| = h := abs_of_pos hh
    have hup := similarityValueFun_sub_le_of_isOptimal_const_self (v := h) (η := ε / 4 * h)
      hlam hT.le hL hL_ge hΘ hΘ_bdd hopt fun t ht ↦ by
        linarith [(abs_le.1 (hΘ_ball _ (hseg hv t ht).1)).1]
    have hlo := le_similarityValueFun_sub_of_isOptimal_const_self (v := h) (η := ε / 4 * h)
      hlam hT.le hL hL_ge hΘ hΘ_bdd hopt fun t ht ↦ by
        linarith [(abs_le.1 (hΘ_ball _ (hseg hv t ht).2)).1]
    rw [hT_eq, hα1_eq] at hup; rw [hT_eq, hα2_eq] at hlo
    have hupper : (V (s₀ + r) - V s₀) / r ≤ α₁ * U := by
      rw [div_le_iff₀ hr_pos]
      have hrew : α₁ * U * r = α₁ * T * (L (c + h) - L c + ε / 4 * h) := by
        rw [← hT_eq]; dsimp only [U]; field_simp [hh.ne']
      linarith [hup, hrew]
    have hlower : α₂ * W ≤ (V (s₀ + r) - V s₀) / r := by
      rw [le_div_iff₀ hr_pos]
      have hrew : α₂ * W * r = α₂ * T * (L c - L (c - h) - ε / 4 * h) := by
        rw [← hT_eq]; dsimp only [W]; field_simp [hh.ne']
      linarith [hlo, hrew]
    exact ⟨by linarith [hα2_b.2], by linarith [hα1_b.1]⟩

/-- Explicit derivative identity at an optimal equilibrium point: `deriv V s₀ = deriv L c`. -/
theorem deriv_similarityValueFun_of_isOptimal_const_self {lam M C_L c s₀ : ℝ}
    (hlam : 0 < lam) {L Θ : ℝ → ℝ} (hL : Continuous L) (hL_ge : ∀ a : ℝ, C_L ≤ L a)
    (hL_diff : DifferentiableAt ℝ L c) (hΘ : Continuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M)
    (hopt : IsOptimalSimilarityControl lam c s₀ L Θ (Function.const ℝ c)) :
    deriv (fun s : ℝ ↦ similarityValueFun lam c s L Θ) s₀ = deriv L c :=
  (hasDerivAt_similarityValueFun_of_isOptimal_const_self hlam hL hL_ge hL_diff hΘ hΘ_bdd hopt).deriv

end OptimalEquilibriumDeriv

/-! ### Evolutive and finite-horizon Bellman viscosity solutions -/

section EvolutiveDefs

/-- Crandall–Lions viscosity subsolution of `λ u - ∂_t u - H(∂_x u) = θ` on `(0, ∞) × ℝ`. -/
def IsEvolutiveBellmanViscositySubsol (lam : ℝ) (H : ℝ → ℝ) (θ V : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry V) (Ioi (0 : ℝ) ×ˢ univ) ∧
    ∀ (t₀ x₀ : ℝ), 0 < t₀ → ∀ (φ : ℝ × ℝ → ℝ), DifferentiableAt ℝ φ (t₀, x₀) →
      IsLocalMax (fun p : ℝ × ℝ ↦ V p.1 p.2 - φ p) (t₀, x₀) →
        lam * V t₀ x₀ - fderiv ℝ φ (t₀, x₀) (1, 0) - H (fderiv ℝ φ (t₀, x₀) (0, 1)) ≤ θ t₀ x₀

theorem isEvolutiveBellmanViscositySubsol_def (lam : ℝ) (H : ℝ → ℝ) (θ V : ℝ → ℝ → ℝ) :
    IsEvolutiveBellmanViscositySubsol lam H θ V =
      (ContinuousOn (Function.uncurry V) (Ioi (0 : ℝ) ×ˢ univ) ∧
        ∀ (t₀ x₀ : ℝ), 0 < t₀ → ∀ (φ : ℝ × ℝ → ℝ), DifferentiableAt ℝ φ (t₀, x₀) →
          IsLocalMax (fun p : ℝ × ℝ ↦ V p.1 p.2 - φ p) (t₀, x₀) →
            lam * V t₀ x₀ - fderiv ℝ φ (t₀, x₀) (1, 0) -
              H (fderiv ℝ φ (t₀, x₀) (0, 1)) ≤ θ t₀ x₀) := rfl

@[simp, grind =]
theorem isEvolutiveBellmanViscositySubsol_iff {lam : ℝ} {H : ℝ → ℝ} {θ V : ℝ → ℝ → ℝ} :
    IsEvolutiveBellmanViscositySubsol lam H θ V ↔
      ContinuousOn (Function.uncurry V) (Ioi (0 : ℝ) ×ˢ univ) ∧
        ∀ (t₀ x₀ : ℝ), 0 < t₀ → ∀ (φ : ℝ × ℝ → ℝ), DifferentiableAt ℝ φ (t₀, x₀) →
          IsLocalMax (fun p : ℝ × ℝ ↦ V p.1 p.2 - φ p) (t₀, x₀) →
            lam * V t₀ x₀ - fderiv ℝ φ (t₀, x₀) (1, 0) -
              H (fderiv ℝ φ (t₀, x₀) (0, 1)) ≤ θ t₀ x₀ := Iff.rfl

/-- Crandall–Lions viscosity supersolution of `λ u - ∂_t u - H(∂_x u) = θ` on `(0, ∞) × ℝ`. -/
def IsEvolutiveBellmanViscositySupersol (lam : ℝ) (H : ℝ → ℝ) (θ V : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry V) (Ioi (0 : ℝ) ×ˢ univ) ∧
    ∀ (t₀ x₀ : ℝ), 0 < t₀ → ∀ (φ : ℝ × ℝ → ℝ), DifferentiableAt ℝ φ (t₀, x₀) →
      IsLocalMin (fun p : ℝ × ℝ ↦ V p.1 p.2 - φ p) (t₀, x₀) →
        θ t₀ x₀ ≤ lam * V t₀ x₀ - fderiv ℝ φ (t₀, x₀) (1, 0) - H (fderiv ℝ φ (t₀, x₀) (0, 1))

theorem isEvolutiveBellmanViscositySupersol_def (lam : ℝ) (H : ℝ → ℝ) (θ V : ℝ → ℝ → ℝ) :
    IsEvolutiveBellmanViscositySupersol lam H θ V =
      (ContinuousOn (Function.uncurry V) (Ioi (0 : ℝ) ×ˢ univ) ∧
        ∀ (t₀ x₀ : ℝ), 0 < t₀ → ∀ (φ : ℝ × ℝ → ℝ), DifferentiableAt ℝ φ (t₀, x₀) →
          IsLocalMin (fun p : ℝ × ℝ ↦ V p.1 p.2 - φ p) (t₀, x₀) →
            θ t₀ x₀ ≤ lam * V t₀ x₀ - fderiv ℝ φ (t₀, x₀) (1, 0) -
              H (fderiv ℝ φ (t₀, x₀) (0, 1))) := rfl

@[simp, grind =]
theorem isEvolutiveBellmanViscositySupersol_iff {lam : ℝ} {H : ℝ → ℝ} {θ V : ℝ → ℝ → ℝ} :
    IsEvolutiveBellmanViscositySupersol lam H θ V ↔
      ContinuousOn (Function.uncurry V) (Ioi (0 : ℝ) ×ˢ univ) ∧
        ∀ (t₀ x₀ : ℝ), 0 < t₀ → ∀ (φ : ℝ × ℝ → ℝ), DifferentiableAt ℝ φ (t₀, x₀) →
          IsLocalMin (fun p : ℝ × ℝ ↦ V p.1 p.2 - φ p) (t₀, x₀) →
            θ t₀ x₀ ≤ lam * V t₀ x₀ - fderiv ℝ φ (t₀, x₀) (1, 0) -
              H (fderiv ℝ φ (t₀, x₀) (0, 1)) := Iff.rfl

/-- Crandall–Lions viscosity solution of `λ u - ∂_t u - H(∂_x u) = θ` on `(0, ∞) × ℝ`. -/
def IsEvolutiveBellmanViscositySol (lam : ℝ) (H : ℝ → ℝ) (θ V : ℝ → ℝ → ℝ) : Prop :=
  IsEvolutiveBellmanViscositySubsol lam H θ V ∧ IsEvolutiveBellmanViscositySupersol lam H θ V

theorem isEvolutiveBellmanViscositySol_def (lam : ℝ) (H : ℝ → ℝ) (θ V : ℝ → ℝ → ℝ) :
    IsEvolutiveBellmanViscositySol lam H θ V =
      (IsEvolutiveBellmanViscositySubsol lam H θ V ∧
        IsEvolutiveBellmanViscositySupersol lam H θ V) := rfl

@[simp, grind =]
theorem isEvolutiveBellmanViscositySol_iff {lam : ℝ} {H : ℝ → ℝ} {θ V : ℝ → ℝ → ℝ} :
    IsEvolutiveBellmanViscositySol lam H θ V ↔
      IsEvolutiveBellmanViscositySubsol lam H θ V ∧
        IsEvolutiveBellmanViscositySupersol lam H θ V := Iff.rfl

/-- Negation duality between evolutive viscosity supersolutions and subsolutions. -/
theorem isEvolutiveBellmanViscositySupersol_iff_subsol_neg {lam : ℝ} {H : ℝ → ℝ}
    {θ V : ℝ → ℝ → ℝ} :
    IsEvolutiveBellmanViscositySupersol lam H θ V ↔
      IsEvolutiveBellmanViscositySubsol lam (fun p ↦ -H (-p))
        (fun t x ↦ -θ t x) (fun t x ↦ -V t x) := by
  rw [isEvolutiveBellmanViscositySupersol_iff, isEvolutiveBellmanViscositySubsol_iff]
  have hunc : Function.uncurry (fun t x ↦ -V t x) = fun p : ℝ × ℝ ↦ -Function.uncurry V p := rfl
  refine ⟨fun ⟨hV, hge⟩ ↦ ⟨hunc ▸ hV.neg, fun t₀ x₀ ht φ hφ hmax ↦ ?_⟩,
    fun ⟨hV, hle⟩ ↦ ⟨by convert hV.neg using 1; ext p; simp [Function.uncurry],
      fun t₀ x₀ ht φ hφ hmin ↦ ?_⟩⟩
  · have hmin : IsLocalMin (fun p : ℝ × ℝ ↦ V p.1 p.2 - (-φ p)) (t₀, x₀) := by
      filter_upwards [hmax.neg] with p hp; linarith
    have hd : fderiv ℝ (fun p : ℝ × ℝ ↦ -φ p) (t₀, x₀) = -fderiv ℝ φ (t₀, x₀) :=
      hφ.hasFDerivAt.neg.fderiv
    have h := hge t₀ x₀ ht (fun p ↦ -φ p) hφ.neg hmin
    rw [hd] at h; simp only [neg_apply] at h; linarith
  · have hmax : IsLocalMax (fun p : ℝ × ℝ ↦ -V p.1 p.2 - (-φ p)) (t₀, x₀) := by
      filter_upwards [hmin.neg] with p hp; linarith
    have hd : fderiv ℝ (fun p : ℝ × ℝ ↦ -φ p) (t₀, x₀) = -fderiv ℝ φ (t₀, x₀) :=
      hφ.hasFDerivAt.neg.fderiv
    have h := hle t₀ x₀ ht (fun p ↦ -φ p) hφ.neg hmax
    rw [hd] at h; simp only [neg_apply, neg_neg] at h; linarith

/-- Finite-horizon viscosity subsolution of `λ u - ∂_t u - H(∂_x u) = θ` on `(0, T) × ℝ`. -/
def IsFiniteHorizonBellmanSubsol (T lam : ℝ) (H : ℝ → ℝ) (θ V : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry V) (Ioo (0 : ℝ) T ×ˢ univ) ∧
    ∀ (t₀ x₀ : ℝ), t₀ ∈ Ioo (0 : ℝ) T → ∀ (φ : ℝ × ℝ → ℝ), DifferentiableAt ℝ φ (t₀, x₀) →
      IsLocalMax (fun p : ℝ × ℝ ↦ V p.1 p.2 - φ p) (t₀, x₀) →
        lam * V t₀ x₀ - fderiv ℝ φ (t₀, x₀) (1, 0) - H (fderiv ℝ φ (t₀, x₀) (0, 1)) ≤ θ t₀ x₀

theorem isFiniteHorizonBellmanSubsol_def (T lam : ℝ) (H : ℝ → ℝ) (θ V : ℝ → ℝ → ℝ) :
    IsFiniteHorizonBellmanSubsol T lam H θ V =
      (ContinuousOn (Function.uncurry V) (Ioo (0 : ℝ) T ×ˢ univ) ∧
        ∀ (t₀ x₀ : ℝ), t₀ ∈ Ioo (0 : ℝ) T → ∀ (φ : ℝ × ℝ → ℝ), DifferentiableAt ℝ φ (t₀, x₀) →
          IsLocalMax (fun p : ℝ × ℝ ↦ V p.1 p.2 - φ p) (t₀, x₀) →
            lam * V t₀ x₀ - fderiv ℝ φ (t₀, x₀) (1, 0) -
              H (fderiv ℝ φ (t₀, x₀) (0, 1)) ≤ θ t₀ x₀) := rfl

@[simp, grind =]
theorem isFiniteHorizonBellmanSubsol_iff {T lam : ℝ} {H : ℝ → ℝ} {θ V : ℝ → ℝ → ℝ} :
    IsFiniteHorizonBellmanSubsol T lam H θ V ↔
      ContinuousOn (Function.uncurry V) (Ioo (0 : ℝ) T ×ˢ univ) ∧
        ∀ (t₀ x₀ : ℝ), t₀ ∈ Ioo (0 : ℝ) T → ∀ (φ : ℝ × ℝ → ℝ), DifferentiableAt ℝ φ (t₀, x₀) →
          IsLocalMax (fun p : ℝ × ℝ ↦ V p.1 p.2 - φ p) (t₀, x₀) →
            lam * V t₀ x₀ - fderiv ℝ φ (t₀, x₀) (1, 0) -
              H (fderiv ℝ φ (t₀, x₀) (0, 1)) ≤ θ t₀ x₀ := Iff.rfl

/-- Finite-horizon viscosity supersolution of `λ u - ∂_t u - H(∂_x u) = θ` on `(0, T) × ℝ`. -/
def IsFiniteHorizonBellmanSupersol (T lam : ℝ) (H : ℝ → ℝ) (θ V : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry V) (Ioo (0 : ℝ) T ×ˢ univ) ∧
    ∀ (t₀ x₀ : ℝ), t₀ ∈ Ioo (0 : ℝ) T → ∀ (φ : ℝ × ℝ → ℝ), DifferentiableAt ℝ φ (t₀, x₀) →
      IsLocalMin (fun p : ℝ × ℝ ↦ V p.1 p.2 - φ p) (t₀, x₀) →
        θ t₀ x₀ ≤ lam * V t₀ x₀ - fderiv ℝ φ (t₀, x₀) (1, 0) - H (fderiv ℝ φ (t₀, x₀) (0, 1))

theorem isFiniteHorizonBellmanSupersol_def (T lam : ℝ) (H : ℝ → ℝ) (θ V : ℝ → ℝ → ℝ) :
    IsFiniteHorizonBellmanSupersol T lam H θ V =
      (ContinuousOn (Function.uncurry V) (Ioo (0 : ℝ) T ×ˢ univ) ∧
        ∀ (t₀ x₀ : ℝ), t₀ ∈ Ioo (0 : ℝ) T → ∀ (φ : ℝ × ℝ → ℝ), DifferentiableAt ℝ φ (t₀, x₀) →
          IsLocalMin (fun p : ℝ × ℝ ↦ V p.1 p.2 - φ p) (t₀, x₀) →
            θ t₀ x₀ ≤ lam * V t₀ x₀ - fderiv ℝ φ (t₀, x₀) (1, 0) -
              H (fderiv ℝ φ (t₀, x₀) (0, 1))) := rfl

@[simp, grind =]
theorem isFiniteHorizonBellmanSupersol_iff {T lam : ℝ} {H : ℝ → ℝ} {θ V : ℝ → ℝ → ℝ} :
    IsFiniteHorizonBellmanSupersol T lam H θ V ↔
      ContinuousOn (Function.uncurry V) (Ioo (0 : ℝ) T ×ˢ univ) ∧
        ∀ (t₀ x₀ : ℝ), t₀ ∈ Ioo (0 : ℝ) T → ∀ (φ : ℝ × ℝ → ℝ), DifferentiableAt ℝ φ (t₀, x₀) →
          IsLocalMin (fun p : ℝ × ℝ ↦ V p.1 p.2 - φ p) (t₀, x₀) →
            θ t₀ x₀ ≤ lam * V t₀ x₀ - fderiv ℝ φ (t₀, x₀) (1, 0) -
              H (fderiv ℝ φ (t₀, x₀) (0, 1)) := Iff.rfl

/-- Finite-horizon viscosity solution of `λ u - ∂_t u - H(∂_x u) = θ` on `(0, T) × ℝ`. -/
def IsFiniteHorizonBellmanSol (T lam : ℝ) (H : ℝ → ℝ) (θ V : ℝ → ℝ → ℝ) : Prop :=
  IsFiniteHorizonBellmanSubsol T lam H θ V ∧ IsFiniteHorizonBellmanSupersol T lam H θ V

theorem isFiniteHorizonBellmanSol_def (T lam : ℝ) (H : ℝ → ℝ) (θ V : ℝ → ℝ → ℝ) :
    IsFiniteHorizonBellmanSol T lam H θ V =
      (IsFiniteHorizonBellmanSubsol T lam H θ V ∧ IsFiniteHorizonBellmanSupersol T lam H θ V) := rfl

@[simp, grind =]
theorem isFiniteHorizonBellmanSol_iff {T lam : ℝ} {H : ℝ → ℝ} {θ V : ℝ → ℝ → ℝ} :
    IsFiniteHorizonBellmanSol T lam H θ V ↔
      IsFiniteHorizonBellmanSubsol T lam H θ V ∧ IsFiniteHorizonBellmanSupersol T lam H θ V :=
  Iff.rfl

/-- Restriction of an infinite-horizon evolutive viscosity subsolution to `(0, T) × ℝ`. -/
theorem IsEvolutiveBellmanViscositySubsol.toFiniteHorizon {lam : ℝ} {H : ℝ → ℝ} {θ V : ℝ → ℝ → ℝ}
    (h : IsEvolutiveBellmanViscositySubsol lam H θ V) (T : ℝ) :
    IsFiniteHorizonBellmanSubsol T lam H θ V :=
  ⟨h.1.mono (prod_mono Ioo_subset_Ioi_self Subset.rfl), fun t₀ x₀ ht ↦ h.2 t₀ x₀ ht.1⟩

/-- Restriction of an infinite-horizon evolutive viscosity supersolution to `(0, T) × ℝ`. -/
theorem IsEvolutiveBellmanViscositySupersol.toFiniteHorizon {lam : ℝ} {H : ℝ → ℝ} {θ V : ℝ → ℝ → ℝ}
    (h : IsEvolutiveBellmanViscositySupersol lam H θ V) (T : ℝ) :
    IsFiniteHorizonBellmanSupersol T lam H θ V :=
  ⟨h.1.mono (prod_mono Ioo_subset_Ioi_self Subset.rfl), fun t₀ x₀ ht ↦ h.2 t₀ x₀ ht.1⟩

/-- Restriction of an infinite-horizon evolutive viscosity solution to `(0, T) × ℝ`. -/
theorem IsEvolutiveBellmanViscositySol.toFiniteHorizon {lam : ℝ} {H : ℝ → ℝ} {θ V : ℝ → ℝ → ℝ}
    (h : IsEvolutiveBellmanViscositySol lam H θ V) (T : ℝ) :
    IsFiniteHorizonBellmanSol T lam H θ V :=
  ⟨h.1.toFiniteHorizon T, h.2.toFiniteHorizon T⟩

theorem isEvolutiveBellmanViscositySol_congr {lam : ℝ} {H : ℝ → ℝ} {θ₁ θ₂ V₁ V₂ : ℝ → ℝ → ℝ}
    (hθ : ∀ t x, θ₁ t x = θ₂ t x) (hV : ∀ t x, V₁ t x = V₂ t x) :
    IsEvolutiveBellmanViscositySol lam H θ₁ V₁ ↔ IsEvolutiveBellmanViscositySol lam H θ₂ V₂ := by
  have heqθ : θ₁ = θ₂ := funext fun t ↦ funext (hθ t)
  have heqV : V₁ = V₂ := funext fun t ↦ funext (hV t)
  subst heqθ; subst heqV; rfl

/-- Pointwise evolutive HJB equation at any `(t₀, x₀)` (`0 < t₀`) where `V` is differentiable. -/
theorem eq_of_isEvolutiveBellmanViscositySol_differentiableAt {lam t₀ x₀ : ℝ} {H : ℝ → ℝ}
    {θ V : ℝ → ℝ → ℝ} (hsol : IsEvolutiveBellmanViscositySol lam H θ V) (ht₀ : 0 < t₀)
    (hd : DifferentiableAt ℝ (Function.uncurry V) (t₀, x₀)) :
    lam * V t₀ x₀ - fderiv ℝ (Function.uncurry V) (t₀, x₀) (1, 0) -
      H (fderiv ℝ (Function.uncurry V) (t₀, x₀) (0, 1)) = θ t₀ x₀ := by
  have hzero : (fun p : ℝ × ℝ ↦ V p.1 p.2 - Function.uncurry V p) = fun _ ↦ 0 :=
    funext fun _ ↦ sub_self _
  exact le_antisymm (hsol.1.2 t₀ x₀ ht₀ _ hd (hzero ▸ isLocalMax_const))
    (hsol.2.2 t₀ x₀ ht₀ _ hd (hzero ▸ isLocalMin_const))

/-- Affine space-time functions `V(t, x) = a * t + p * x + q` solve the evolutive HJB equation for
the matching affine potential `θ(t, x) = lam * (a * t + p * x + q) - a - H p`. -/
theorem isEvolutiveBellmanViscositySol_affine (lam a p q : ℝ) (H : ℝ → ℝ) :
    IsEvolutiveBellmanViscositySol lam H (fun t x ↦ lam * (a * t + p * x + q) - a - H p)
      (fun t x ↦ a * t + p * x + q) := by
  let Llin : ℝ × ℝ →L[ℝ] ℝ :=
    a • ContinuousLinearMap.fst ℝ ℝ ℝ + p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfd : ∀ z : ℝ × ℝ, HasFDerivAt (fun w : ℝ × ℝ ↦ a * w.1 + p * w.2 + q) Llin z := fun z ↦ by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).const_smul a
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).const_smul p
    convert (h1.add h2).add_const q using 1
  have hcont : ContinuousOn (Function.uncurry fun t x ↦ a * t + p * x + q)
      (Ioi (0 : ℝ) ×ˢ univ) :=
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd) |>.add
      continuous_const).continuousOn
  have heq_fd : ∀ t₀ x₀ φ, DifferentiableAt ℝ φ (t₀, x₀) →
      fderiv ℝ (fun w : ℝ × ℝ ↦ a * w.1 + p * w.2 + q - φ w) (t₀, x₀) = 0 →
      fderiv ℝ φ (t₀, x₀) (1, 0) = a ∧ fderiv ℝ φ (t₀, x₀) (0, 1) = p := fun t₀ x₀ φ hφ h0 ↦ by
    have hfeq : fderiv ℝ φ (t₀, x₀) = Llin :=
      (sub_eq_zero.1 (((hfd (t₀, x₀)).sub hφ.hasFDerivAt).fderiv.symm.trans h0)).symm
    rw [hfeq]; simp [Llin]
  refine ⟨⟨hcont, fun t₀ x₀ _ φ hφ hmax ↦ ?_⟩, ⟨hcont, fun t₀ x₀ _ φ hφ hmin ↦ ?_⟩⟩
  · obtain ⟨h1, h2⟩ := heq_fd t₀ x₀ φ hφ hmax.fderiv_eq_zero; rw [h1, h2]
  · obtain ⟨h1, h2⟩ := heq_fd t₀ x₀ φ hφ hmin.fderiv_eq_zero; rw [h1, h2]

end EvolutiveDefs

/-! ### Moving-frame traveling-wave equivalence -/

section TravelingWaveBridge

private lemma fderiv_travelingWave_characteristic {c t₀ x₀ : ℝ} {φ : ℝ × ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ (t₀, x₀)) :
    HasDerivAt (fun r : ℝ ↦ φ (t₀ + r, x₀ + c * r))
      (fderiv ℝ φ (t₀, x₀) (1, 0) + c * fderiv ℝ φ (t₀, x₀) (0, 1)) 0 := by
  have h1 : HasDerivAt (fun r : ℝ ↦ t₀ + r) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add t₀
  have h2 : HasDerivAt (fun r : ℝ ↦ x₀ + c * r) c 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul c).const_add x₀
  have hφ0 : HasFDerivAt φ (fderiv ℝ φ (t₀, x₀)) (t₀ + 0, x₀ + c * 0) := by
    simpa only [add_zero, mul_zero] using hφ.hasFDerivAt
  have hpair : HasDerivAt (fun r : ℝ ↦ (t₀ + r, x₀ + c * r)) (1, c) 0 := h1.prodMk h2
  have hcomp := hφ0.comp_hasDerivAt (0 : ℝ) hpair
  have hlin : fderiv ℝ φ (t₀, x₀) (1, c) =
      fderiv ℝ φ (t₀, x₀) (1, 0) + c * fderiv ℝ φ (t₀, x₀) (0, 1) := by
    rw [show ((1 : ℝ), c) = (1, 0) + c • (0, 1) by ext <;> simp, map_add, map_smul, smul_eq_mul]
  rwa [hlin] at hcomp

private lemma hasDerivAt_slice_space {c t₀ x₀ : ℝ} {φ : ℝ × ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ (t₀, x₀)) :
    HasDerivAt (fun s : ℝ ↦ φ (t₀, s + c * t₀)) (fderiv ℝ φ (t₀, x₀) (0, 1)) (x₀ - c * t₀) := by
  have hpair : HasDerivAt (fun s : ℝ ↦ (t₀, s + c * t₀)) (0, 1) (x₀ - c * t₀) :=
    (hasDerivAt_const (x₀ - c * t₀) t₀).prodMk ((hasDerivAt_id' (x₀ - c * t₀)).add_const (c * t₀))
  have hφ0 : HasFDerivAt φ (fderiv ℝ φ (t₀, x₀)) (t₀, (x₀ - c * t₀) + c * t₀) := by
    simpa only [sub_add_cancel] using hφ.hasFDerivAt
  exact hφ0.comp_hasDerivAt (x₀ - c * t₀) hpair

private lemma hasFDerivAt_pullback_travelingWave {c s₀ : ℝ} {ψ : ℝ → ℝ}
    (hψ : DifferentiableAt ℝ ψ s₀) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ ψ (p.2 - c * p.1))
      (deriv ψ s₀ • (ContinuousLinearMap.snd ℝ ℝ ℝ - c • ContinuousLinearMap.fst ℝ ℝ ℝ))
      (1, s₀ + c) := by
  have hlin : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 - c * p.1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ - c • ContinuousLinearMap.fst ℝ ℝ ℝ) (1, s₀ + c) := by
    have h1 := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((1 : ℝ), s₀ + c))
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((1 : ℝ), s₀ + c))).const_smul c
    convert h1.sub h2 using 1
  have hψ0 : HasDerivAt ψ (deriv ψ s₀) ((s₀ + c) - c * 1) := by
    simpa only [mul_one, add_sub_cancel_right] using hψ.hasDerivAt
  change HasFDerivAt (ψ ∘ fun p : ℝ × ℝ ↦ p.2 - c * p.1) _ _
  simpa only [ContinuousLinearMap.smul_comp] using hψ0.comp_hasFDerivAt ((1 : ℝ), s₀ + c) hlin

private lemma continuousOn_travelingWave_iff {c : ℝ} {V : ℝ → ℝ} :
    ContinuousOn (Function.uncurry fun t x ↦ V (x - c * t)) (Ioi (0 : ℝ) ×ˢ univ) ↔
      Continuous V := by
  constructor
  · intro hcont
    have hmap : Continuous (fun s : ℝ ↦ ((1 : ℝ), s + c)) :=
      continuous_const.prodMk (continuous_id.add continuous_const)
    have hcomp' : ContinuousOn (fun s : ℝ ↦ V ((s + c) - c * 1)) univ :=
      hcont.comp hmap.continuousOn fun _ _ ↦ ⟨zero_lt_one, mem_univ _⟩
    rw [continuousOn_univ] at hcomp'
    simpa only [mul_one, add_sub_cancel_right] using hcomp'
  · intro hV
    exact (hV.comp (continuous_snd.sub (continuous_const.mul continuous_fst))).continuousOn

/-- Moving-frame traveling-wave equivalence for viscosity **subsolutions**:
`V_tw(t, x) = V(x - c t)` is an evolutive Bellman viscosity subsolution of
`λ u - ∂_t u - H(∂_x u) = Θ(x - c t)` iff `V` is a stationary Bellman viscosity subsolution of
`λ V + c V' - H(V') = Θ`. -/
theorem isEvolutiveBellmanViscositySubsol_travelingWave_iff {lam c : ℝ} {H Θ V : ℝ → ℝ} :
    IsEvolutiveBellmanViscositySubsol lam H (fun t x ↦ Θ (x - c * t))
        (fun t x ↦ V (x - c * t)) ↔
      IsBellmanViscositySubsol lam c H Θ V := by
  rw [isEvolutiveBellmanViscositySubsol_iff, isBellmanViscositySubsol_iff,
    continuousOn_travelingWave_iff]
  constructor
  · rintro ⟨hV, hev⟩
    refine ⟨hV, fun s₀ ψ hψ hmax ↦ ?_⟩
    let φ : ℝ × ℝ → ℝ := fun p ↦ ψ (p.2 - c * p.1)
    have hfd := hasFDerivAt_pullback_travelingWave (c := c) hψ
    have hmax_p : IsLocalMax (fun p : ℝ × ℝ ↦ V (p.2 - c * p.1) - φ p) (1, s₀ + c) := by
      have htend : Tendsto (fun p : ℝ × ℝ ↦ p.2 - c * p.1) (𝓝 (1, s₀ + c)) (𝓝 s₀) := by
        have hc : Continuous (fun p : ℝ × ℝ ↦ p.2 - c * p.1) :=
          continuous_snd.sub (continuous_const.mul continuous_fst)
        simpa only [mul_one, add_sub_cancel_right] using
          (hc.continuousAt (x := ((1 : ℝ), s₀ + c))).tendsto
      change ∀ᶠ p : ℝ × ℝ in 𝓝 (1, s₀ + c),
        V (p.2 - c * p.1) - φ p ≤ V ((s₀ + c) - c * 1) - φ (1, s₀ + c)
      filter_upwards [htend.eventually hmax] with p hp
      simpa only [φ, mul_one, add_sub_cancel_right] using hp
    have hineq := hev 1 (s₀ + c) zero_lt_one φ hfd.differentiableAt hmax_p
    rw [mul_one, add_sub_cancel_right, hfd.fderiv] at hineq
    have hf1 : (deriv ψ s₀ • (ContinuousLinearMap.snd ℝ ℝ ℝ -
        c • ContinuousLinearMap.fst ℝ ℝ ℝ)) (1, 0) = -(c * deriv ψ s₀) := by simp; ring
    have hf2 : (deriv ψ s₀ • (ContinuousLinearMap.snd ℝ ℝ ℝ -
        c • ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, 1) = deriv ψ s₀ := by simp
    rw [hf1, hf2] at hineq; linarith
  · rintro ⟨hV, hst⟩
    refine ⟨hV, fun t₀ x₀ _ φ hφ hmax ↦ ?_⟩
    have hchar_d := fderiv_travelingWave_characteristic (c := c) hφ
    have hchar_max : IsLocalMax (fun r : ℝ ↦ V (x₀ - c * t₀) - φ (t₀ + r, x₀ + c * r)) 0 := by
      have htend : Tendsto (fun r : ℝ ↦ (t₀ + r, x₀ + c * r)) (𝓝 (0 : ℝ)) (𝓝 (t₀, x₀)) := by
        have hc : Continuous (fun r : ℝ ↦ (t₀ + r, x₀ + c * r)) :=
          (continuous_const.add continuous_id).prodMk
            (continuous_const.add (continuous_const.mul continuous_id))
        simpa only [add_zero, mul_zero] using hc.continuousAt (x := (0 : ℝ)).tendsto
      change ∀ᶠ r : ℝ in 𝓝 (0 : ℝ),
        V (x₀ - c * t₀) - φ (t₀ + r, x₀ + c * r) ≤ V (x₀ - c * t₀) - φ (t₀ + 0, x₀ + c * 0)
      filter_upwards [htend.eventually hmax] with r hr
      have hinv : x₀ + c * r - c * (t₀ + r) = x₀ - c * t₀ := by ring
      simpa only [hinv, add_zero, mul_zero] using hr
    have hchar_min : IsLocalMin (fun r : ℝ ↦ φ (t₀ + r, x₀ + c * r)) 0 := by
      filter_upwards [hchar_max.neg] with r hr; linarith
    have hchar_zero : fderiv ℝ φ (t₀, x₀) (1, 0) + c * fderiv ℝ φ (t₀, x₀) (0, 1) = 0 :=
      hchar_d.deriv.symm.trans hchar_min.deriv_eq_zero
    let ψ : ℝ → ℝ := fun s ↦ φ (t₀, s + c * t₀)
    have hψ_d := hasDerivAt_slice_space (c := c) hφ
    have hψ_max : IsLocalMax (fun s : ℝ ↦ V s - ψ s) (x₀ - c * t₀) := by
      have htend : Tendsto (fun s : ℝ ↦ (t₀, s + c * t₀)) (𝓝 (x₀ - c * t₀)) (𝓝 (t₀, x₀)) := by
        have hc : Continuous (fun s : ℝ ↦ (t₀, s + c * t₀)) :=
          continuous_const.prodMk (continuous_id.add continuous_const)
        simpa only [sub_add_cancel] using hc.continuousAt (x := x₀ - c * t₀).tendsto
      change ∀ᶠ s : ℝ in 𝓝 (x₀ - c * t₀),
        V s - ψ s ≤ V (x₀ - c * t₀) - ψ (x₀ - c * t₀)
      filter_upwards [htend.eventually hmax] with s hs
      simpa only [ψ, add_sub_cancel_right, sub_add_cancel] using hs
    have hst_ineq := hst (x₀ - c * t₀) ψ hψ_d.differentiableAt hψ_max
    rw [hψ_d.deriv] at hst_ineq; linarith

/-- Moving-frame traveling-wave equivalence for viscosity **supersolutions**
(via negation duality). -/
theorem isEvolutiveBellmanViscositySupersol_travelingWave_iff {lam c : ℝ} {H Θ V : ℝ → ℝ} :
    IsEvolutiveBellmanViscositySupersol lam H (fun t x ↦ Θ (x - c * t))
        (fun t x ↦ V (x - c * t)) ↔
      IsBellmanViscositySupersol lam c H Θ V := by
  rw [isEvolutiveBellmanViscositySupersol_iff_subsol_neg,
    isBellmanViscositySupersol_iff_subsol_neg]
  exact isEvolutiveBellmanViscositySubsol_travelingWave_iff (lam := lam) (c := c)
    (H := fun p ↦ -H (-p)) (Θ := fun s ↦ -Θ s) (V := fun s ↦ -V s)

/-- Moving-frame traveling-wave equivalence for viscosity **solutions**. -/
theorem isEvolutiveBellmanViscositySol_travelingWave_iff {lam c : ℝ} {H Θ V : ℝ → ℝ} :
    IsEvolutiveBellmanViscositySol lam H (fun t x ↦ Θ (x - c * t))
        (fun t x ↦ V (x - c * t)) ↔
      IsBellmanViscositySol lam c H Θ V := by
  rw [isEvolutiveBellmanViscositySol_iff, isBellmanViscositySol_iff,
    isEvolutiveBellmanViscositySubsol_travelingWave_iff,
    isEvolutiveBellmanViscositySupersol_travelingWave_iff]

/-- The fixed-frame infinite-horizon discounted value function `discountedValueFun` for a
traveling-wave potential `θ(t, x) = Θ(x - c t)` is an evolutive Crandall–Lions viscosity solution
of `λ u - ∂_t u - H(∂_x u) = θ` on `(0, ∞) × ℝ`. -/
theorem isEvolutiveBellmanViscositySol_discountedValueFun_travelingWave {lam M : ℝ}
    (hlam : 0 < lam) {L Θ : ℝ → ℝ} (hL : TauCeti.IsStrictlyConvexSuperlinearLagrangian L)
    (hΘ_uc : UniformContinuous Θ) (hΘ_bdd : ∀ s : ℝ, |Θ s| ≤ M) (c : ℝ) :
    IsEvolutiveBellmanViscositySol lam (TauCeti.scalarLegendre L) (fun t x ↦ Θ (x - c * t))
      (fun t x ↦ discountedValueFun lam t x L (fun t' x' ↦ Θ (x' - c * t'))) :=
  (isEvolutiveBellmanViscositySol_congr (fun _ _ ↦ rfl) fun t x ↦
    (discountedValueFun_travelingWave lam c t x L Θ).symm).1 <|
    isEvolutiveBellmanViscositySol_travelingWave_iff.2
      (isBellmanViscositySol_similarityValueFun hlam hL hΘ_uc hΘ_bdd c)

end TravelingWaveBridge

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- Positive witness: `V ≡ 1 / lam` solves `λ V + c V' - (V')^2 / 2 = 1` on `ℝ`. -/
theorem isBellmanViscositySol_const_inv_half_sq {lam : ℝ} (hlam : lam ≠ 0) (c : ℝ) :
    IsBellmanViscositySol lam c (fun p : ℝ ↦ p ^ 2 / 2) (Function.const ℝ 1)
      (Function.const ℝ (1 / lam)) := by
  refine (isBellmanViscositySol_congr (fun _ ↦ rfl) (fun _ ↦ ?_) (fun _ ↦ rfl)).1
    (isBellmanViscositySol_const lam c (1 / lam) (fun p : ℝ ↦ p ^ 2 / 2))
  simp only [Function.const_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero]; field_simp [hlam]

/-- Negative witness: `V ≡ 0` is NOT a stationary supersolution for `Θ ≡ 1`, `H(p) = p ^ 2 / 2`. -/
theorem not_isBellmanViscositySupersol_zero_const_one (lam c : ℝ) :
    ¬ IsBellmanViscositySupersol lam c (fun p : ℝ ↦ p ^ 2 / 2) (Function.const ℝ 1)
        (Function.const ℝ 0) := fun h ↦ by
  have hge := ge_of_isBellmanViscositySupersol_hasDerivAt h (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simp only [Function.const_apply, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, sub_zero] at hge; linarith

/-- Negative witness: `V ≡ 2 / lam` is NOT a stationary subsolution for `Θ ≡ 1`,
`H(p) = p ^ 2 / 2`, and `lam ≠ 0`. -/
theorem not_isBellmanViscositySubsol_two_div_const_one {lam : ℝ} (hlam : lam ≠ 0) (c : ℝ) :
    ¬ IsBellmanViscositySubsol lam c (fun p : ℝ ↦ p ^ 2 / 2) (Function.const ℝ 1)
        (Function.const ℝ (2 / lam)) := fun h ↦ by
  have hle := le_of_isBellmanViscositySubsol_hasDerivAt h (hasDerivAt_const (0 : ℝ) (2 / lam))
  simp only [Function.const_apply, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, sub_zero] at hle
  rw [mul_div_cancel₀ 2 hlam] at hle; linarith

/-- Non-vacuity & separation witness for `IsBellmanViscositySubsol`. -/
theorem exists_isBellmanViscositySubsol_and_not {lam : ℝ} (hlam : lam ≠ 0) (c : ℝ) :
    ∃ V₁ V₂ : ℝ → ℝ,
      IsBellmanViscositySubsol lam c (fun p : ℝ ↦ p ^ 2 / 2) (Function.const ℝ 1) V₁ ∧
      ¬ IsBellmanViscositySubsol lam c (fun p : ℝ ↦ p ^ 2 / 2) (Function.const ℝ 1) V₂ :=
  ⟨Function.const ℝ (1 / lam), Function.const ℝ (2 / lam),
    (isBellmanViscositySol_const_inv_half_sq hlam c).subsol,
    not_isBellmanViscositySubsol_two_div_const_one hlam c⟩

/-- Non-vacuity & separation witness for `IsBellmanViscositySupersol`. -/
theorem exists_isBellmanViscositySupersol_and_not {lam : ℝ} (hlam : lam ≠ 0) (c : ℝ) :
    ∃ V₁ V₂ : ℝ → ℝ,
      IsBellmanViscositySupersol lam c (fun p : ℝ ↦ p ^ 2 / 2) (Function.const ℝ 1) V₁ ∧
      ¬ IsBellmanViscositySupersol lam c (fun p : ℝ ↦ p ^ 2 / 2) (Function.const ℝ 1) V₂ :=
  ⟨Function.const ℝ (1 / lam), Function.const ℝ 0,
    (isBellmanViscositySol_const_inv_half_sq hlam c).supersol,
    not_isBellmanViscositySupersol_zero_const_one lam c⟩

/-- Non-vacuity & separation witness for `IsBellmanViscositySol`. -/
theorem exists_isBellmanViscositySol_and_not {lam : ℝ} (hlam : lam ≠ 0) (c : ℝ) :
    ∃ V₁ V₂ : ℝ → ℝ,
      IsBellmanViscositySol lam c (fun p : ℝ ↦ p ^ 2 / 2) (Function.const ℝ 1) V₁ ∧
      ¬ IsBellmanViscositySol lam c (fun p : ℝ ↦ p ^ 2 / 2) (Function.const ℝ 1) V₂ :=
  ⟨Function.const ℝ (1 / lam), Function.const ℝ 0,
    isBellmanViscositySol_const_inv_half_sq hlam c,
    fun h ↦ not_isBellmanViscositySupersol_zero_const_one lam c h.supersol⟩

/-- Positive witness for `IsEvolutiveBellmanViscositySol`: constant `1 / lam` solves
`λ u - ∂_t u - (∂_x u)^2 / 2 = 1` on `(0, ∞) × ℝ`. -/
theorem isEvolutiveBellmanViscositySol_const_inv_half_sq {lam : ℝ} (hlam : lam ≠ 0) :
    IsEvolutiveBellmanViscositySol lam (fun p : ℝ ↦ p ^ 2 / 2)
      (fun _ _ ↦ 1) (fun _ _ ↦ 1 / lam) :=
  isEvolutiveBellmanViscositySol_travelingWave_iff (c := 0).2
    (isBellmanViscositySol_const_inv_half_sq hlam 0)

/-- Non-vacuity & separation witness for `IsEvolutiveBellmanViscositySol`. -/
theorem exists_isEvolutiveBellmanViscositySol_and_not {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ V₁ V₂ : ℝ → ℝ → ℝ,
      IsEvolutiveBellmanViscositySol lam (fun p : ℝ ↦ p ^ 2 / 2) (fun _ _ ↦ 1) V₁ ∧
      ¬ IsEvolutiveBellmanViscositySol lam (fun p : ℝ ↦ p ^ 2 / 2) (fun _ _ ↦ 1) V₂ :=
  ⟨fun _ _ ↦ 1 / lam, fun _ _ ↦ 0, isEvolutiveBellmanViscositySol_const_inv_half_sq hlam,
    fun h ↦ not_isBellmanViscositySupersol_zero_const_one lam 0
      (isEvolutiveBellmanViscositySol_travelingWave_iff (c := 0).1 h).supersol⟩

/-- Non-vacuity & separation witness for `IsFiniteHorizonBellmanSol` on `(0, T) × ℝ` (`0 < T`). -/
theorem exists_isFiniteHorizonBellmanSol_and_not {T lam : ℝ} (hT : 0 < T) (hlam : lam ≠ 0) :
    ∃ V₁ V₂ : ℝ → ℝ → ℝ,
      IsFiniteHorizonBellmanSol T lam (fun p : ℝ ↦ p ^ 2 / 2) (fun _ _ ↦ 1) V₁ ∧
      ¬ IsFiniteHorizonBellmanSol T lam (fun p : ℝ ↦ p ^ 2 / 2) (fun _ _ ↦ 1) V₂ := by
  refine ⟨fun _ _ ↦ 1 / lam, fun _ _ ↦ 0,
    (isEvolutiveBellmanViscositySol_const_inv_half_sq hlam).toFiniteHorizon T, fun h ↦ ?_⟩
  have hmin : IsLocalMin (fun p : ℝ × ℝ ↦ (0 : ℝ) - (0 : ℝ)) (T / 2, 0) := by
    simp only [sub_self]; exact isLocalMin_const
  have hge := h.2.2 (T / 2) 0 ⟨by positivity, by linarith⟩ (fun _ : ℝ × ℝ ↦ (0 : ℝ))
    (differentiableAt_const (0 : ℝ)) hmin
  have hfd0 : fderiv ℝ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (T / 2, 0) = 0 :=
    (hasFDerivAt_const (0 : ℝ) (T / 2, 0)).fderiv
  rw [hfd0] at hge
  simp only [zero_apply, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hge
  linarith

end Witnesses

end TauCeti.PDE
