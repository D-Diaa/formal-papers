/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.Nonconvex.QuasarConvexGrowth
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Nonconvex Optimization Growth, Dissipativity, and Local Self-Concordance Conditions

Nonconvex and smooth optimization growth, dissipativity, Kurdyka–Łojasiewicz, and Bach local
self-concordance conditions on real inner product, normed, and seminormed spaces:

1. **Restricted secant inequality (`RSI`)**: `Optimization.IsRestrictedSecant`, together with
   Fermat stationarity at the minimizer, inner-product gradient lower bounds, and minimizer
   uniqueness.
2. **Unique quasar-convexity**: `Optimization.IsQuasarConvexUnique`, together with conversions
   from strong convexity and unique-minimizer global convexity.
3. **Dissipativity and linear gradient growth**: `Optimization.IsDissipativeGrad`,
   `Optimization.HasLinearGrowthGrad`, and `Optimization.HasLipschitzObj`.
4. **Kurdyka–Łojasiewicz gap inequality**: `Optimization.IsKurdykaLojasiewiczGap`, including the
   exact square-root equivalence with `TauCeti.IsPolyakLojasiewicz`.
5. **Bach local self-concordance and decay factor**: `Optimization.IsBachLocalSelfConcordant`,
   automatic global convexity from the third-derivative bound, and `Optimization.bachDecayFactor`
   with its integral representation, bounds, and antitonicity.
6. **Implication graph, self-bounding transfer, and nonconvex witness**: bridges among strong
   convexity, `RSI`, unique quasar-convexity, `PL`, gradient Lipschitzness, objective
   Lipschitzness, linear gradient growth, dissipativity, and Kurdyka–Łojasiewicz gap bounds; the
   self-bounding transfer inequality; and the 1D nonconvex `RSI` witness
   `Optimization.nonconvexRsiWitness`.

## Main declarations

* `Optimization.IsRestrictedSecant`, `Optimization.isRestrictedSecant_def`,
  `Optimization.isRestrictedSecant_iff`, `Optimization.IsRestrictedSecant.pos`,
  `Optimization.IsRestrictedSecant.hasFDerivAt`, `Optimization.IsRestrictedSecant.isMinOn`,
  `Optimization.IsRestrictedSecant.ineq`, `Optimization.IsRestrictedSecant.grad_xStar_eq_zero`,
  `Optimization.IsRestrictedSecant.mul_norm_sq_le_inner_grad`,
  `Optimization.IsRestrictedSecant.unique_isMinOn`.
* `Optimization.IsQuasarConvexUnique`, `Optimization.isQuasarConvexUnique_def`,
  `Optimization.isQuasarConvexUnique_iff`, `Optimization.IsQuasarConvexUnique.isQuasarConvexAt`,
  `Optimization.IsQuasarConvexUnique.unique_isMinOn`,
  `Optimization.IsQuasarConvexUnique.gamma_pos`, `Optimization.IsQuasarConvexUnique.gamma_le_one`,
  `Optimization.IsQuasarConvexUnique.isMinOn`, `Optimization.IsQuasarConvexUnique.hasFDerivAt`,
  `Optimization.strongConvexOn_implies_isQuasarConvexUnique`,
  `Optimization.convexOn_implies_isQuasarConvexUnique`.
* `Optimization.IsDissipativeGrad`, `Optimization.isDissipativeGrad_def`,
  `Optimization.isDissipativeGrad_iff`, `Optimization.IsDissipativeGrad.a_pos`,
  `Optimization.IsDissipativeGrad.b_pos`, `Optimization.IsDissipativeGrad.ineq`.
* `Optimization.HasLinearGrowthGrad`, `Optimization.hasLinearGrowthGrad_def`,
  `Optimization.hasLinearGrowthGrad_iff`, `Optimization.HasLinearGrowthGrad.pos`,
  `Optimization.HasLinearGrowthGrad.norm_le`.
* `Optimization.HasLipschitzObj`, `Optimization.hasLipschitzObj_def`,
  `Optimization.hasLipschitzObj_iff`, `Optimization.HasLipschitzObj.pos`,
  `Optimization.HasLipschitzObj.abs_sub_le`.
* `Optimization.IsKurdykaLojasiewiczGap`, `Optimization.isKurdykaLojasiewiczGap_def`,
  `Optimization.isKurdykaLojasiewiczGap_iff`, `Optimization.IsKurdykaLojasiewiczGap.monotoneOn`,
  `Optimization.IsKurdykaLojasiewiczGap.apply_zero`, `Optimization.IsKurdykaLojasiewiczGap.pos`,
  `Optimization.IsKurdykaLojasiewiczGap.le_apply`,
  `Optimization.IsKurdykaLojasiewiczGap.phi_le_norm`,
  `Optimization.isPolyakLojasiewicz_iff_isKurdykaLojasiewiczGap_sqrt`.
* `Optimization.IsBachLocalSelfConcordant`, `Optimization.isBachLocalSelfConcordant_def`,
  `Optimization.isBachLocalSelfConcordant_iff`, `Optimization.IsBachLocalSelfConcordant.pos`,
  `Optimization.IsBachLocalSelfConcordant.contDiff`,
  `Optimization.IsBachLocalSelfConcordant.ineq`,
  `Optimization.IsBachLocalSelfConcordant.convexOn`.
* `Optimization.bachDecayFactor`, `Optimization.bachDecayFactor_def`,
  `Optimization.bachDecayFactor_apply`, `Optimization.bachDecayFactor_zero_right`,
  `Optimization.bachDecayFactor_pos`, `Optimization.bachDecayFactor_le_one`,
  `Optimization.bachDecayFactor_eq_integral`, `Optimization.bachDecayFactor_antitoneOn`.
* `Optimization.strongConvexOn_of_monotone_grad`,
  `Optimization.isRestrictedSecant_of_strongConvexOn`,
  `Optimization.isPolyakLojasiewicz_of_strongConvexOn`,
  `Optimization.isDissipativeGrad_of_strongConvexOn`,
  `Optimization.isRestrictedSecant_of_isPolyakLojasiewicz_of_isQuasarConvexAt_of_hasLipschitzGrad`,
  `Optimization.isPolyakLojasiewicz_of_isRestrictedSecant_of_hasLipschitzGrad`,
  `Optimization.isDissipativeGrad_of_isRestrictedSecant_of_hasLinearGrowthGrad`,
  `Optimization.hasLinearGrowthGrad_of_hasLipschitzGrad`,
  `Optimization.hasLinearGrowthGrad_of_hasLipschitzObj`,
  `Optimization.isKurdykaLojasiewiczGap_of_isQuasarConvexAt_of_isDissipativeGrad`,
  `Optimization.isDissipativeGrad_of_isPolyakLojasiewicz_of_isQuasarConvexAt_of_hasLipschitzGrad`,
  `Optimization.sub_le_of_sq_norm_grad_le_mul_sub`.
* `Optimization.nonconvexRsiWitness`, `Optimization.nonconvexRsiWitness_def`,
  `Optimization.nonconvexRsiWitness_apply`,
  `Optimization.isRestrictedSecant_nonconvexRsiWitness_and_not_convexOn`.
-/

public section

namespace Optimization

open Filter MeasureTheory Set TauCeti Topology
open PaperLib.Optimization (HasQuadraticGrowthAt IsQuasarConvexAt SatisfiesPL
  hasQuadraticGrowthAt_of_strongConvexOn isQuasarConvexAt_one_of_convexOn_univ)
open scoped InnerProductSpace

/-! ### 1. Restricted secant inequality, unique quasar-convexity, and dissipativity -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Restricted secant inequality (`RSI`): `0 < μ`, `f` has Fréchet derivative
`innerSL ℝ (gradf x)` at every `x : E`, `xStar` is a global minimizer of `f`, and
`μ * ‖x - xStar‖ ^ 2 ≤ ⟪gradf x - gradf xStar, x - xStar⟫_ℝ` for all `x : E`. -/
def IsRestrictedSecant (μ : ℝ) (f : E → ℝ) (gradf : E → E) (xStar : E) : Prop :=
  0 < μ ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧ IsMinOn f Set.univ xStar ∧
    ∀ x : E, μ * ‖x - xStar‖ ^ 2 ≤ ⟪gradf x - gradf xStar, x - xStar⟫_ℝ

/-- Definitional unfolding of `Optimization.IsRestrictedSecant`. -/
theorem isRestrictedSecant_def (μ : ℝ) (f : E → ℝ) (gradf : E → E) (xStar : E) :
    IsRestrictedSecant μ f gradf xStar =
      (0 < μ ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧ IsMinOn f Set.univ xStar ∧
        ∀ x : E, μ * ‖x - xStar‖ ^ 2 ≤ ⟪gradf x - gradf xStar, x - xStar⟫_ℝ) := by
  rfl

theorem isRestrictedSecant_iff {μ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E} :
    IsRestrictedSecant μ f gradf xStar ↔
      0 < μ ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧ IsMinOn f Set.univ xStar ∧
        ∀ x : E, μ * ‖x - xStar‖ ^ 2 ≤ ⟪gradf x - gradf xStar, x - xStar⟫_ℝ := by
  exact Iff.rfl

namespace IsRestrictedSecant

variable {μ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}

/-- Positivity `0 < μ` of the restricted secant parameter. -/
theorem pos (h : IsRestrictedSecant μ f gradf xStar) : 0 < μ := h.1

/-- Fréchet differentiability of `f` with gradient `gradf x` at every `x : E`. -/
theorem hasFDerivAt (h : IsRestrictedSecant μ f gradf xStar) (x : E) :
    HasFDerivAt f (innerSL ℝ (gradf x)) x := h.2.1 x

/-- Global optimality of `xStar` on `Set.univ`. -/
theorem isMinOn (h : IsRestrictedSecant μ f gradf xStar) : IsMinOn f Set.univ xStar := h.2.2.1

/-- Defining restricted secant inequality
`μ * ‖x - xStar‖ ^ 2 ≤ ⟪gradf x - gradf xStar, x - xStar⟫_ℝ`. -/
theorem ineq (h : IsRestrictedSecant μ f gradf xStar) (x : E) :
    μ * ‖x - xStar‖ ^ 2 ≤ ⟪gradf x - gradf xStar, x - xStar⟫_ℝ := h.2.2.2 x

/-- Fermat stationarity at the global minimizer: `gradf xStar = 0`. -/
theorem grad_xStar_eq_zero (h : IsRestrictedSecant μ f gradf xStar) : gradf xStar = 0 := by
  have hloc : IsLocalMin f xStar :=
    Filter.Eventually.of_forall fun y ↦ h.isMinOn (Set.mem_univ y)
  have hf0 := IsLocalMin.hasFDerivAt_eq_zero hloc (h.hasFDerivAt xStar)
  exact innerSL_inj.mp (hf0.trans (map_zero (innerSL ℝ)).symm)

/-- Simplified restricted secant bound `μ * ‖x - xStar‖ ^ 2 ≤ ⟪gradf x, x - xStar⟫_ℝ`. -/
theorem mul_norm_sq_le_inner_grad (h : IsRestrictedSecant μ f gradf xStar) (x : E) :
    μ * ‖x - xStar‖ ^ 2 ≤ ⟪gradf x, x - xStar⟫_ℝ := by
  simpa only [h.grad_xStar_eq_zero, sub_zero] using h.ineq x

/-- Uniqueness of the global minimizer under `Optimization.IsRestrictedSecant`. -/
theorem unique_isMinOn (h : IsRestrictedSecant μ f gradf xStar) {y : E}
    (hy : IsMinOn f Set.univ y) : y = xStar := by
  have hloc : IsLocalMin f y := Filter.Eventually.of_forall fun z ↦ hy (Set.mem_univ z)
  have hf0 := IsLocalMin.hasFDerivAt_eq_zero hloc (h.hasFDerivAt y)
  have hgy : gradf y = 0 := innerSL_inj.mp (hf0.trans (map_zero (innerSL ℝ)).symm)
  have hle := h.mul_norm_sq_le_inner_grad y
  rw [hgy, inner_zero_left] at hle
  have hsq : ‖y - xStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle h.pos
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

end IsRestrictedSecant

/-- `γ`-quasar-convexity of `f` at a unique global minimizer `xStar`. -/
def IsQuasarConvexUnique (γ : ℝ) (f : E → ℝ) (gradf : E → E) (xStar : E) : Prop :=
  IsQuasarConvexAt γ f gradf xStar ∧ ∀ y : E, IsMinOn f Set.univ y → y = xStar

/-- Definitional unfolding of `Optimization.IsQuasarConvexUnique`. -/
theorem isQuasarConvexUnique_def (γ : ℝ) (f : E → ℝ) (gradf : E → E) (xStar : E) :
    IsQuasarConvexUnique γ f gradf xStar =
      (IsQuasarConvexAt γ f gradf xStar ∧ ∀ y : E, IsMinOn f Set.univ y → y = xStar) := by
  rfl

theorem isQuasarConvexUnique_iff {γ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E} :
    IsQuasarConvexUnique γ f gradf xStar ↔
      IsQuasarConvexAt γ f gradf xStar ∧ ∀ y : E, IsMinOn f Set.univ y → y = xStar := by
  exact Iff.rfl

namespace IsQuasarConvexUnique

variable {γ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}

/-- Underlying `PaperLib.Optimization.IsQuasarConvexAt` property. -/
theorem isQuasarConvexAt (h : IsQuasarConvexUnique γ f gradf xStar) :
    IsQuasarConvexAt γ f gradf xStar := h.1

/-- Global minimizer uniqueness extracted from `Optimization.IsQuasarConvexUnique`. -/
theorem unique_isMinOn (h : IsQuasarConvexUnique γ f gradf xStar) {y : E}
    (hy : IsMinOn f Set.univ y) : y = xStar := h.2 y hy

/-- Positivity `0 < γ` of the quasar-convexity parameter. -/
theorem gamma_pos (h : IsQuasarConvexUnique γ f gradf xStar) : 0 < γ := h.1.gamma_pos

/-- Upper bound `γ ≤ 1` on the quasar-convexity parameter. -/
theorem gamma_le_one (h : IsQuasarConvexUnique γ f gradf xStar) : γ ≤ 1 := h.1.gamma_le_one

/-- Global optimality of `xStar` on `Set.univ`. -/
theorem isMinOn (h : IsQuasarConvexUnique γ f gradf xStar) : IsMinOn f Set.univ xStar :=
  h.1.isMinOn

/-- Fréchet differentiability of `f` with gradient `gradf x` at every `x : E`. -/
theorem hasFDerivAt (h : IsQuasarConvexUnique γ f gradf xStar) (x : E) :
    HasFDerivAt f (innerSL ℝ (gradf x)) x := h.1.hasFDerivAt x

end IsQuasarConvexUnique

/-- Every `m`-strongly convex differentiable function (`0 < m`) with a global minimizer `xStar`
satisfies `Optimization.IsQuasarConvexUnique 1 f gradf xStar`. -/
theorem strongConvexOn_implies_isQuasarConvexUnique {m : ℝ} {f : E → ℝ} {gradf : E → E}
    {xStar : E} (hm : 0 < m) (hconv : StrongConvexOn Set.univ m f)
    (hmin : IsMinOn f Set.univ xStar)
    (hderiv : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) :
    IsQuasarConvexUnique 1 f gradf xStar := by
  have hcv : ConvexOn ℝ Set.univ f := strongConvexOn_zero.mp (hconv.mono hm.le)
  have hqg : HasQuadraticGrowthAt m f xStar :=
    hasQuadraticGrowthAt_of_strongConvexOn hm hconv hmin
  exact ⟨isQuasarConvexAt_one_of_convexOn_univ hcv hmin hderiv,
    fun _ hy ↦ hqg.unique_isMinOn hy⟩

/-- Every globally convex differentiable function with a unique global minimizer `xStar` satisfies
`Optimization.IsQuasarConvexUnique 1 f gradf xStar`. -/
theorem convexOn_implies_isQuasarConvexUnique {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hconv : ConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ xStar)
    (huniq : ∀ y : E, IsMinOn f Set.univ y → y = xStar)
    (hderiv : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) :
    IsQuasarConvexUnique 1 f gradf xStar :=
  ⟨isQuasarConvexAt_one_of_convexOn_univ hconv hmin hderiv, huniq⟩

/-- `(a, b)`-dissipativity of a vector field `gradf : E → E`: `0 < a`, `0 < b`, and
`a * ‖x‖ ^ 2 - b ≤ ⟪x, gradf x⟫_ℝ` for all `x : E`. -/
def IsDissipativeGrad (a b : ℝ) (gradf : E → E) : Prop :=
  0 < a ∧ 0 < b ∧ ∀ x : E, a * ‖x‖ ^ 2 - b ≤ ⟪x, gradf x⟫_ℝ

/-- Definitional unfolding of `Optimization.IsDissipativeGrad`. -/
theorem isDissipativeGrad_def (a b : ℝ) (gradf : E → E) :
    IsDissipativeGrad a b gradf =
      (0 < a ∧ 0 < b ∧ ∀ x : E, a * ‖x‖ ^ 2 - b ≤ ⟪x, gradf x⟫_ℝ) := by
  rfl

theorem isDissipativeGrad_iff {a b : ℝ} {gradf : E → E} :
    IsDissipativeGrad a b gradf ↔
      0 < a ∧ 0 < b ∧ ∀ x : E, a * ‖x‖ ^ 2 - b ≤ ⟪x, gradf x⟫_ℝ := by
  exact Iff.rfl

namespace IsDissipativeGrad

variable {a b : ℝ} {gradf : E → E}

/-- Positivity `0 < a` of the quadratic dissipativity coefficient. -/
theorem a_pos (h : IsDissipativeGrad a b gradf) : 0 < a := h.1

/-- Positivity `0 < b` of the additive dissipativity constant. -/
theorem b_pos (h : IsDissipativeGrad a b gradf) : 0 < b := h.2.1

/-- Defining dissipativity inequality `a * ‖x‖ ^ 2 - b ≤ ⟪x, gradf x⟫_ℝ`. -/
theorem ineq (h : IsDissipativeGrad a b gradf) (x : E) :
    a * ‖x‖ ^ 2 - b ≤ ⟪x, gradf x⟫_ℝ := h.2.2 x

end IsDissipativeGrad

end InnerProduct

/-! ### 2. Linear gradient growth, Lipschitz objectives, and Kurdyka–Łojasiewicz gaps -/

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- `L`-linear growth of a gradient field `gradf : E → E`: `0 < L` and
`‖gradf x‖ ≤ L * (1 + ‖x‖)` for all `x : E`. -/
def HasLinearGrowthGrad (L : ℝ) (gradf : E → E) : Prop :=
  0 < L ∧ ∀ x : E, ‖gradf x‖ ≤ L * (1 + ‖x‖)

/-- Definitional unfolding of `Optimization.HasLinearGrowthGrad`. -/
theorem hasLinearGrowthGrad_def (L : ℝ) (gradf : E → E) :
    HasLinearGrowthGrad L gradf = (0 < L ∧ ∀ x : E, ‖gradf x‖ ≤ L * (1 + ‖x‖)) := by
  rfl

theorem hasLinearGrowthGrad_iff {L : ℝ} {gradf : E → E} :
    HasLinearGrowthGrad L gradf ↔ 0 < L ∧ ∀ x : E, ‖gradf x‖ ≤ L * (1 + ‖x‖) := by
  exact Iff.rfl

namespace HasLinearGrowthGrad

variable {L : ℝ} {gradf : E → E}

/-- Positivity `0 < L` of the linear growth constant. -/
theorem pos (h : HasLinearGrowthGrad L gradf) : 0 < L := h.1

/-- Defining linear growth bound `‖gradf x‖ ≤ L * (1 + ‖x‖)`. -/
theorem norm_le (h : HasLinearGrowthGrad L gradf) (x : E) : ‖gradf x‖ ≤ L * (1 + ‖x‖) := h.2 x

end HasLinearGrowthGrad

/-- Global `L`-Lipschitz continuity of an objective `f : E → ℝ` with `0 < L`:
`|f x - f y| ≤ L * ‖x - y‖` for all `x, y : E`. -/
def HasLipschitzObj (L : ℝ) (f : E → ℝ) : Prop :=
  0 < L ∧ ∀ x y : E, |f x - f y| ≤ L * ‖x - y‖

/-- Definitional unfolding of `Optimization.HasLipschitzObj`. -/
theorem hasLipschitzObj_def (L : ℝ) (f : E → ℝ) :
    HasLipschitzObj L f = (0 < L ∧ ∀ x y : E, |f x - f y| ≤ L * ‖x - y‖) := by
  rfl

theorem hasLipschitzObj_iff {L : ℝ} {f : E → ℝ} :
    HasLipschitzObj L f ↔ 0 < L ∧ ∀ x y : E, |f x - f y| ≤ L * ‖x - y‖ := by
  exact Iff.rfl

namespace HasLipschitzObj

variable {L : ℝ} {f : E → ℝ}

/-- Positivity `0 < L` of the objective Lipschitz constant. -/
theorem pos (h : HasLipschitzObj L f) : 0 < L := h.1

/-- Defining objective Lipschitz bound `|f x - f y| ≤ L * ‖x - y‖`. -/
theorem abs_sub_le (h : HasLipschitzObj L f) (x y : E) :
    |f x - f y| ≤ L * ‖x - y‖ := h.2 x y

end HasLipschitzObj

/-- Global Kurdyka–Łojasiewicz gap inequality (`KL*`) with desingularizing function
`φ : ℝ → ℝ` and target value `fStar : ℝ`: `φ` is monotone on `[0, ∞)`, vanishes at `0`, is
strictly positive on `(0, ∞)`, and satisfies `fStar ≤ f x` and `φ (f x - fStar) ≤ ‖gradf x‖`
for all `x : E`. -/
def IsKurdykaLojasiewiczGap (φ : ℝ → ℝ) (fStar : ℝ) (f : E → ℝ) (gradf : E → E) : Prop :=
  MonotoneOn φ (Set.Ici 0) ∧ φ 0 = 0 ∧ (∀ s : ℝ, 0 < s → 0 < φ s) ∧
    ∀ x : E, fStar ≤ f x ∧ φ (f x - fStar) ≤ ‖gradf x‖

/-- Definitional unfolding of `Optimization.IsKurdykaLojasiewiczGap`. -/
theorem isKurdykaLojasiewiczGap_def (φ : ℝ → ℝ) (fStar : ℝ) (f : E → ℝ) (gradf : E → E) :
    IsKurdykaLojasiewiczGap φ fStar f gradf =
      (MonotoneOn φ (Set.Ici 0) ∧ φ 0 = 0 ∧ (∀ s : ℝ, 0 < s → 0 < φ s) ∧
        ∀ x : E, fStar ≤ f x ∧ φ (f x - fStar) ≤ ‖gradf x‖) := by
  rfl

theorem isKurdykaLojasiewiczGap_iff {φ : ℝ → ℝ} {fStar : ℝ} {f : E → ℝ} {gradf : E → E} :
    IsKurdykaLojasiewiczGap φ fStar f gradf ↔
      MonotoneOn φ (Set.Ici 0) ∧ φ 0 = 0 ∧ (∀ s : ℝ, 0 < s → 0 < φ s) ∧
        ∀ x : E, fStar ≤ f x ∧ φ (f x - fStar) ≤ ‖gradf x‖ := by
  exact Iff.rfl

namespace IsKurdykaLojasiewiczGap

variable {φ : ℝ → ℝ} {fStar : ℝ} {f : E → ℝ} {gradf : E → E}

/-- Monotonicity of `φ` on `Set.Ici 0`. -/
theorem monotoneOn (h : IsKurdykaLojasiewiczGap φ fStar f gradf) :
    MonotoneOn φ (Set.Ici 0) := h.1

/-- Zero normalization `φ 0 = 0`. -/
theorem apply_zero (h : IsKurdykaLojasiewiczGap φ fStar f gradf) : φ 0 = 0 := h.2.1

/-- Strict positivity `0 < φ s` for `0 < s`. -/
theorem pos (h : IsKurdykaLojasiewiczGap φ fStar f gradf) {s : ℝ} (hs : 0 < s) : 0 < φ s :=
  h.2.2.1 s hs

/-- Target lower bound `fStar ≤ f x` for every `x : E`. -/
theorem le_apply (h : IsKurdykaLojasiewiczGap φ fStar f gradf) (x : E) : fStar ≤ f x :=
  (h.2.2.2 x).1

/-- Defining gap gradient domination `φ (f x - fStar) ≤ ‖gradf x‖`. -/
theorem phi_le_norm (h : IsKurdykaLojasiewiczGap φ fStar f gradf) (x : E) :
    φ (f x - fStar) ≤ ‖gradf x‖ := (h.2.2.2 x).2

end IsKurdykaLojasiewiczGap

/-- Equivalence between `TauCeti.IsPolyakLojasiewicz m fStar f gradf` (`0 < m`) and the
Kurdyka–Łojasiewicz gap inequality with `φ s = √(2 * m * s)`. -/
theorem isPolyakLojasiewicz_iff_isKurdykaLojasiewiczGap_sqrt {m fStar : ℝ} {f : E → ℝ}
    {gradf : E → E} (hm : 0 < m) :
    IsPolyakLojasiewicz m fStar f gradf ↔
      IsKurdykaLojasiewiczGap (fun s ↦ Real.sqrt (2 * m * s)) fStar f gradf := by
  constructor
  · intro hpl
    refine ⟨fun a _ b _ hab ↦ Real.sqrt_le_sqrt (by gcongr), by simp,
      fun s hs ↦ Real.sqrt_pos.mpr (by positivity), fun x ↦ ⟨hpl.le_apply x, ?_⟩⟩
    have hsq := Real.sqrt_le_sqrt (hpl.two_mul_sub_le_norm_sq x)
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsq
  · intro hkl
    refine ⟨hm, fun x ↦ ⟨hkl.le_apply x, ?_⟩⟩
    have hle := hkl.phi_le_norm x
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    have hnn : 0 ≤ 2 * m * (f x - fStar) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (hkl.le_apply x))
    rwa [Real.sq_sqrt hnn] at hsq

end Seminormed

/-! ### 3. Bach local self-concordance and decay factor -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bach local self-concordance with parameter `C > 0`: `f` is `C^3` on `E` and along every
affine segment `t ↦ x + t • (x' - x)` satisfies
`|g'''(u)| ≤ C * ‖x' - x‖ * g''(u)` for all `u : ℝ`. -/
def IsBachLocalSelfConcordant (C : ℝ) (f : E → ℝ) : Prop :=
  0 < C ∧ ContDiff ℝ 3 f ∧
    ∀ x x' : E, ∀ u : ℝ,
      |iteratedDeriv 3 (fun t : ℝ ↦ f (x + t • (x' - x))) u| ≤
        C * ‖x' - x‖ * iteratedDeriv 2 (fun t : ℝ ↦ f (x + t • (x' - x))) u

/-- Definitional unfolding of `Optimization.IsBachLocalSelfConcordant`. -/
theorem isBachLocalSelfConcordant_def (C : ℝ) (f : E → ℝ) :
    IsBachLocalSelfConcordant C f =
      (0 < C ∧ ContDiff ℝ 3 f ∧
        ∀ x x' : E, ∀ u : ℝ,
          |iteratedDeriv 3 (fun t : ℝ ↦ f (x + t • (x' - x))) u| ≤
            C * ‖x' - x‖ * iteratedDeriv 2 (fun t : ℝ ↦ f (x + t • (x' - x))) u) := by
  rfl

theorem isBachLocalSelfConcordant_iff {C : ℝ} {f : E → ℝ} :
    IsBachLocalSelfConcordant C f ↔
      0 < C ∧ ContDiff ℝ 3 f ∧
        ∀ x x' : E, ∀ u : ℝ,
          |iteratedDeriv 3 (fun t : ℝ ↦ f (x + t • (x' - x))) u| ≤
            C * ‖x' - x‖ * iteratedDeriv 2 (fun t : ℝ ↦ f (x + t • (x' - x))) u := by
  exact Iff.rfl

namespace IsBachLocalSelfConcordant

variable {C : ℝ} {f : E → ℝ}

/-- Positivity `0 < C` of the local self-concordance parameter. -/
theorem pos (h : IsBachLocalSelfConcordant C f) : 0 < C := h.1

/-- `C^3` regularity extracted from `Optimization.IsBachLocalSelfConcordant`. -/
theorem contDiff (h : IsBachLocalSelfConcordant C f) : ContDiff ℝ 3 f := h.2.1

/-- Defining third-derivative self-concordance inequality along affine lines. -/
theorem ineq (h : IsBachLocalSelfConcordant C f) (x x' : E) (u : ℝ) :
    |iteratedDeriv 3 (fun t : ℝ ↦ f (x + t • (x' - x))) u| ≤
      C * ‖x' - x‖ * iteratedDeriv 2 (fun t : ℝ ↦ f (x + t • (x' - x))) u := h.2.2 x x' u

/-- Every Bach locally self-concordant function on a real normed space is globally convex on
`Set.univ`. -/
theorem convexOn (h : IsBachLocalSelfConcordant C f) : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ x' _ a b ha hb hab ↦ ?_⟩
  by_cases hxx' : x = x'
  · subst hxx'
    have h1 : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
    have h2 : a * f x + b * f x = f x := by
      calc a * f x + b * f x = (a + b) * f x := by ring
        _ = 1 * f x := by rw [hab]
        _ = f x := one_mul _
    rw [h1, smul_eq_mul, smul_eq_mul, h2]
  · let g : ℝ → ℝ := fun t ↦ f (x + t • (x' - x))
    have hline : ContDiff ℝ 3 (fun t : ℝ ↦ x + t • (x' - x)) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hg3 : ContDiff ℝ 3 g := h.contDiff.comp hline
    have hg_diff : Differentiable ℝ g := hg3.differentiable (by simp)
    have hg2 : ContDiff ℝ 2 g := hg3.of_le (by norm_cast)
    have hg'_diff : Differentiable ℝ (deriv g) := by
      simpa only [iteratedDeriv_one] using hg2.differentiable_iteratedDeriv' 1
    have hg''_nn : ∀ u : ℝ, 0 ≤ deriv^[2] g u := fun u ↦ by
      have hle := h.ineq x x' u
      have hpos : 0 < C * ‖x' - x‖ :=
        mul_pos h.pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxx')))
      have hprod : 0 ≤ C * ‖x' - x‖ * iteratedDeriv 2 g u := (abs_nonneg _).trans hle
      rw [← iteratedDeriv_eq_iterate]
      exact nonneg_of_mul_nonneg_right hprod hpos
    have hg_conv : ConvexOn ℝ Set.univ g :=
      convexOn_univ_of_deriv2_nonneg hg_diff hg'_diff hg''_nn
    have hseg := hg_conv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
    have hcomb : a • x + b • x' = x + (a * 0 + b * 1) • (x' - x) := by
      have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
      rw [ha_eq]
      module
    simpa [g, hcomb, smul_eq_mul] using hseg

end IsBachLocalSelfConcordant

end NormedSpace

section BachDecay

/-- Bach self-concordance decay factor `κ_C(r) = (1 - exp (-(C * r))) / (C * r)` for
`C * r ≠ 0`, and `1` when `C * r = 0`. -/
noncomputable def bachDecayFactor (C r : ℝ) : ℝ :=
  if C * r = 0 then 1 else (1 - Real.exp (-(C * r))) / (C * r)

/-- Definitional formula for `Optimization.bachDecayFactor`. -/
theorem bachDecayFactor_def (C r : ℝ) :
    bachDecayFactor C r = if C * r = 0 then 1 else (1 - Real.exp (-(C * r))) / (C * r) := by
  rfl

theorem bachDecayFactor_apply (C r : ℝ) :
    bachDecayFactor C r = if C * r = 0 then 1 else (1 - Real.exp (-(C * r))) / (C * r) := by
  rfl

/-- At `r = 0`, `Optimization.bachDecayFactor C 0` equals `1`. -/
theorem bachDecayFactor_zero_right (C : ℝ) : bachDecayFactor C 0 = 1 := by
  simp [bachDecayFactor_def]

/-- Integral representation `κ_C(r) = ∫ u in 0..1, exp (-(C * r * u))` whenever `0 ≤ C * r`. -/
theorem bachDecayFactor_eq_integral {C r : ℝ} (hCr : 0 ≤ C * r) :
    bachDecayFactor C r = ∫ u in (0 : ℝ)..1, Real.exp (-(C * r * u)) := by
  rw [bachDecayFactor_def]
  rcases hCr.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']
    let t : ℝ := C * r
    let F : ℝ → ℝ := fun u ↦ -(1 / t) * Real.exp (-(t * u))
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.exp (-(t * u))) u := fun u _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(t * s)) (-t) u :=
        (((hasDerivAt_id u).const_mul t).neg).congr_deriv (by simp)
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(t * s)))
          (Real.exp (-(t * u)) * (-t)) u := hlin.exp
      refine (hexp.const_mul (-(1 / t))).congr_deriv ?_
      have ht0 : t ≠ 0 := hpos.ne'
      field_simp
    have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-(t * u))) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, mul_one, mul_zero, neg_zero, Real.exp_zero]
    dsimp only [t]
    have hCr0 : C * r ≠ 0 := hpos.ne'
    field_simp
    ring

/-- Strict positivity `0 < Optimization.bachDecayFactor C r` whenever `0 ≤ C * r`. -/
theorem bachDecayFactor_pos {C r : ℝ} (hCr : 0 ≤ C * r) : 0 < bachDecayFactor C r := by
  rw [bachDecayFactor_def]
  rcases hCr.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']
    refine div_pos ?_ hpos
    have hexp : Real.exp (-(C * r)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
    linarith

/-- Upper bound `Optimization.bachDecayFactor C r ≤ 1` whenever `0 ≤ C * r`. -/
theorem bachDecayFactor_le_one {C r : ℝ} (hCr : 0 ≤ C * r) : bachDecayFactor C r ≤ 1 := by
  rw [bachDecayFactor_def]
  rcases hCr.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne', div_le_one hpos]
    have hexp := Real.add_one_le_exp (-(C * r))
    linarith

/-- For `0 ≤ C`, `r ↦ Optimization.bachDecayFactor C r` is antitone on `Set.Ici 0`. -/
theorem bachDecayFactor_antitoneOn {C : ℝ} (hC : 0 ≤ C) :
    AntitoneOn (bachDecayFactor C) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr
  rw [bachDecayFactor_eq_integral (mul_nonneg hC hr₁),
    bachDecayFactor_eq_integral (mul_nonneg hC hr₂)]
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1) fun u hu ↦ ?_
  refine Real.exp_le_exp.mpr ?_
  have hmul : C * r₁ * u ≤ C * r₂ * u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC) hu.1
  linarith

end BachDecay

/-! ### 4. Implication graph and self-bounding transfer theorems -/

section Implications

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strong monotonicity of the gradient field `m * ‖x - y‖ ^ 2 ≤ ⟪gradf x - gradf y, x - y⟫_ℝ`
implies global `m`-strong convexity `StrongConvexOn Set.univ m f` for any `m : ℝ`. -/
theorem strongConvexOn_of_monotone_grad {m : ℝ} {f : E → ℝ} {gradf : E → E}
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hmono : ∀ x y : E, m * ‖x - y‖ ^ 2 ≤ ⟪gradf x - gradf y, x - y⟫_ℝ) :
    StrongConvexOn Set.univ m f := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let g : E → ℝ := fun z ↦ f z - m / 2 * ‖z‖ ^ 2
  let φ : ℝ → ℝ := fun t ↦ g (x + t • (y - x))
  let d : ℝ → ℝ := fun t ↦ ⟪gradf (x + t • (y - x)) - m • (x + t • (y - x)), y - x⟫_ℝ
  have hφ : ∀ t : ℝ, HasDerivAt φ (d t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hg : HasFDerivAt g (innerSL ℝ (gradf (x + t • (y - x)) - m • (x + t • (y - x))))
        (x + t • (y - x)) :=
      hasFDerivAt_sub_half_mul_norm_sq (hd (x + t • (y - x)))
    exact hg.comp_hasDerivAt t hline
  have hderiv_eq : deriv φ = d := funext fun t ↦ (hφ t).deriv
  have hd_mono : Monotone d := by
    intro s t hst
    rcases hst.eq_or_lt with rfl | hlt
    · exact le_rfl
    · let zs : E := x + s • (y - x)
      let zt : E := x + t • (y - x)
      have hdiff : zt - zs = (t - s) • (y - x) := by
        dsimp only [zs, zt]
        module
      have hm_le := hmono zt zs
      have hinner_m : ⟪m • (zt - zs), zt - zs⟫_ℝ = m * ‖zt - zs‖ ^ 2 := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hinner_sub : 0 ≤ ⟪(gradf zt - m • zt) - (gradf zs - m • zs), zt - zs⟫_ℝ := by
        have heq : (gradf zt - m • zt) - (gradf zs - m • zs) =
            (gradf zt - gradf zs) - m • (zt - zs) := by
          rw [smul_sub]
          abel
        rw [heq, inner_sub_left, hinner_m]
        linarith
      rw [hdiff, real_inner_smul_right, inner_sub_left] at hinner_sub
      have hts : 0 < t - s := sub_pos.mpr hlt
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hinner_sub hts)
  have hφ_diff : Differentiable ℝ φ := fun t ↦ (hφ t).differentiableAt
  have hφ_conv : ConvexOn ℝ Set.univ φ :=
    Monotone.convexOn_univ_of_deriv hφ_diff (hderiv_eq ▸ hd_mono)
  have hseg := hφ_conv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
  have hcomb : a • x + b • y = x + (a * 0 + b * 1) • (y - x) := by
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    rw [ha_eq]
    module
  simpa [φ, g, hcomb, smul_eq_mul] using hseg

/-- Every `m`-strongly convex differentiable function (`0 < m`) satisfies
`Optimization.IsRestrictedSecant m` at any global minimizer `xStar`. -/
theorem isRestrictedSecant_of_strongConvexOn {m : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hf : StrongConvexOn Set.univ m f) (hm : 0 < m)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hmin : IsMinOn f Set.univ xStar) :
    IsRestrictedSecant m f gradf xStar :=
  ⟨hm, hd, hmin, fun x ↦ mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf hd x xStar⟩

/-- Every `m`-strongly convex differentiable function (`0 < m`) satisfies
`TauCeti.IsPolyakLojasiewicz m (f xStar)` at any global minimizer `xStar`. -/
theorem isPolyakLojasiewicz_of_strongConvexOn {m : ℝ} {f : E → ℝ} {gradf : E → E}
    {xStar : E} (hf : StrongConvexOn Set.univ m f) (hm : 0 < m)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hmin : IsMinOn f Set.univ xStar) :
    IsPolyakLojasiewicz m (f xStar) f gradf := by
  refine ⟨hm, fun x ↦ ⟨hmin (Set.mem_univ x), ?_⟩⟩
  have htan := hf.add_inner_add_half_le_of_hasFDerivAt (hd x) xStar
  rw [norm_sub_rev] at htan
  have h1 : 2 * m * (f x - f xStar) ≤
      2 * m * ⟪gradf x, x - xStar⟫_ℝ - m ^ 2 * ‖x - xStar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (show f x - f xStar ≤
        ⟪gradf x, x - xStar⟫_ℝ - m / 2 * ‖x - xStar‖ ^ 2 by
      have : ⟪gradf x, xStar - x⟫_ℝ = -⟪gradf x, x - xStar⟫_ℝ := by
        rw [show xStar - x = -(x - xStar) by abel, inner_neg_right]
      linarith) (by positivity : 0 ≤ 2 * m)
    linarith
  have hsq : 0 ≤ ‖gradf x - m • (x - xStar)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hm.le, real_inner_smul_right, mul_pow]
    at hsq
  linarith

/-- Every `m`-strongly convex differentiable function (`0 < m`) has a `(m / 2, b)`-dissipative
gradient field for every `b ≥ ‖gradf 0‖ ^ 2 / (2 * m)` (`0 < b`). -/
theorem isDissipativeGrad_of_strongConvexOn {m : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : StrongConvexOn Set.univ m f) (hm : 0 < m)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) {b : ℝ} (hb : 0 < b)
    (hb_ge : ‖gradf 0‖ ^ 2 / (2 * m) ≤ b) :
    IsDissipativeGrad (m / 2) b gradf := by
  refine ⟨half_pos hm, hb, fun x ↦ ?_⟩
  have hmono := mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf hd x 0
  rw [sub_zero, inner_sub_left] at hmono
  have hcs : -⟪gradf 0, x⟫_ℝ ≤ ‖gradf 0‖ * ‖x‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm (gradf 0) x)
  have hyoung : 0 ≤ (m * ‖x‖ - ‖gradf 0‖) ^ 2 / (2 * m) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have halg : (m * ‖x‖ - ‖gradf 0‖) ^ 2 / (2 * m) =
      m / 2 * ‖x‖ ^ 2 - ‖gradf 0‖ * ‖x‖ + ‖gradf 0‖ ^ 2 / (2 * m) := by
    have hm0 : m ≠ 0 := hm.ne'
    field_simp
    ring
  rw [halg] at hyoung
  rw [real_inner_comm]
  linarith

/-- On a proper real inner product space, `TauCeti.IsPolyakLojasiewicz m (f xStar) f gradf`,
`Optimization.IsQuasarConvexUnique γ f gradf xStar`, and `TauCeti.HasLipschitzGrad L f gradf`
imply `Optimization.IsRestrictedSecant (γ * m / 2) f gradf xStar`. -/
theorem isRestrictedSecant_of_isPolyakLojasiewicz_of_isQuasarConvexAt_of_hasLipschitzGrad
    [ProperSpace E] {m γ L : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hpl : IsPolyakLojasiewicz m (f xStar) f gradf)
    (hqc : IsQuasarConvexUnique γ f gradf xStar)
    (hsmooth : HasLipschitzGrad L f gradf) :
    IsRestrictedSecant (γ * m / 2) f gradf xStar := by
  have hγ : 0 < γ := hqc.gamma_pos
  have hm : 0 < m := hpl.pos
  have hsat : SatisfiesPL m f gradf xStar := by
    refine ⟨hm, hqc.isMinOn, hqc.hasFDerivAt, fun x ↦ ?_⟩
    have hm2 : 0 < 2 * m := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hpl.two_mul_sub_le_norm_sq x)
      (one_div_nonneg.mpr hm2.le)
    rwa [← mul_assoc, one_div_mul_cancel hm2.ne', one_mul] at hmul
  have hqg : HasQuadraticGrowthAt m f xStar :=
    hsat.hasQuadraticGrowthAt_of_unique_min hsmooth (fun _ hy ↦ hqc.unique_isMinOn hy)
  have hg0 : gradf xStar = 0 := hsmooth.grad_eq_zero_of_isMin hqc.isMinOn
  refine ⟨by positivity, hqc.hasFDerivAt, hqc.isMinOn, fun x ↦ ?_⟩
  rw [hg0, sub_zero]
  have hqgx := mul_le_mul_of_nonneg_left (hqg.half_mul_norm_sub_sq_le x) hγ.le
  have hqcx := hqc.isQuasarConvexAt.mul_sub_le_inner x
  linarith

/-- `Optimization.IsRestrictedSecant μ f gradf xStar` and `TauCeti.HasLipschitzGrad L f gradf`
(`0 < L`) imply `TauCeti.IsPolyakLojasiewicz (μ ^ 2 / L) (f xStar) f gradf`. -/
theorem isPolyakLojasiewicz_of_isRestrictedSecant_of_hasLipschitzGrad {μ L : ℝ} {f : E → ℝ}
    {gradf : E → E} {xStar : E} (hrsi : IsRestrictedSecant μ f gradf xStar)
    (hsmooth : HasLipschitzGrad L f gradf) (hL : 0 < L) :
    IsPolyakLojasiewicz (μ ^ 2 / L) (f xStar) f gradf := by
  have hμ : 0 < μ := hrsi.pos
  refine ⟨div_pos (sq_pos_of_pos hμ) hL, fun x ↦ ⟨hrsi.isMinOn (Set.mem_univ x), ?_⟩⟩
  have hgrad : μ * ‖x - xStar‖ ≤ ‖gradf x‖ := by
    by_cases h0 : ‖x - xStar‖ = 0
    · rw [h0, mul_zero]
      exact norm_nonneg _
    · have hpos : 0 < ‖x - xStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hcs := (hrsi.mul_norm_sq_le_inner_grad x).trans
        (real_inner_le_norm (gradf x) (x - xStar))
      exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hcs) hpos
  have hgrad_sq : μ ^ 2 * ‖x - xStar‖ ^ 2 ≤ ‖gradf x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hμ.le (norm_nonneg _)) hgrad 2
    rwa [mul_pow] at hsq
  have hupp := mul_le_mul_of_nonneg_left
    (hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hrsi.isMinOn x)
    (by positivity : 0 ≤ 2 * (μ ^ 2 / L))
  have halg : 2 * (μ ^ 2 / L) * (L / 2 * ‖x - xStar‖ ^ 2) = μ ^ 2 * ‖x - xStar‖ ^ 2 := by
    have hL0 : L ≠ 0 := hL.ne'
    field_simp
  linarith

/-- `Optimization.IsRestrictedSecant μ f gradf xStar` and
`Optimization.HasLinearGrowthGrad L gradf` imply `Optimization.IsDissipativeGrad (μ / 4) b gradf`
for every `b > 0` with `μ * ‖xStar‖ ^ 2 + ‖xStar‖ * L + ‖xStar‖ ^ 2 * L ^ 2 / μ ≤ b`. -/
theorem isDissipativeGrad_of_isRestrictedSecant_of_hasLinearGrowthGrad {μ L : ℝ} {f : E → ℝ}
    {gradf : E → E} {xStar : E} (hrsi : IsRestrictedSecant μ f gradf xStar)
    (hlg : HasLinearGrowthGrad L gradf) {b : ℝ} (hb : 0 < b)
    (hb_ge : μ * ‖xStar‖ ^ 2 + ‖xStar‖ * L + ‖xStar‖ ^ 2 * L ^ 2 / μ ≤ b) :
    IsDissipativeGrad (μ / 4) b gradf := by
  have hμ : 0 < μ := hrsi.pos
  refine ⟨by positivity, hb, fun x ↦ ?_⟩
  have hsplit : ⟪x, gradf x⟫_ℝ = ⟪gradf x, x - xStar⟫_ℝ + ⟪xStar, gradf x⟫_ℝ := by
    calc ⟪x, gradf x⟫_ℝ = ⟪gradf x, x⟫_ℝ := real_inner_comm (gradf x) x
      _ = ⟪gradf x, (x - xStar) + xStar⟫_ℝ := by rw [sub_add_cancel]
      _ = ⟪gradf x, x - xStar⟫_ℝ + ⟪gradf x, xStar⟫_ℝ := inner_add_right _ _ _
      _ = ⟪gradf x, x - xStar⟫_ℝ + ⟪xStar, gradf x⟫_ℝ := by rw [real_inner_comm (gradf x) xStar]
  have htri : ‖x‖ ^ 2 ≤ 2 * ‖x - xStar‖ ^ 2 + 2 * ‖xStar‖ ^ 2 := by
    have h1 : ‖x‖ ≤ ‖x - xStar‖ + ‖xStar‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - xStar) xStar
    have h2 : ‖x‖ ^ 2 ≤ (‖x - xStar‖ + ‖xStar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖x - xStar‖ - ‖xStar‖)]
  have h1 : μ / 2 * ‖x‖ ^ 2 - μ * ‖xStar‖ ^ 2 ≤ ⟪gradf x, x - xStar⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ μ / 2)
    linarith [hrsi.mul_norm_sq_le_inner_grad x]
  have hcs : -⟪xStar, gradf x⟫_ℝ ≤ ‖xStar‖ * L + (‖xStar‖ * L) * ‖x‖ := by
    have hcs0 : -⟪xStar, gradf x⟫_ℝ ≤ ‖xStar‖ * ‖gradf x‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm xStar (gradf x))
    have hlg0 : ‖xStar‖ * ‖gradf x‖ ≤ ‖xStar‖ * (L * (1 + ‖x‖)) :=
      mul_le_mul_of_nonneg_left (hlg.norm_le x) (norm_nonneg _)
    linarith
  have hyoung : (‖xStar‖ * L) * ‖x‖ ≤ μ / 4 * ‖x‖ ^ 2 + ‖xStar‖ ^ 2 * L ^ 2 / μ := by
    have hsq : 0 ≤ (μ * ‖x‖ - 2 * ‖xStar‖ * L) ^ 2 / (4 * μ) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have halg : (μ * ‖x‖ - 2 * ‖xStar‖ * L) ^ 2 / (4 * μ) =
        μ / 4 * ‖x‖ ^ 2 - (‖xStar‖ * L) * ‖x‖ + ‖xStar‖ ^ 2 * L ^ 2 / μ := by
      have hμ0 : μ ≠ 0 := hμ.ne'
      field_simp
      ring
    linarith
  linarith

/-- Any `TauCeti.HasLipschitzGrad L f gradf` gradient field with `0 < max L ‖gradf 0‖` satisfies
`Optimization.HasLinearGrowthGrad (max L ‖gradf 0‖) gradf`. -/
theorem hasLinearGrowthGrad_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hpos : 0 < max L ‖gradf 0‖) (hsmooth : HasLipschitzGrad L f gradf) :
    HasLinearGrowthGrad (max L ‖gradf 0‖) gradf := by
  refine ⟨hpos, fun x ↦ ?_⟩
  have htri : ‖gradf x‖ ≤ ‖gradf x - gradf 0‖ + ‖gradf 0‖ := by
    simpa [sub_add_cancel] using norm_add_le (gradf x - gradf 0) (gradf 0)
  have hlip := hsmooth.lipschitz x 0
  rw [sub_zero] at hlip
  have h1 : L * ‖x‖ ≤ max L ‖gradf 0‖ * ‖x‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have h2 : ‖gradf 0‖ ≤ max L ‖gradf 0‖ := le_max_right _ _
  linarith

/-- Every `L₀`-Lipschitz Fréchet-differentiable objective `f` has gradient norm bounded by `L₀`,
hence satisfies `Optimization.HasLinearGrowthGrad L₀ gradf`. -/
theorem hasLinearGrowthGrad_of_hasLipschitzObj {L₀ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hlip : HasLipschitzObj L₀ f) (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x) :
    HasLinearGrowthGrad L₀ gradf := by
  refine ⟨hlip.pos, fun x ↦ ?_⟩
  have hgn : ‖gradf x‖ ≤ L₀ := by
    by_cases hg0 : gradf x = 0
    · rw [hg0, norm_zero]
      exact hlip.pos.le
    · let φ : ℝ → ℝ := fun t ↦ f (x + t • gradf x)
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • gradf x) (gradf x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (gradf x)).const_add x
      have hf0 : HasFDerivAt f (innerSL ℝ (gradf x)) (x + (0 : ℝ) • gradf x) := by
        simpa using hd x
      have hderiv : HasDerivAt φ (‖gradf x‖ ^ 2) 0 := by
        have hcomp := hf0.comp_hasDerivAt (0 : ℝ) hline
        simpa [φ, Function.comp_def, real_inner_self_eq_norm_sq] using hcomp
      have hslope_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (𝓝[>] (0 : ℝ))
          (𝓝 (‖gradf x‖ ^ 2)) := by
        simpa [zero_add, smul_eq_mul] using hderiv.tendsto_slope_zero_right
      have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (φ t - φ 0) ≤ L₀ * ‖gradf x‖ := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := ht
        have hlip_t := hlip.abs_sub_le (x + t • gradf x) x
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hlip_t
        have hle_t : φ t - φ 0 ≤ L₀ * (t * ‖gradf x‖) := by
          simpa [φ] using (le_abs_self _).trans hlip_t
        rw [inv_mul_eq_div, div_le_iff₀ ht_pos]
        linarith
      have hlim_le : ‖gradf x‖ ^ 2 ≤ L₀ * ‖gradf x‖ := le_of_tendsto hslope_lim hslope_le
      have hgn_pos : 0 < ‖gradf x‖ := norm_pos_iff.mpr hg0
      exact le_of_mul_le_mul_right (by simpa [sq] using hlim_le) hgn_pos
  have hnn : 0 ≤ L₀ * ‖x‖ := mul_nonneg hlip.pos.le (norm_nonneg _)
  linarith

/-- Combining `PaperLib.Optimization.IsQuasarConvexAt γ f gradf xStar` and
`Optimization.IsDissipativeGrad a b gradf` yields `Optimization.IsKurdykaLojasiewiczGap`
with truncated linear desingularizing function
`s ↦ min (γ * s / (R + ‖xStar‖)) (a * R / 2)` for every `R > max 1 √(2 * b / a)`. -/
theorem isKurdykaLojasiewiczGap_of_isQuasarConvexAt_of_isDissipativeGrad {γ a b : ℝ} {f : E → ℝ}
    {gradf : E → E} {xStar : E} (hqc : IsQuasarConvexAt γ f gradf xStar)
    (hdiss : IsDissipativeGrad a b gradf) {R : ℝ} (hR : max 1 (Real.sqrt (2 * b / a)) < R) :
    IsKurdykaLojasiewiczGap (fun s ↦ min (γ * s / (R + ‖xStar‖)) (a * R / 2)) (f xStar) f
      gradf := by
  have hγ : 0 < γ := hqc.gamma_pos
  have ha : 0 < a := hdiss.a_pos
  have hb : 0 < b := hdiss.b_pos
  have hR_gt_one : 1 < R := lt_of_le_of_lt (le_max_left _ _) hR
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt_one
  have hR_sqrt : Real.sqrt (2 * b / a) < R := lt_of_le_of_lt (le_max_right _ _) hR
  have hden_pos : 0 < R + ‖xStar‖ := add_pos_of_pos_of_nonneg hR_pos (norm_nonneg _)
  have haR_pos : 0 < a * R / 2 := by positivity
  have hR_sq : 2 * b / a < R ^ 2 := by
    have hsq := pow_lt_pow_left₀ hR_sqrt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hb_lt : b / R < a * R / 2 := by
    rw [div_lt_div_iff₀ hR_pos zero_lt_two]
    have hmul := (div_lt_iff₀ ha).mp hR_sq
    linarith
  refine ⟨fun s₁ _ s₂ _ hs ↦ min_le_min_right _ (by gcongr),
    by simp [min_eq_left haR_pos.le],
    fun s hs ↦ lt_min (div_pos (mul_pos hγ hs) hden_pos) haR_pos,
    fun x ↦ ⟨hqc.apply_xStar_le x, ?_⟩⟩
  by_cases hxR : ‖x‖ ≤ R
  · refine (min_le_left _ _).trans ?_
    have hdist : ‖x - xStar‖ ≤ R + ‖xStar‖ := by
      calc ‖x - xStar‖ ≤ ‖x‖ + ‖xStar‖ := norm_sub_le x xStar
        _ ≤ R + ‖xStar‖ := by gcongr
    have hqc_x := hqc.sub_le_div_mul_norm x
    have hbound : f x - f xStar ≤ (1 / γ) * ‖gradf x‖ * (R + ‖xStar‖) :=
      hqc_x.trans (mul_le_mul_of_nonneg_left hdist
        (mul_nonneg (one_div_nonneg.mpr hγ.le) (norm_nonneg _)))
    rw [div_le_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_left hbound hγ.le
    rwa [← mul_assoc, ← mul_assoc, mul_one_div_cancel hγ.ne', one_mul] at hmul
  · refine (min_le_right _ _).trans ?_
    have hR_lt_x : R < ‖x‖ := not_le.mp hxR
    have hx_pos : 0 < ‖x‖ := hR_pos.trans hR_lt_x
    have hd_x := (hdiss.ineq x).trans (real_inner_le_norm x (gradf x))
    have hdiv : a * ‖x‖ - b / ‖x‖ ≤ ‖gradf x‖ := by
      have hmul := mul_le_mul_of_nonneg_right hd_x (one_div_nonneg.mpr hx_pos.le)
      have hx0 : ‖x‖ ≠ 0 := hx_pos.ne'
      have hlhs : (a * ‖x‖ ^ 2 - b) * (1 / ‖x‖) = a * ‖x‖ - b / ‖x‖ := by
        field_simp
      have hrhs : ‖x‖ * ‖gradf x‖ * (1 / ‖x‖) = ‖gradf x‖ := by
        field_simp
      rw [hlhs, hrhs] at hmul
      exact hmul
    have haR_lt : a * R ≤ a * ‖x‖ := mul_le_mul_of_nonneg_left hR_lt_x.le ha.le
    have hb_div : b / ‖x‖ ≤ b / R :=
      div_le_div_of_nonneg_left hb.le hR_pos hR_lt_x.le
    linarith

/-- On a proper real inner product space, `TauCeti.IsPolyakLojasiewicz m (f xStar) f gradf`,
`Optimization.IsQuasarConvexUnique γ f gradf xStar`, and `TauCeti.HasLipschitzGrad L f gradf`
imply `Optimization.IsDissipativeGrad (γ * m / 8)`
`(1 + (γ * m / 4 + L ^ 2 / (γ * m)) * ‖xStar‖ ^ 2) gradf`. -/
theorem isDissipativeGrad_of_isPolyakLojasiewicz_of_isQuasarConvexAt_of_hasLipschitzGrad
    [ProperSpace E] {m γ L : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hpl : IsPolyakLojasiewicz m (f xStar) f gradf)
    (hqc : IsQuasarConvexUnique γ f gradf xStar)
    (hsmooth : HasLipschitzGrad L f gradf) :
    IsDissipativeGrad (γ * m / 8) (1 + (γ * m / 4 + L ^ 2 / (γ * m)) * ‖xStar‖ ^ 2) gradf := by
  have hrsi := isRestrictedSecant_of_isPolyakLojasiewicz_of_isQuasarConvexAt_of_hasLipschitzGrad
    hpl hqc hsmooth
  have hγ : 0 < γ := hqc.gamma_pos
  have hm : 0 < m := hpl.pos
  have hμ : 0 < γ * m / 2 := hrsi.pos
  have hb_pos : 0 < 1 + (γ * m / 4 + L ^ 2 / (γ * m)) * ‖xStar‖ ^ 2 := by positivity
  refine ⟨by positivity, hb_pos, fun x ↦ ?_⟩
  have hsplit : ⟪x, gradf x⟫_ℝ = ⟪gradf x, x - xStar⟫_ℝ + ⟪xStar, gradf x⟫_ℝ := by
    calc ⟪x, gradf x⟫_ℝ = ⟪gradf x, x⟫_ℝ := real_inner_comm (gradf x) x
      _ = ⟪gradf x, (x - xStar) + xStar⟫_ℝ := by rw [sub_add_cancel]
      _ = ⟪gradf x, x - xStar⟫_ℝ + ⟪gradf x, xStar⟫_ℝ := inner_add_right _ _ _
      _ = ⟪gradf x, x - xStar⟫_ℝ + ⟪xStar, gradf x⟫_ℝ := by rw [real_inner_comm (gradf x) xStar]
  have hg_lip : ‖gradf x‖ ≤ L * ‖x - xStar‖ := by
    have hlip := hsmooth.lipschitz x xStar
    rwa [hrsi.grad_xStar_eq_zero, sub_zero] at hlip
  have hcs : -⟪xStar, gradf x⟫_ℝ ≤ L * ‖xStar‖ * ‖x - xStar‖ := by
    have hcs0 : -⟪xStar, gradf x⟫_ℝ ≤ ‖xStar‖ * ‖gradf x‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm xStar (gradf x))
    have hmul : ‖xStar‖ * ‖gradf x‖ ≤ ‖xStar‖ * (L * ‖x - xStar‖) :=
      mul_le_mul_of_nonneg_left hg_lip (norm_nonneg _)
    linarith
  have hyoung : L * ‖xStar‖ * ‖x - xStar‖ ≤
      (γ * m / 4) * ‖x - xStar‖ ^ 2 + L ^ 2 / (γ * m) * ‖xStar‖ ^ 2 := by
    have hsq : 0 ≤ ((γ * m) * ‖x - xStar‖ - 2 * L * ‖xStar‖) ^ 2 / (4 * (γ * m)) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have halg : ((γ * m) * ‖x - xStar‖ - 2 * L * ‖xStar‖) ^ 2 / (4 * (γ * m)) =
        (γ * m / 4) * ‖x - xStar‖ ^ 2 - L * ‖xStar‖ * ‖x - xStar‖ +
          L ^ 2 / (γ * m) * ‖xStar‖ ^ 2 := by
      have hγm0 : γ * m ≠ 0 := (mul_pos hγ hm).ne'
      field_simp
      ring
    linarith
  have htri : ‖x‖ ^ 2 ≤ 2 * ‖x - xStar‖ ^ 2 + 2 * ‖xStar‖ ^ 2 := by
    have h1 : ‖x‖ ≤ ‖x - xStar‖ + ‖xStar‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - xStar) xStar
    have h2 : ‖x‖ ^ 2 ≤ (‖x - xStar‖ + ‖xStar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖x - xStar‖ - ‖xStar‖)]
  have htri_mul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ γ * m / 8)
  have hrsi_x := hrsi.mul_norm_sq_le_inner_grad x
  linarith

/-- Self-bounding gradient transfer inequality: if `0 ≤ K`, `f` has Fréchet gradient `gradf`,
`xStar` minimizes `f` globally, and `‖gradf x‖ ^ 2 ≤ K * (f x - f xStar)` for all `x : E`, then
`f x - f xStar ≤ K * ‖x - xStar‖ ^ 2 / 4` and `‖gradf x‖ ≤ K * ‖x - xStar‖ / 2` for every
`x : E`. -/
theorem sub_le_of_sq_norm_grad_le_mul_sub {K : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hK : 0 ≤ K) (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hmin : IsMinOn f Set.univ xStar)
    (hself : ∀ x : E, ‖gradf x‖ ^ 2 ≤ K * (f x - f xStar)) (x : E) :
    f x - f xStar ≤ K * ‖x - xStar‖ ^ 2 / 4 ∧ ‖gradf x‖ ≤ K * ‖x - xStar‖ / 2 := by
  let φ : ℝ → ℝ := fun t ↦ f (xStar + t • (x - xStar)) - f xStar
  let M : ℝ := K * ‖x - xStar‖ ^ 2
  have hM : 0 ≤ M := mul_nonneg hK (sq_nonneg _)
  have hφ_nn : ∀ t : ℝ, 0 ≤ φ t := fun t ↦
    sub_nonneg.mpr (hmin (Set.mem_univ (xStar + t • (x - xStar))))
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ ⟪gradf (xStar + t • (x - xStar)), x - xStar⟫_ℝ t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ xStar + s • (x - xStar)) (x - xStar) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - xStar)).const_add xStar
    exact ((hd (xStar + t • (x - xStar))).comp_hasDerivAt t hline).sub_const (f xStar)
  have hsqrt_le : Real.sqrt (φ 1) ≤ Real.sqrt M / 2 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ψ : ℝ → ℝ := fun t ↦ Real.sqrt (φ t + ε ^ 2)
    have hψ_deriv : ∀ t : ℝ,
        HasDerivAt ψ
          (⟪gradf (xStar + t • (x - xStar)), x - xStar⟫_ℝ / (2 * ψ t)) t := fun t ↦ by
      have hpos : φ t + ε ^ 2 ≠ 0 := by positivity [hφ_nn t]
      simpa [ψ] using ((hφ_deriv t).add_const (ε ^ 2)).sqrt hpos
    have hψ_bound : ∀ t : ℝ, deriv ψ t ≤ Real.sqrt M / 2 := fun t ↦ by
      rw [(hψ_deriv t).deriv]
      have hψ_pos : 0 < ψ t := Real.sqrt_pos.mpr (by positivity [hφ_nn t])
      rw [div_le_div_iff₀ (mul_pos two_pos hψ_pos) two_pos]
      have hcs : ⟪gradf (xStar + t • (x - xStar)), x - xStar⟫_ℝ ≤
          ‖gradf (xStar + t • (x - xStar))‖ * ‖x - xStar‖ :=
        real_inner_le_norm _ _
      have hsq1 : (‖gradf (xStar + t • (x - xStar))‖ * ‖x - xStar‖) ^ 2 ≤
          M * (φ t + ε ^ 2) := by
        calc (‖gradf (xStar + t • (x - xStar))‖ * ‖x - xStar‖) ^ 2
            = ‖gradf (xStar + t • (x - xStar))‖ ^ 2 * ‖x - xStar‖ ^ 2 := by ring
          _ ≤ (K * φ t) * ‖x - xStar‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (hself _) (sq_nonneg _)
          _ = M * φ t := by dsimp only [M]; ring
          _ ≤ M * (φ t + ε ^ 2) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg ε)) hM
      have hsq2 : M * (φ t + ε ^ 2) = (Real.sqrt M * ψ t) ^ 2 := by
        dsimp only [ψ]
        rw [mul_pow, Real.sq_sqrt hM, Real.sq_sqrt (by positivity [hφ_nn t])]
      have hroot : ‖gradf (xStar + t • (x - xStar))‖ * ‖x - xStar‖ ≤ Real.sqrt M * ψ t :=
        (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (Real.sqrt_nonneg _) hψ_pos.le)).mp (hsq1.trans_eq hsq2)
      linarith
    have hmvt := image_sub_le_mul_sub_of_deriv_le (fun t ↦ (hψ_deriv t).differentiableAt)
      hψ_bound zero_le_one
    have hψ0 : ψ 0 = ε := by
      have hφ0 : φ 0 = 0 := by simp [φ]
      simp [ψ, hφ0, Real.sqrt_sq hε.le]
    have hle1 : Real.sqrt (φ 1) ≤ ψ 1 :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
    linarith
  have hgap : f x - f xStar ≤ K * ‖x - xStar‖ ^ 2 / 4 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (hφ_nn 1), div_pow, Real.sq_sqrt hM] at hsq
    have hφ1 : φ 1 = f x - f xStar := by simp [φ]
    rw [hφ1] at hsq
    dsimp only [M] at hsq
    linarith
  have hnorm : ‖gradf x‖ ≤ K * ‖x - xStar‖ / 2 := by
    have hsq1 : ‖gradf x‖ ^ 2 ≤ (K * ‖x - xStar‖ / 2) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hgap hK
      calc ‖gradf x‖ ^ 2 ≤ K * (f x - f xStar) := hself x
        _ ≤ K * (K * ‖x - xStar‖ ^ 2 / 4) := hmul
        _ = (K * ‖x - xStar‖ / 2) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq1
  exact ⟨hgap, hnorm⟩

end InnerProduct

end Implications

/-! ### 5. Nonconvex restricted-secant witness on `ℝ` -/

section Witness

/-- Smooth 1D nonconvex restricted-secant witness `x ↦ x ^ 2 / 2 + 8 * log (1 + x ^ 2)`. -/
noncomputable def nonconvexRsiWitness (x : ℝ) : ℝ :=
  x ^ 2 / 2 + 8 * Real.log (1 + x ^ 2)

/-- Definitional formula for `Optimization.nonconvexRsiWitness`. -/
theorem nonconvexRsiWitness_def (x : ℝ) :
    nonconvexRsiWitness x = x ^ 2 / 2 + 8 * Real.log (1 + x ^ 2) := by
  rfl

@[simp, grind =]
theorem nonconvexRsiWitness_apply (x : ℝ) :
    nonconvexRsiWitness x = x ^ 2 / 2 + 8 * Real.log (1 + x ^ 2) := by
  rfl

/-- `Optimization.nonconvexRsiWitness` satisfies `Optimization.IsRestrictedSecant 1` at `0` with
derivative `x ↦ x + 16 * x / (1 + x ^ 2)` while failing global convexity on `Set.univ`. -/
theorem isRestrictedSecant_nonconvexRsiWitness_and_not_convexOn :
    IsRestrictedSecant 1 nonconvexRsiWitness (fun x ↦ x + 16 * x / (1 + x ^ 2)) 0 ∧
      ¬ ConvexOn ℝ Set.univ nonconvexRsiWitness := by
  refine ⟨⟨zero_lt_one, fun x ↦ ?_, fun x _ ↦ ?_, fun x ↦ ?_⟩, fun hconv ↦ ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      have h := ((hasDerivAt_id x).pow 2).div_const 2
      refine h.congr_deriv ?_
      simp
    have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      have h := ((hasDerivAt_id x).pow 2).const_add 1
      refine h.congr_deriv ?_
      simp
    have hpos : 1 + x ^ 2 ≠ 0 := by positivity
    have h2 : HasDerivAt (fun t : ℝ ↦ 8 * Real.log (1 + t ^ 2)) (16 * x / (1 + x ^ 2)) x := by
      have h := (hpoly.log hpos).const_mul 8
      refine h.congr_deriv ?_
      ring
    have heq : (fun t : ℝ ↦ t ^ 2 / 2 + 8 * Real.log (1 + t ^ 2)) = nonconvexRsiWitness :=
      funext fun t ↦ (nonconvexRsiWitness_def t).symm
    have hsum : HasDerivAt nonconvexRsiWitness (x + 16 * x / (1 + x ^ 2)) x :=
      heq ▸ h1.add h2
    refine hsum.hasFDerivAt.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, innerSL_apply_apply,
      Real.inner_apply]
    ring
  · change nonconvexRsiWitness 0 ≤ nonconvexRsiWitness x
    have hf0 : nonconvexRsiWitness 0 = 0 := by simp
    rw [hf0, nonconvexRsiWitness_def]
    have hlog : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by linarith [sq_nonneg x])
    positivity
  · simp only [sub_zero, mul_zero, zero_add, zero_div, one_mul, Real.norm_eq_abs, sq_abs,
      Real.inner_apply]
    have hnn : 0 ≤ 16 * x ^ 2 / (1 + x ^ 2) := by positivity
    linarith [show (x + 16 * x / (1 + x ^ 2)) * x = x ^ 2 + 16 * x ^ 2 / (1 + x ^ 2) by ring]
  · have hmid := hconv.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (3 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, nonconvexRsiWitness_apply] at hmid
    have harg : (1 / 2 : ℝ) * 1 + (1 / 2) * 3 = 2 := by norm_num
    rw [harg] at hmid
    norm_num at hmid
    have hlog_sum : Real.log 2 + Real.log 10 = Real.log 20 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have hlog_sub : Real.log 5 - Real.log 20 / 2 = Real.log (5 / 4) / 2 := by
      have h25 : Real.log 5 * 2 = Real.log 25 := by
        rw [mul_comm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
        norm_num
      have hdiv : Real.log 25 - Real.log 20 = Real.log (5 / 4) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hlog_lb : (1 / 5 : ℝ) ≤ Real.log (5 / 4) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
      norm_num at h
      exact h
    linarith

end Witness

end Optimization
