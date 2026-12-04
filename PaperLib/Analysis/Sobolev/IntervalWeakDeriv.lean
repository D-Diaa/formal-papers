module

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Higher-Order One-Dimensional Weak Derivatives, Traces, and `C^4` Lifting on `(a, b)`

This module develops scalar higher-order weak derivative operators, the exact Pythagorean `H^2`
norm identity, bounded endpoint trace functionals up to order `3`, and classical `C^4([a, b])` /
`C^4(ℝ)` lifting into `W^{4,p}(a, b) = TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4` for
`1 ≤ p ≤ ∞`.

## Main declarations

* `Sobolev.secondDerivLpL`, `Sobolev.secondDerivLp`, `Sobolev.norm_secondDerivLp`,
  `Sobolev.norm_sq_h2_eq_pythagorean`: scalar weak second-derivative operator `D^2_{L^p}`,
  isometric norm identification with `Wkp.iteratedGradient 1`, and exact Pythagorean `H^2(a, b)`
  squared-norm identity.
* `Sobolev.weakDerivL`, `Sobolev.weakDeriv`, `Sobolev.lowerOrder_weakDeriv`,
  `Sobolev.value_weakDeriv`: recursive scalar weak derivative operators
  `∂_x^{(k)} : W^{k+1,p}(a, b) →L[ℝ] W^{k,p}(a, b)` for all `k ≥ 0`.
* `Sobolev.secondDerivH2L`, `Sobolev.secondDerivH2`, `Sobolev.fourthDerivLpL`,
  `Sobolev.fourthDerivLp`, `Sobolev.lowerOrder4To2L`, `Sobolev.value_secondDerivH2`: second- and
  fourth-order weak derivative operators on `W^{4,p}(a, b)` and compatibility with lower-order
  forgetting.
* `Sobolev.traceLeft0L`, `Sobolev.traceRight0L`, `Sobolev.traceLeft1L`, `Sobolev.traceRight1L`,
  `Sobolev.trace4Left0L`, `Sobolev.trace4Right0L`, `Sobolev.trace4Left1L`,
  `Sobolev.trace4Right1L`, `Sobolev.trace4Left2L`, `Sobolev.trace4Right2L`,
  `Sobolev.trace4Left3L`, `Sobolev.trace4Right3L`: continuous linear endpoint trace functionals on
  `W^{2,p}(a, b)` and `W^{4,p}(a, b)`.
* `Sobolev.exists_four_of_contDiffOn_Icc`, `Sobolev.exists_four_of_contDiff`: classical
  `C^4([a, b])` and `C^4(ℝ)` lifting into `W^{4,p}(a, b)` matching all endpoint traces of orders
  `0..3` and the fourth derivative a.e. on `(a, b)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace Sobolev

open TauCeti

private def evalInnerOne : (k : ℕ) → IteratedGradient ℝ (k + 1) →L[ℝ] IteratedGradient ℝ k
  | 0 => ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  | k + 1 =>
      ContinuousLinearMap.compL ℝ ℝ (IteratedGradient ℝ (k + 1)) (IteratedGradient ℝ k)
        (evalInnerOne k)

private structure WeakDerivStageSucc (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) where
  op : Wkp volume (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) p (m + 2) →L[ℝ]
    Wkp volume (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) p (m + 1)
  grad_eq : ∀ u : Wkp volume (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) p (m + 2),
    Wkp.iteratedGradient (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p) m (op u) =
      (ContinuousLinearMap.compLpL (p := p) (volume.restrict (Ioo a b)) (evalInnerOne m))
        (Wkp.iteratedGradient (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p) (m + 1) u)

section GeneralP

variable (a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Continuous linear scalar weak second-derivative projection
`D^2_{L^p} : W^{2,p}(a, b) →L[ℝ] L^p(a, b)`. -/
def secondDerivLpL :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 →L[ℝ] Lp ℝ p (volume.restrict (Ioo a b)) :=
  W1p.gradientL.comp (Wkp.derivW1pL a b p)

/-- Scalar weak second derivative of `u ∈ W^{2,p}(a, b)` in `L^p(a, b)`. -/
def secondDerivLp (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Lp ℝ p (volume.restrict (Ioo a b)) :=
  secondDerivLpL a b p u

/-- Evaluation of `secondDerivLpL` coincides with `secondDerivLp`. -/
theorem secondDerivLpL_apply (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    secondDerivLpL a b p u = secondDerivLp a b p u := by
  rfl

/-- Characterization of `secondDerivLp` as evaluation of `Wkp.iteratedGradient 1 u` at `1`. -/
theorem secondDerivLp_eq (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    secondDerivLp a b p u =
      ContinuousLinearMap.compLpL (p := p) (volume.restrict (Ioo a b))
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (Wkp.iteratedGradient 1 u) := by
  change W1p.gradientL (Wkp.derivW1pL a b p u) = _; rw [W1p.gradientL_apply]; apply Lp.ext
  filter_upwards [Wkp.gradient_derivW1pL_ae u,
    ContinuousLinearMap.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (Wkp.iteratedGradient 1 u)] with x hx1 hx2
  rw [hx1, hx2, ContinuousLinearMap.apply_apply]

/-- Pointwise a.e. characterization of `secondDerivLp` on `(a, b)`. -/
theorem secondDerivLp_ae (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    (secondDerivLp a b p u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.iteratedGradient 1 u x 1 := by
  rw [secondDerivLp_eq]
  exact ContinuousLinearMap.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (Wkp.iteratedGradient 1 u)

/-- Identification `secondDerivLp a b p u = W1p.gradient (Wkp.derivW1pL a b p u)`. -/
theorem secondDerivLp_eq_gradient (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    secondDerivLp a b p u = W1p.gradient (Wkp.derivW1pL a b p u) := by
  change W1p.gradientL (Wkp.derivW1pL a b p u) = _
  rw [W1p.gradientL_apply]

/-- Isometric identification of the scalar weak second derivative in `L^p(a, b)` with the
operator-valued weak Hessian in `L^p(a, b; ℝ →L[ℝ] ℝ)`. -/
theorem norm_secondDerivLp (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    ‖secondDerivLp a b p u‖ = ‖Wkp.iteratedGradient 1 u‖ := by
  rw [secondDerivLp_eq, Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
    (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 u)) ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (Wkp.iteratedGradient 1 u)] with x hx
  rw [hx, ContinuousLinearMap.apply_apply, Real.norm_eq_abs]; symm
  refine le_antisymm ?_ (by simpa using (Wkp.iteratedGradient 1 u x).le_opNorm (1 : ℝ))
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
  have hv : Wkp.iteratedGradient 1 u x v = v * Wkp.iteratedGradient 1 u x 1 := by
    simpa only [smul_eq_mul, mul_one] using map_smul (Wkp.iteratedGradient 1 u x) v (1 : ℝ)
  rw [hv, Real.norm_eq_abs, abs_mul, mul_comm, Real.norm_eq_abs]

/-- Exact Pythagorean `H^2(a, b)` squared-norm decomposition at `p = 2`:
`‖u‖_{H²}² = ‖u‖_{L²}² + ‖u'‖_{L²}² + ‖D²_{L²} u‖_{L²}²`. -/
theorem norm_sq_h2_eq_pythagorean (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    ‖u‖ ^ 2 = ‖Wkp.value 2 u‖ ^ 2 + ‖W1p.gradient (Wkp.lowerOrder 1 u)‖ ^ 2 +
      ‖secondDerivLp a b 2 u‖ ^ 2 := by
  rw [norm_secondDerivLp, Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u,
    Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 (Wkp.lowerOrder 1 u),
    Wkp.lowerOrder_zero, Wkp.iteratedGradient_zero, Wkp.value_lowerOrder_one]

private def weakDerivStageStep (m : ℕ) (prev : WeakDerivStageSucc a b p m) :
    WeakDerivStageSucc a b p (m + 1) :=
  let topL : Wkp volume (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) p (m + 3) →L[ℝ]
      Lp (IteratedGradient ℝ (m + 1)) p (volume.restrict (Ioo a b)) :=
    (ContinuousLinearMap.compLpL (p := p) (volume.restrict (Ioo a b))
      (evalInnerOne (m + 1))).comp (Wkp.iteratedGradientL (m + 2))
  have hweak : ∀ u : Wkp volume (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) p (m + 3),
      HasWeakFDerivOn volume (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ)
        (Wkp.iteratedGradient m (prev.op (Wkp.lowerOrder (m + 2) u))) (topL u) := fun u ↦ by
    rw [prev.grad_eq (Wkp.lowerOrder (m + 2) u)]
    have hH := (Wkp.hasWeakFDerivOn_iteratedGradient (m + 1) u).clm_comp (evalInnerOne m)
    refine (hH.congr_ae (ContinuousLinearMap.coeFn_compLpL
      (μ := volume.restrict (Ioo a b)) (p := p) (evalInnerOne m)
      (Wkp.iteratedGradient (m + 1) (Wkp.lowerOrder (m + 2) u))).symm).congr_ae_deriv ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL
      (μ := volume.restrict (Ioo a b)) (p := p) (evalInnerOne (m + 1))
      (Wkp.iteratedGradient (m + 2) u)] with x hx
    dsimp [topL]; rw [Wkp.iteratedGradientL_apply, hx]; ext; rfl
  { op := LinearMap.mkContinuous
        { toFun := fun u ↦ Wkp.mk m (prev.op (Wkp.lowerOrder (m + 2) u)) (topL u) (hweak u)
          map_add' := fun u w ↦ by
            apply Wkp.ext (m + 2)
            rw [Wkp.value_add, Wkp.value_mk, Wkp.value_mk, Wkp.value_mk, ← Wkp.lowerOrderL_apply,
              map_add, map_add, Wkp.value_add, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]
          map_smul' := fun c u ↦ by
            apply Wkp.ext (m + 2)
            rw [Wkp.value_smul, Wkp.value_mk, Wkp.value_mk, ← Wkp.lowerOrderL_apply, map_smul,
              map_smul, Wkp.value_smul, Wkp.lowerOrderL_apply, RingHom.id_apply] }
        (‖prev.op‖ + ‖topL‖) fun u ↦ by
          have h1 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient (m + 1)
            (Wkp.mk m (prev.op (Wkp.lowerOrder (m + 2) u)) (topL u) (hweak u))
          rw [Wkp.lowerOrder_mk, Wkp.iteratedGradient_mk] at h1
          have h2 : ‖prev.op (Wkp.lowerOrder (m + 2) u)‖ ≤ ‖prev.op‖ * ‖u‖ :=
            (prev.op.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le (m + 2) u) (norm_nonneg _))
          have h3 : ‖topL u‖ ≤ ‖topL‖ * ‖u‖ := topL.le_opNorm u
          calc ‖Wkp.mk m (prev.op (Wkp.lowerOrder (m + 2) u)) (topL u) (hweak u)‖
              ≤ ‖prev.op (Wkp.lowerOrder (m + 2) u)‖ + ‖topL u‖ := h1
            _ ≤ ‖prev.op‖ * ‖u‖ + ‖topL‖ * ‖u‖ := add_le_add h2 h3
            _ = (‖prev.op‖ + ‖topL‖) * ‖u‖ := by ring,
    grad_eq := fun u ↦ by
      change Wkp.iteratedGradient (m + 1)
        (Wkp.mk m (prev.op (Wkp.lowerOrder (m + 2) u)) (topL u) (hweak u)) = _
      rw [Wkp.iteratedGradient_mk]; dsimp [topL]; rw [Wkp.iteratedGradientL_apply] }

private def weakDerivStageSucc : (m : ℕ) → WeakDerivStageSucc a b p m
  | 0 => WeakDerivStageSucc.mk (Wkp.derivW1pL a b p) fun u ↦ by
      rw [Wkp.iteratedGradient_zero]
      have h := secondDerivLp_eq a b p u
      dsimp [secondDerivLp, secondDerivLpL] at h
      rwa [W1p.gradientL_apply] at h
  | m + 1 => weakDerivStageStep a b p m (weakDerivStageSucc m)

/-- Continuous linear one-dimensional weak derivative operator
`∂_x^{(k)} : W^{k+1,p}(a, b) →L[ℝ] W^{k,p}(a, b)` for every `k ≥ 0`. -/
def weakDerivL : (k : ℕ) →
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1) →L[ℝ] Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k
  | 0 => W1p.gradientL
  | m + 1 => (weakDerivStageSucc a b p m).op

/-- One-dimensional weak derivative `∂_x^{(k)} u ∈ W^{k,p}(a, b)`. -/
def weakDeriv (k : ℕ) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 1)) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k :=
  weakDerivL a b p k u

/-- At order `k = 0`, `weakDeriv` coincides with the first-order weak gradient `W1p.gradient`. -/
@[simp]
theorem weakDeriv_zero (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 1) :
    weakDeriv a b p 0 u = W1p.gradient u := by
  exact W1p.gradientL_apply u

/-- At order `k = 1`, `weakDeriv` coincides with `Wkp.derivW1pL`. -/
@[simp]
theorem weakDeriv_one (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    weakDeriv a b p 1 u = Wkp.derivW1pL a b p u := by
  rfl

/-- Commutation of `weakDeriv` with the lower-order forgetting map `Wkp.lowerOrder`. -/
theorem lowerOrder_weakDeriv : (k : ℕ) → ∀ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 2),
    Wkp.lowerOrder k (weakDeriv a b p (k + 1) u) = weakDeriv a b p k (Wkp.lowerOrder (k + 1) u)
  | 0, u => by
      rw [weakDeriv_one, weakDeriv_zero, Wkp.lowerOrder_zero (Wkp.derivW1pL a b p u)]
      exact Wkp.value_derivW1pL u
  | m + 1, u => by
      dsimp [weakDeriv, weakDerivL, weakDerivStageSucc, weakDerivStageStep]
      exact Wkp.lowerOrder_mk _ _ _ _

/-- The `L^p` value of `∂_x^{(k+1)} u` equals `∂_x^{(k)}(Wkp.lowerOrder (k + 1) u)`. -/
theorem value_weakDeriv (k : ℕ) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (k + 2)) :
    Wkp.value (k + 1) (weakDeriv a b p (k + 1) u) =
      Wkp.value k (weakDeriv a b p k (Wkp.lowerOrder (k + 1) u)) := by
  rw [Wkp.value_succ k (weakDeriv a b p (k + 1) u), lowerOrder_weakDeriv]

/-- Continuous linear second-derivative operator `D^2_{H^2} : W^{4,p}(a, b) →L[ℝ] W^{2,p}(a, b)`. -/
def secondDerivH2L :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 :=
  (weakDerivL a b p 2).comp (weakDerivL a b p 3)

/-- Second-derivative map `D^2_{H^2} u ∈ W^{2,p}(a, b)` for `u ∈ W^{4,p}(a, b)`. -/
def secondDerivH2 (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 :=
  secondDerivH2L a b p u

/-- Evaluation of `secondDerivH2L` coincides with `secondDerivH2`. -/
theorem secondDerivH2L_apply (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    secondDerivH2L a b p u = secondDerivH2 a b p u := by
  rfl

/-- Continuous linear fourth-derivative operator `D^4_{L^p} : W^{4,p}(a, b) →L[ℝ] L^p(a, b)`. -/
def fourthDerivLpL :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] Lp ℝ p (volume.restrict (Ioo a b)) :=
  (secondDerivLpL a b p).comp (secondDerivH2L a b p)

/-- Scalar weak fourth derivative `D^4_{L^p} u ∈ L^p(a, b)` for `u ∈ W^{4,p}(a, b)`. -/
def fourthDerivLp (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    Lp ℝ p (volume.restrict (Ioo a b)) :=
  fourthDerivLpL a b p u

/-- Evaluation of `fourthDerivLpL` coincides with `fourthDerivLp`. -/
theorem fourthDerivLpL_apply (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    fourthDerivLpL a b p u = fourthDerivLp a b p u := by
  rfl

/-- Characterization of `fourthDerivLp` as `secondDerivLp` applied to `secondDerivH2`. -/
theorem fourthDerivLp_eq_secondDerivLp (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    fourthDerivLp a b p u = secondDerivLp a b p (secondDerivH2 a b p u) := by
  rfl

/-- Continuous linear lower-order forgetting map
`Π_{4 → 2} : W^{4,p}(a, b) →L[ℝ] W^{2,p}(a, b)`. -/
def lowerOrder4To2L :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 :=
  (Wkp.lowerOrderL 2).comp (Wkp.lowerOrderL 3)

/-- Evaluation of `lowerOrder4To2L` in terms of `Wkp.lowerOrder`. -/
theorem lowerOrder4To2L_apply (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    lowerOrder4To2L a b p u = Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u) := by
  dsimp [lowerOrder4To2L]
  rw [Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]

/-- The `L^p` value of `D^2_{H^2} u` coincides with `D^2_{L^p}(Π_{4 → 2} u)`. -/
theorem value_secondDerivH2 (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    Wkp.value 2 (secondDerivH2 a b p u) = secondDerivLp a b p (lowerOrder4To2L a b p u) := by
  rw [lowerOrder4To2L_apply]
  dsimp [secondDerivH2, secondDerivH2L]
  have h1 := value_weakDeriv a b p 1 (weakDeriv a b p 3 u)
  have h2 := congrArg (weakDeriv a b p 1) (lowerOrder_weakDeriv a b p 2 u)
  have h3 := value_weakDeriv a b p 0 (weakDeriv a b p 2 (Wkp.lowerOrder 3 u))
  have h4 := congrArg (weakDeriv a b p 0) (lowerOrder_weakDeriv a b p 1 (Wkp.lowerOrder 3 u))
  have h4' := congrArg (weakDeriv a b p 0)
    (weakDeriv_one a b p (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u)))
  have h5 : W1p.gradient (Wkp.derivW1pL a b p (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u))) =
      secondDerivLp a b p (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u)) :=
    (W1p.gradientL_apply (Wkp.derivW1pL a b p (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u)))).symm
  exact h1.trans ((congrArg (Wkp.value 1) h2).trans (h3.trans ((congrArg (Wkp.value 0) h4).trans
    ((congrArg (Wkp.value 0) h4').trans
      ((Wkp.value_zero _).trans ((weakDeriv_zero a b p _).trans h5))))))

end GeneralP

section TracesAndC4

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Left endpoint value trace `τ_a^0 : W^{2,p}(a, b) →L[ℝ] ℝ`. -/
def traceLeft0L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 →L[ℝ] ℝ :=
  ((ContinuousMap.evalCLM ℝ ⟨a, left_mem_Icc.2 hab.le⟩).comp
    (W1p.intervalRepresentativeL hab)).comp (Wkp.lowerOrderL 1)

/-- Right endpoint value trace `τ_b^0 : W^{2,p}(a, b) →L[ℝ] ℝ`. -/
def traceRight0L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 →L[ℝ] ℝ :=
  ((ContinuousMap.evalCLM ℝ ⟨b, right_mem_Icc.2 hab.le⟩).comp
    (W1p.intervalRepresentativeL hab)).comp (Wkp.lowerOrderL 1)

/-- Left endpoint first-derivative trace `τ_a^1 : W^{2,p}(a, b) →L[ℝ] ℝ`. -/
def traceLeft1L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ ⟨a, left_mem_Icc.2 hab.le⟩).comp (Wkp.derivIntervalRepresentativeL hab)

/-- Right endpoint first-derivative trace `τ_b^1 : W^{2,p}(a, b) →L[ℝ] ℝ`. -/
def traceRight1L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ ⟨b, right_mem_Icc.2 hab.le⟩).comp (Wkp.derivIntervalRepresentativeL hab)

/-- Order-0 left endpoint trace on `W^{4,p}(a, b)`. -/
def trace4Left0L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] ℝ :=
  (traceLeft0L hab).comp (lowerOrder4To2L a b p)

/-- Order-0 right endpoint trace on `W^{4,p}(a, b)`. -/
def trace4Right0L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] ℝ :=
  (traceRight0L hab).comp (lowerOrder4To2L a b p)

/-- Order-1 left endpoint trace on `W^{4,p}(a, b)`. -/
def trace4Left1L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] ℝ :=
  (traceLeft1L hab).comp (lowerOrder4To2L a b p)

/-- Order-1 right endpoint trace on `W^{4,p}(a, b)`. -/
def trace4Right1L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] ℝ :=
  (traceRight1L hab).comp (lowerOrder4To2L a b p)

/-- Order-2 left endpoint trace `u''(a)` on `W^{4,p}(a, b)`. -/
def trace4Left2L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] ℝ :=
  (traceLeft0L hab).comp (secondDerivH2L a b p)

/-- Order-2 right endpoint trace `u''(b)` on `W^{4,p}(a, b)`. -/
def trace4Right2L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] ℝ :=
  (traceRight0L hab).comp (secondDerivH2L a b p)

/-- Order-3 left endpoint trace `u'''(a)` on `W^{4,p}(a, b)`. -/
def trace4Left3L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] ℝ :=
  (traceLeft1L hab).comp (secondDerivH2L a b p)

/-- Order-3 right endpoint trace `u'''(b)` on `W^{4,p}(a, b)`. -/
def trace4Right3L (hab : a < b) : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 →L[ℝ] ℝ :=
  (traceRight1L hab).comp (secondDerivH2L a b p)

/-- Evaluation formula for `traceLeft0L`. -/
theorem traceLeft0L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    traceLeft0L hab u =
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) ⟨a, left_mem_Icc.2 hab.le⟩ := by
  change ContinuousMap.evalCLM ℝ ⟨a, left_mem_Icc.2 hab.le⟩
    (W1p.intervalRepresentativeL hab (Wkp.lowerOrderL 1 u)) = _
  rw [ContinuousMap.evalCLM_apply, Wkp.lowerOrderL_apply]

/-- Evaluation formula for `traceRight0L`. -/
theorem traceRight0L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    traceRight0L hab u =
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) ⟨b, right_mem_Icc.2 hab.le⟩ := by
  change ContinuousMap.evalCLM ℝ ⟨b, right_mem_Icc.2 hab.le⟩
    (W1p.intervalRepresentativeL hab (Wkp.lowerOrderL 1 u)) = _
  rw [ContinuousMap.evalCLM_apply, Wkp.lowerOrderL_apply]

/-- Evaluation formula for `traceLeft1L`. -/
theorem traceLeft1L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    traceLeft1L hab u = Wkp.derivIntervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ := by
  rfl

/-- Evaluation formula for `traceRight1L`. -/
theorem traceRight1L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    traceRight1L hab u = Wkp.derivIntervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ := by
  rfl

/-- Evaluation formula for `trace4Left0L`. -/
theorem trace4Left0L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Left0L hab u = W1p.intervalRepresentativeL hab
      (Wkp.lowerOrder 1 (lowerOrder4To2L a b p u)) ⟨a, left_mem_Icc.2 hab.le⟩ := by
  change traceLeft0L hab (lowerOrder4To2L a b p u) = _; rw [traceLeft0L_apply]

/-- Evaluation formula for `trace4Right0L`. -/
theorem trace4Right0L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Right0L hab u = W1p.intervalRepresentativeL hab
      (Wkp.lowerOrder 1 (lowerOrder4To2L a b p u)) ⟨b, right_mem_Icc.2 hab.le⟩ := by
  change traceRight0L hab (lowerOrder4To2L a b p u) = _; rw [traceRight0L_apply]

/-- Evaluation formula for `trace4Left1L`. -/
theorem trace4Left1L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Left1L hab u = Wkp.derivIntervalRepresentativeL hab
      (lowerOrder4To2L a b p u) ⟨a, left_mem_Icc.2 hab.le⟩ := by
  rfl

/-- Evaluation formula for `trace4Right1L`. -/
theorem trace4Right1L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Right1L hab u = Wkp.derivIntervalRepresentativeL hab
      (lowerOrder4To2L a b p u) ⟨b, right_mem_Icc.2 hab.le⟩ := by
  rfl

/-- Evaluation formula for `trace4Left2L`. -/
theorem trace4Left2L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Left2L hab u = W1p.intervalRepresentativeL hab
      (Wkp.lowerOrder 1 (secondDerivH2 a b p u)) ⟨a, left_mem_Icc.2 hab.le⟩ := by
  change traceLeft0L hab (secondDerivH2 a b p u) = _; rw [traceLeft0L_apply]

/-- Evaluation formula for `trace4Right2L`. -/
theorem trace4Right2L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Right2L hab u = W1p.intervalRepresentativeL hab
      (Wkp.lowerOrder 1 (secondDerivH2 a b p u)) ⟨b, right_mem_Icc.2 hab.le⟩ := by
  change traceRight0L hab (secondDerivH2 a b p u) = _; rw [traceRight0L_apply]

/-- Evaluation formula for `trace4Left3L`. -/
theorem trace4Left3L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Left3L hab u = Wkp.derivIntervalRepresentativeL hab
      (secondDerivH2 a b p u) ⟨a, left_mem_Icc.2 hab.le⟩ := by
  rfl

/-- Evaluation formula for `trace4Right3L`. -/
theorem trace4Right3L_apply (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Right3L hab u = Wkp.derivIntervalRepresentativeL hab
      (secondDerivH2 a b p u) ⟨b, right_mem_Icc.2 hab.le⟩ := by
  rfl

/-- Factorization of `trace4Left0L` through `lowerOrder4To2L` and `traceLeft0L`. -/
theorem trace4Left0L_eq (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Left0L hab u = traceLeft0L hab (lowerOrder4To2L a b p u) := by
  rfl

/-- Factorization of `trace4Left1L` through `lowerOrder4To2L` and `traceLeft1L`. -/
theorem trace4Left1L_eq (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Left1L hab u = traceLeft1L hab (lowerOrder4To2L a b p u) := by
  rfl

/-- Factorization of `trace4Left2L` through `secondDerivH2` and `traceLeft0L`. -/
theorem trace4Left2L_eq (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Left2L hab u = traceLeft0L hab (secondDerivH2 a b p u) := by
  rfl

/-- Factorization of `trace4Left3L` through `secondDerivH2` and `traceLeft1L`. -/
theorem trace4Left3L_eq (hab : a < b) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4) :
    trace4Left3L hab u = traceLeft1L hab (secondDerivH2 a b p u) := by
  rfl

/-- **Classical `C^4([a, b])` lifting to `W^{4,p}(a, b)`:** any function `f` of class `C^4` on
`[a, b]` lifts to an element `u ∈ W^{4,p}(a, b)` whose lower-order representatives agree everywhere
on `[a, b]` with `iteratedDerivWithin j f (Icc a b)` (`0 ≤ j ≤ 3`) and whose fourth weak
derivative `D^4_{L^p} u` agrees almost everywhere on `(a, b)` with
`iteratedDerivWithin 4 f (Icc a b)`. -/
theorem exists_four_of_contDiffOn_Icc (hab : a < b) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Icc a b)) :
    ∃ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4,
      (∀ t : Icc a b,
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (lowerOrder4To2L a b p u)) t =
          iteratedDerivWithin 0 f (Icc a b) t.1) ∧
      (∀ t : Icc a b, Wkp.derivIntervalRepresentativeL hab (lowerOrder4To2L a b p u) t =
          iteratedDerivWithin 1 f (Icc a b) t.1) ∧
      (∀ t : Icc a b, W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (secondDerivH2 a b p u)) t =
          iteratedDerivWithin 2 f (Icc a b) t.1) ∧
      (∀ t : Icc a b, Wkp.derivIntervalRepresentativeL hab (secondDerivH2 a b p u) t =
          iteratedDerivWithin 3 f (Icc a b) t.1) ∧
      (fourthDerivLp a b p u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        iteratedDerivWithin 4 f (Icc a b) := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  let d : ℕ → ℝ → ℝ := fun j ↦ iteratedDerivWithin j f (Icc a b)
  have hd_cont : ∀ j ≤ 4, ContinuousOn (d j) (Icc a b) := fun j hj ↦
    hf.continuousOn_iteratedDerivWithin (m := j) (by exact_mod_cast hj) hud
  have hd_memLp : ∀ j ≤ 4, MemLp (d j) p (volume.restrict (Ioo a b)) := fun j hj ↦
    (hd_cont j hj).memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self p
  have hf_open : ContDiffOn ℝ 4 f (Ioo a b) := hf.mono Ioo_subset_Icc_self
  have hd_open : ∀ j ≤ 4, EqOn (d j) (iteratedDeriv j f) (Ioo a b) := fun j hj x hx ↦
    iteratedDerivWithin_eq_iteratedDeriv hud
      ((hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)).of_le (by exact_mod_cast hj))
      (Ioo_subset_Icc_self hx)
  have h12 : ∃ w₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2,
      Wkp.value 2 w₀ =ᵐ[volume.restrict (Ioo a b)] d 0 ∧
      (W1p.gradient (Wkp.lowerOrder 1 w₀) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] d 1 ∧
      (fun x ↦ Wkp.iteratedGradient 1 w₀ x 1) =ᵐ[volume.restrict (Ioo a b)] d 2 := by
    obtain ⟨w₀, h0, h1, h2⟩ := Wkp.exists_two_of_contDiffOn (hf_open.of_le (by norm_num))
      (by simpa [d] using hd_memLp 0 (by norm_num))
      ((hd_memLp 1 (by norm_num)).ae_eq ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun x hx ↦ by rw [hd_open 1 (by norm_num) hx, iteratedDeriv_one])))
      ((hd_memLp 2 (by norm_num)).ae_eq ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun x hx ↦ hd_open 2 (by norm_num) hx)))
    refine ⟨w₀, h0.trans ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦
        (hd_open 0 (by norm_num) hx).symm)),
      h1.trans ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦ by
        rw [← iteratedDeriv_one]; exact (hd_open 1 (by norm_num) hx).symm)),
      h2.trans ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦
        (hd_open 2 (by norm_num) hx).symm))⟩
  have h234 : ∃ w₂ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2,
      Wkp.value 2 w₂ =ᵐ[volume.restrict (Ioo a b)] d 2 ∧
      (W1p.gradient (Wkp.lowerOrder 1 w₂) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] d 3 ∧
      (fun x ↦ Wkp.iteratedGradient 1 w₂ x 1) =ᵐ[volume.restrict (Ioo a b)] d 4 := by
    have hd3_eq : EqOn (d 3) (deriv (iteratedDeriv 2 f)) (Ioo a b) := fun x hx ↦
      (hd_open 3 (by norm_num) hx).trans (by rw [iteratedDeriv_succ (n := 2)])
    have hd4_eq : EqOn (d 4) (iteratedDeriv 2 (iteratedDeriv 2 f)) (Ioo a b) := fun x hx ↦
      (hd_open 4 (by norm_num) hx).trans (by
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
          iteratedDeriv_zero, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero])
    have hf2_open : ContDiffOn ℝ 2 (iteratedDeriv 2 f) (Ioo a b) := by
      change ContDiffOn ℝ ((2 : ℕ) : ℕ∞ω) (iteratedDeriv 2 f) (Ioo a b)
      rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (isOpen_Ioo.uniqueDiffOn (𝕜 := ℝ))]
      have hcongr : ∀ m ≤ 2, EqOn (iteratedDerivWithin m (iteratedDeriv 2 f) (Ioo a b))
          (d (m + 2)) (Ioo a b) := fun m hm x hx ↦ by
        rcases m with _ | _ | _ | m
        · rw [iteratedDerivWithin_zero]; exact (hd_open 2 (by norm_num) hx).symm
        · rw [iteratedDerivWithin_one, derivWithin_of_isOpen isOpen_Ioo hx]; exact (hd3_eq hx).symm
        · rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
          have hcongr1 : EqOn (derivWithin (iteratedDeriv 2 f) (Ioo a b)) (d 3) (Ioo a b) :=
            fun y hy ↦ by rw [derivWithin_of_isOpen isOpen_Ioo hy]; exact (hd3_eq hy).symm
          rw [derivWithin_congr hcongr1 (hcongr1 hx), derivWithin_of_isOpen isOpen_Ioo hx]
          have hev2 : d 3 =ᶠ[𝓝 x] deriv (iteratedDeriv 2 f) :=
            Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ hd3_eq hy
          rw [hev2.deriv_eq, ← iteratedDeriv_succ (n := 2), ← iteratedDeriv_succ (n := 3)]
          exact (hd_open 4 (by norm_num) hx).symm
        · omega
      refine ⟨fun m hm ↦ ((hd_cont (m + 2) (by omega)).mono Ioo_subset_Icc_self).congr
          (hcongr m hm), fun m hm ↦ ?_⟩
      exact ((hf.differentiableOn_iteratedDerivWithin (m := m + 2)
        (by exact_mod_cast (Nat.add_lt_add_right hm 2)) hud).mono Ioo_subset_Icc_self).congr
        (hcongr m hm.le)
    obtain ⟨w₂, h2, h3, h4⟩ := Wkp.exists_two_of_contDiffOn hf2_open
      ((hd_memLp 2 (by norm_num)).ae_eq ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun x hx ↦ hd_open 2 (by norm_num) hx)))
      ((hd_memLp 3 (by norm_num)).ae_eq ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun x hx ↦ hd3_eq hx)))
      ((hd_memLp 4 (by norm_num)).ae_eq ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun x hx ↦ hd4_eq hx)))
    refine ⟨w₂, h2.trans ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦
        (hd_open 2 (by norm_num) hx).symm)),
      h3.trans ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦
        (hd3_eq hx).symm)),
      h4.trans ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦
        (hd4_eq hx).symm))⟩
  obtain ⟨w₀, hw₀_0, hw₀_1, hw₀_2⟩ := h12
  obtain ⟨w₂, hw₂_2, hw₂_3, hw₂_4⟩ := h234
  let baseSR : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  let smul1 : (ℝ →L[ℝ] ℝ) →L[ℝ] IteratedGradient ℝ 2 :=
    ContinuousLinearMap.smulRightL ℝ ℝ (ℝ →L[ℝ] ℝ) (1 : ℝ →L[ℝ] ℝ)
  let constSmul1 : ℝ →L[ℝ] IteratedGradient ℝ 2 := smul1.comp baseSR
  let constSmul2 : ℝ →L[ℝ] IteratedGradient ℝ 3 :=
    (ContinuousLinearMap.smulRightL ℝ ℝ (IteratedGradient ℝ 2)
      (1 : ℝ →L[ℝ] ℝ)).comp constSmul1
  have h_baseSR : ∀ c : ℝ, baseSR c 1 = c := fun c ↦ by
    simp [baseSR, ContinuousLinearMap.smulRightL_apply_apply]
  have h_constSmul1 : ∀ c : ℝ, constSmul1 c 1 1 = c := fun c ↦ by
    dsimp [constSmul1, smul1]
    rw [ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul]
    exact h_baseSR c
  have h_constSmul2 : ∀ c : ℝ, constSmul2 c 1 1 1 = c := fun c ↦ by
    dsimp [constSmul2]
    rw [ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul]
    exact h_constSmul1 c
  let D₃ : Lp (IteratedGradient ℝ 2) p (volume.restrict (Ioo a b)) :=
    ContinuousLinearMap.compLpL (p := p) (volume.restrict (Ioo a b)) constSmul1
      (W1p.gradient (Wkp.lowerOrder 1 w₂))
  have hD₃_ae : (D₃ : ℝ → IteratedGradient ℝ 2) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ constSmul1 (W1p.gradient (Wkp.lowerOrder 1 w₂) x) :=
    ContinuousLinearMap.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
      constSmul1 (W1p.gradient (Wkp.lowerOrder 1 w₂))
  have hsec2_ae : (W1p.gradient (Wkp.derivW1pL a b p w₂) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.iteratedGradient 1 w₂ x 1 := by
    have hg : W1p.gradient (Wkp.derivW1pL a b p w₂) = secondDerivLp a b p w₂ :=
      (W1p.gradientL_apply _).symm
    rw [hg]; exact secondDerivLp_ae a b p w₂
  have hF₃ : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (Wkp.iteratedGradient 1 w₀) D₃ := by
    have hH1 := (W1p.hasWeakFDerivOn (Wkp.lowerOrder 1 w₂)).clm_comp baseSR
    refine (hH1.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [hw₀_2, hw₂_2] with x hx1 hx2
      ext; rw [h_baseSR, hx1, ← hx2, Wkp.value_lowerOrder_one]
    · filter_upwards [hD₃_ae] with x hx
      rw [hx]; ext
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
        one_mul, h_baseSR, h_constSmul1]
  let u₃ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 3 := Wkp.mk 1 w₀ D₃ hF₃
  let D₄ : Lp (IteratedGradient ℝ 3) p (volume.restrict (Ioo a b)) :=
    ContinuousLinearMap.compLpL (p := p) (volume.restrict (Ioo a b)) constSmul2
      (secondDerivLp a b p w₂)
  have hF₄ : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (Wkp.iteratedGradient 2 u₃) D₄ := by
    have hH2 := (W1p.hasWeakFDerivOn (Wkp.derivW1pL a b p w₂)).clm_comp constSmul1
    rw [Wkp.iteratedGradient_mk 1 w₀ D₃ hF₃]
    refine (hH2.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [hD₃_ae, hw₂_3] with x hx h3
      rw [hx]; ext; rw [h_constSmul1, h_constSmul1, Wkp.value_derivW1pL, h3]
    · filter_upwards [ContinuousLinearMap.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
        constSmul2 (secondDerivLp a b p w₂), hsec2_ae, secondDerivLp_ae a b p w₂] with
        x hx hs2 hs3
      rw [hx]; ext
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
        one_mul, h_constSmul1, h_constSmul2, hs2, ← hs3]
  let u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4 := Wkp.mk 2 u₃ D₄ hF₄
  have hu_low2 : lowerOrder4To2L a b p u = w₀ := by
    rw [lowerOrder4To2L_apply]; simp [u, u₃, Wkp.lowerOrder_mk]
  have hu_sec2 : secondDerivH2 a b p u = w₂ := by
    apply Wkp.ext 2; apply Lp.ext
    have hval := value_secondDerivH2 a b p u
    rw [hu_low2] at hval; rw [hval]
    filter_upwards [secondDerivLp_ae a b p w₀, hw₀_2, hw₂_2] with x hx1 hx2 hx3; rw [hx1, hx2, hx3]
  have hrep_mk : ∀ (w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) (j : ℕ) (hj : j ≤ 4),
      (W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] d j →
      W1p.intervalRepresentativeL hab w =
        ⟨fun t : Icc a b ↦ d j t.1, (hd_cont j hj).domRestrict⟩ := by
    intro w j hj hae
    refine (W1p.intervalRepresentativeL_eq_iff hab w _).2 ?_
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]; exact ht
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; rw [hu_low2, hrep_mk (Wkp.lowerOrder 1 w₀) 0 (by norm_num)
      ((Wkp.value_lowerOrder_one w₀).symm ▸ hw₀_0)]; rfl
  · intro t; rw [hu_low2, Wkp.derivIntervalRepresentativeL_def,
      hrep_mk (Wkp.derivW1pL a b p w₀) 1 (by norm_num) ((Wkp.value_derivW1pL w₀).symm ▸ hw₀_1)]
    rfl
  · intro t; rw [hu_sec2, hrep_mk (Wkp.lowerOrder 1 w₂) 2 (by norm_num)
      ((Wkp.value_lowerOrder_one w₂).symm ▸ hw₂_2)]; rfl
  · intro t; rw [hu_sec2, Wkp.derivIntervalRepresentativeL_def,
      hrep_mk (Wkp.derivW1pL a b p w₂) 3 (by norm_num) ((Wkp.value_derivW1pL w₂).symm ▸ hw₂_3)]
    rfl
  · rw [fourthDerivLp_eq_secondDerivLp, hu_sec2]
    filter_upwards [secondDerivLp_ae a b p w₂, hw₂_4] with x hx1 hx2; rw [hx1, hx2]

/-- **Global `C^4(ℝ)` lifting to `W^{4,p}(a, b)` with exact endpoint traces.** -/
theorem exists_four_of_contDiff (hab : a < b) {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) :
    ∃ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4,
      trace4Left0L hab u = f a ∧ trace4Right0L hab u = f b ∧
      trace4Left1L hab u = deriv f a ∧ trace4Right1L hab u = deriv f b ∧
      trace4Left2L hab u = iteratedDeriv 2 f a ∧ trace4Right2L hab u = iteratedDeriv 2 f b ∧
      trace4Left3L hab u = iteratedDeriv 3 f a ∧ trace4Right3L hab u = iteratedDeriv 3 f b ∧
      (fourthDerivLp a b p u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 4 f := by
  have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨u, h0, h1, h2, h3, h4⟩ := exists_four_of_contDiffOn_Icc (p := p) hab hf.contDiffOn
  have hiter_eq : ∀ j ≤ 4, ∀ x ∈ Icc a b,
      iteratedDerivWithin j f (Icc a b) x = iteratedDeriv j f x := fun j hj x hx ↦
    iteratedDerivWithin_eq_iteratedDeriv hud (hf.of_le (by exact_mod_cast hj)).contDiffAt hx
  have ha := left_mem_Icc.2 hab.le
  have hb := right_mem_Icc.2 hab.le
  refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [trace4Left0L_apply, h0 ⟨a, ha⟩, hiter_eq 0 (by norm_num) a ha, iteratedDeriv_zero]
  · rw [trace4Right0L_apply, h0 ⟨b, hb⟩, hiter_eq 0 (by norm_num) b hb, iteratedDeriv_zero]
  · rw [trace4Left1L_apply, h1 ⟨a, ha⟩, hiter_eq 1 (by norm_num) a ha, iteratedDeriv_one]
  · rw [trace4Right1L_apply, h1 ⟨b, hb⟩, hiter_eq 1 (by norm_num) b hb, iteratedDeriv_one]
  · rw [trace4Left2L_apply, h2 ⟨a, ha⟩, hiter_eq 2 (by norm_num) a ha]
  · rw [trace4Right2L_apply, h2 ⟨b, hb⟩, hiter_eq 2 (by norm_num) b hb]
  · rw [trace4Left3L_apply, h3 ⟨a, ha⟩, hiter_eq 3 (by norm_num) a ha]
  · rw [trace4Right3L_apply, h3 ⟨b, hb⟩, hiter_eq 3 (by norm_num) b hb]
  · filter_upwards [h4, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, hiter_eq 4 le_rfl x (Ioo_subset_Icc_self hmem)]

end TracesAndC4

end Sobolev
