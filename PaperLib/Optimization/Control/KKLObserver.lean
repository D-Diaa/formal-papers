/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Continuous-Time Kazantzis–Kravaris/Luenberger (KKL) Observers and $H_2$ Norm

This module develops continuous-time Kazantzis–Kravaris/Luenberger (KKL) observer theory on
finite-dimensional real Euclidean spaces `EuclideanSpace ℝ (Fin n)`, `EuclideanSpace ℝ (Fin m)`,
and `EuclideanSpace ℝ (Fin nz)`, together with the continuous-time LTI $H_2$ norm via the
infinite-horizon controllability Gramian:

1. **KKL immersion PDE and observer error dynamics**:
   - `Dynamics.IsKKLImmersion`: first-order partial differential equation
     `Df(x) ↦ DT(x)(f x) = A T(x) + B h(x)` on a state domain `𝒳 ⊆ EuclideanSpace ℝ (Fin n)`.
   - `Dynamics.hasDerivAt_comp_isKKLImmersion` and `Dynamics.hasDerivAt_kklObserverError`:
     trajectory differentiation along `x' = f(x)` and linear error dynamics
     `(z - T ∘ x)' = A (z - T ∘ x)` for the KKL observer `z' = A z + B h(x)`.
   - `Dynamics.exists_l2_opNorm_kklObserverError_le`,
     `Dynamics.tendsto_kklObserverError_atTop_zero`, and `Dynamics.norm_stateEstimate_sub_le`:
     exponential convergence of observer error under Hurwitz stability of `A` and Lipschitz
     state-reconstruction error bounds for `S ∘ z`.
2. **Continuous-time LTI $H_2$ norm via the infinite controllability Gramian**:
   - `Dynamics.ltiH2NormSq` and `Dynamics.ltiH2Norm`: trace of
     `Matrix.infiniteControllabilityGramian A B` and its square root, nonnegativity under Hurwitz
     stability (`Dynamics.ltiH2NormSq_nonneg_of_isHurwitzStable`), and the exact closed-form
     diagonal $H_2$-norm formula `Dynamics.ltiH2NormSq_neg_diagonal` for `A = -Matrix.diagonal d`
     with `d i > 0`.
3. **Improper-integral KKL immersion formula**:
   - `Dynamics.kklIntegralImmersion`: backward improper Bochner integral
     `ξ ↦ ∫ s in Set.Iic 0, exp ((-s) • A) *ᵥ (B *ᵥ h (Φ s ξ))`.
   - `Dynamics.hasFDerivAt_kklIntegralImmersion` and `Dynamics.isKKLImmersion_kklIntegralImmersion`:
     dominated differentiation under the improper integral sign and flow-semigroup verification of
     the KKL PDE on `Set.univ` when `A` has exponential decay rate `lamA > 0` dominating the
     backward flow sensitivity growth rate `μ < lamA`.
4. **Backward exit time, backward distinguishability, and concrete witnesses**:
   - `Dynamics.backwardExitTime` and `Dynamics.IsBackwardDistinguishable`: `EReal`-valued
     backward exit time from an open set `U` and backward `𝒪`-distinguishability with time margin
     `ε > 0`.
   - `Dynamics.kkl_linear_benchmark_witness` and
     `Dynamics.kkl_integral_immersion_rotational_witness`: concrete 2D Hurwitz controllable KKL
     observer with exact Sylvester PDE solution, exact $H_2$ norm `√(5 / 12)`, Lipschitz
     left-inverse, backward distinguishability, and exponential observer convergence, alongside a 2D
     rotational flow witness for the improper-integral immersion theorem.

## Main declarations

- `Dynamics.IsKKLImmersion`, `Dynamics.isKKLImmersion_def`, `Dynamics.isKKLImmersion_iff`,
  `Dynamics.hasDerivAt_comp_isKKLImmersion`, `Dynamics.hasDerivAt_kklObserverError`,
  `Dynamics.exists_l2_opNorm_kklObserverError_le`, `Dynamics.tendsto_kklObserverError_atTop_zero`,
  `Dynamics.norm_stateEstimate_sub_le`.
- `Dynamics.ltiH2NormSq`, `Dynamics.ltiH2NormSq_def`, `Dynamics.ltiH2Norm`,
  `Dynamics.ltiH2Norm_def`, `Dynamics.ltiH2Norm_nonneg`, `Dynamics.sq_ltiH2Norm`,
  `Dynamics.ltiH2NormSq_nonneg_of_isHurwitzStable`, `Dynamics.ltiH2NormSq_neg_diagonal`,
  `Dynamics.ltiH2Norm_neg_diagonal`.
- `Dynamics.kklIntegralImmersion`, `Dynamics.kklIntegralImmersion_def`,
  `Dynamics.hasFDerivAt_kklIntegralImmersion`, `Dynamics.isKKLImmersion_kklIntegralImmersion`.
- `Dynamics.backwardExitTime`, `Dynamics.backwardExitTime_def`,
  `Dynamics.backwardExitTime_eq_bot_iff`, `Dynamics.IsBackwardDistinguishable`,
  `Dynamics.isBackwardDistinguishable_def`, `Dynamics.isBackwardDistinguishable_iff`,
  `Dynamics.isBackwardDistinguishable_univ_iff`, `Dynamics.kkl_linear_benchmark_witness`,
  `Dynamics.kkl_integral_immersion_rotational_witness`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Matrix NNReal Topology

namespace Dynamics

/-! ### 1. KKL Immersion PDE and Observer Error Dynamics -/

section KKLImmersionPDE

/-- A map `T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)` is a **Kazantzis–Kravaris/
Luenberger (KKL) immersion** for the autonomous system `x' = f(x)` with output `y = h(x)` and
observer matrices `(A, B)` on `𝒳` if `T` is differentiable on `𝒳` and satisfies the first-order
linear PDE `fderiv ℝ T x (f x) = A T(x) + B h(x)` at every `x ∈ 𝒳`. -/
def IsKKLImmersion {n m nz : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin nz) (Fin nz) ℝ)
    (B : Matrix (Fin nz) (Fin m) ℝ)
    (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)) : Prop :=
  DifferentiableOn ℝ T 𝒳 ∧
    ∀ x ∈ 𝒳, fderiv ℝ T x (f x) =
      (EuclideanSpace.equiv (Fin nz) ℝ).symm (A *ᵥ (T x).ofLp + B *ᵥ (h x).ofLp)

/-- Definitional unfolding of `Dynamics.IsKKLImmersion`. -/
theorem isKKLImmersion_def {n m nz : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin nz) (Fin nz) ℝ)
    (B : Matrix (Fin nz) (Fin m) ℝ)
    (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)) :
    IsKKLImmersion f h A B 𝒳 T =
      (DifferentiableOn ℝ T 𝒳 ∧
        ∀ x ∈ 𝒳, fderiv ℝ T x (f x) =
          (EuclideanSpace.equiv (Fin nz) ℝ).symm (A *ᵥ (T x).ofLp + B *ᵥ (h x).ofLp)) := rfl

/-- Characterization of `Dynamics.IsKKLImmersion`. -/
@[grind =]
theorem isKKLImmersion_iff {n m nz : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin nz) (Fin nz) ℝ}
    {B : Matrix (Fin nz) (Fin m) ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)} :
    IsKKLImmersion f h A B 𝒳 T ↔
      DifferentiableOn ℝ T 𝒳 ∧
        ∀ x ∈ 𝒳, fderiv ℝ T x (f x) =
          (EuclideanSpace.equiv (Fin nz) ℝ).symm (A *ᵥ (T x).ofLp + B *ᵥ (h x).ofLp) := Iff.rfl

/-- Restriction of a KKL immersion to a subset `𝒳' ⊆ 𝒳`. -/
theorem IsKKLImmersion.mono {n m nz : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin nz) (Fin nz) ℝ}
    {B : Matrix (Fin nz) (Fin m) ℝ}
    {𝒳 𝒳' : Set (EuclideanSpace ℝ (Fin n))}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    (hsub : 𝒳' ⊆ 𝒳) (hT : IsKKLImmersion f h A B 𝒳 T) :
    IsKKLImmersion f h A B 𝒳' T :=
  ⟨hT.1.mono hsub, fun x hx ↦ hT.2 x (hsub hx)⟩

/-- Chain-rule differentiation along a plant trajectory `x` when `T` is differentiable at `x t`.
-/
theorem hasDerivAt_comp_isKKLImmersion_of_differentiableAt {n m nz : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin nz) (Fin nz) ℝ}
    {B : Matrix (Fin nz) (Fin m) ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    (hT : IsKKLImmersion f h A B 𝒳 T)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hxt : x t ∈ 𝒳) (hTd : DifferentiableAt ℝ T (x t))
    (hx : HasDerivAt x (f (x t)) t) :
    HasDerivAt (fun s ↦ T (x s))
      ((EuclideanSpace.equiv (Fin nz) ℝ).symm
        (A *ᵥ (T (x t)).ofLp + B *ᵥ (h (x t)).ofLp)) t := by
  have hcomp := hTd.hasFDerivAt.comp_hasDerivAt t hx
  rwa [hT.2 (x t) hxt] at hcomp

/-- Chain-rule differentiation along a plant trajectory `x` inside an open domain `𝒳`. -/
theorem hasDerivAt_comp_isKKLImmersion {n m nz : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin nz) (Fin nz) ℝ}
    {B : Matrix (Fin nz) (Fin m) ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    (hT : IsKKLImmersion f h A B 𝒳 T) (h𝒳 : IsOpen 𝒳)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hxt : x t ∈ 𝒳) (hx : HasDerivAt x (f (x t)) t) :
    HasDerivAt (fun s ↦ T (x s))
      ((EuclideanSpace.equiv (Fin nz) ℝ).symm
        (A *ᵥ (T (x t)).ofLp + B *ᵥ (h (x t)).ofLp)) t :=
  hasDerivAt_comp_isKKLImmersion_of_differentiableAt hT hxt
    (hT.1.differentiableAt (h𝒳.mem_nhds hxt)) hx

/-- **KKL observer error ODE**: along any plant trajectory `x' = f(x)` in an open domain `𝒳` and
any KKL observer trajectory `z' = A z + B h(x)`, the immersion error `e(t) := z(t) - T(x(t))`
satisfies the autonomous linear ODE `e'(t) = A e(t)`. -/
theorem hasDerivAt_kklObserverError {n m nz : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin nz) (Fin nz) ℝ}
    {B : Matrix (Fin nz) (Fin m) ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    (hT : IsKKLImmersion f h A B 𝒳 T) (h𝒳 : IsOpen 𝒳)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {z : ℝ → EuclideanSpace ℝ (Fin nz)}
    {t : ℝ} (hxt : x t ∈ 𝒳) (hx : HasDerivAt x (f (x t)) t)
    (hz : HasDerivAt z ((EuclideanSpace.equiv (Fin nz) ℝ).symm
      (A *ᵥ (z t).ofLp + B *ᵥ (h (x t)).ofLp)) t) :
    HasDerivAt (fun s ↦ z s - T (x s))
      ((EuclideanSpace.equiv (Fin nz) ℝ).symm (A *ᵥ (z t - T (x t)).ofLp)) t := by
  have hTx := hasDerivAt_comp_isKKLImmersion hT h𝒳 hxt hx
  refine (hz.sub hTx).congr_deriv ?_
  rw [← map_sub]
  congr 1
  have hsub : (z t - T (x t)).ofLp = (z t).ofLp - (T (x t)).ofLp := rfl
  rw [hsub, Matrix.mulVec_sub]
  abel

open scoped Matrix.Norms.L2Operator in
private lemma eq_toEuclideanCLM_exp_smul_of_hasDerivAt {nz : ℕ}
    (A : Matrix (Fin nz) (Fin nz) ℝ)
    {e : ℝ → EuclideanSpace ℝ (Fin nz)}
    (he : ∀ s : ℝ, HasDerivAt e
      ((EuclideanSpace.equiv (Fin nz) ℝ).symm (A *ᵥ (e s).ofLp)) s)
    (t : ℝ) :
    e t = Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A)) (e 0) := by
  let M : ℝ → (EuclideanSpace ℝ (Fin nz) →L[ℝ] EuclideanSpace ℝ (Fin nz)) :=
    fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((t - s) • A))
  let φ : ℝ → EuclideanSpace ℝ (Fin nz) := fun s ↦ M s (e s)
  have hM_deriv : ∀ s : ℝ,
      HasDerivAt M (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (-(NormedSpace.exp ((t - s) • A) * A))) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ t - r) (-1 : ℝ) s :=
      (hasDerivAt_id s).const_sub t
    have hexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A))
        (NormedSpace.exp ((t - s) • A) * A) (t - s) := by
      let : NormedAlgebra ℚ (Matrix (Fin nz) (Fin nz) ℝ) := .restrictScalars ℚ ℝ _
      exact hasDerivAt_exp_smul_const A (t - s)
    have hcomp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((t - r) • A))
        ((-1 : ℝ) • (NormedSpace.exp ((t - s) • A) * A)) s :=
      hexp.scomp s hlin
    let clm : Matrix (Fin nz) (Fin nz) ℝ →L[ℝ]
        (EuclideanSpace ℝ (Fin nz) →L[ℝ] EuclideanSpace ℝ (Fin nz)) :=
      ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin nz) (n := Fin nz)).trans
        LinearMap.toContinuousLinearMap).toContinuousLinearMap
    have hclm : HasDerivAt M
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((-1 : ℝ) • (NormedSpace.exp ((t - s) • A) * A))) s :=
      clm.hasFDerivAt.comp_hasDerivAt s hcomp
    refine hclm.congr_deriv ?_
    rw [neg_one_smul]
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ 0 s := fun s ↦ by
    have hprod := (hM_deriv s).clm_apply (he s)
    refine hprod.congr_deriv ?_
    ext i
    simp only [M, Matrix.ofLp_toEuclideanCLM, PiLp.add_apply, PiLp.zero_apply,
      EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply, Matrix.neg_mulVec,
      Pi.neg_apply, Matrix.mulVec_mulVec, neg_add_cancel]
  have hconst : φ t = φ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hφ_deriv s).differentiableAt)
      (fun s ↦ (hφ_deriv s).deriv) t 0
  have hφt : φ t = e t := by
    simp [φ, M, sub_self, NormedSpace.exp_zero, map_one]
  have hφ0 : φ 0 = Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A)) (e 0) := by
    simp [φ, M, sub_zero]
  rw [← hφt, hconst, hφ0]

open scoped Matrix.Norms.L2Operator in
/-- **Exponential decay of KKL observer error under Hurwitz stability**: when `A` is Hurwitz
stable, there exist `K > 0` and `α > 0` (depending only on `A`) such that for every plant
trajectory `x` in an open domain `𝒳` and every KKL observer trajectory `z`,
`‖z t - T (x t)‖ ≤ K * Real.exp (-α * t) * ‖z 0 - T (x 0)‖` for all `t ≥ 0`. -/
theorem exists_l2_opNorm_kklObserverError_le {n m nz : ℕ}
    {A : Matrix (Fin nz) (Fin nz) ℝ} (hA : A.IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
        {B : Matrix (Fin nz) (Fin m) ℝ}
        {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
        {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)},
        IsKKLImmersion f h A B 𝒳 T → IsOpen 𝒳 →
        ∀ {x : ℝ → EuclideanSpace ℝ (Fin n)}
          {z : ℝ → EuclideanSpace ℝ (Fin nz)},
          (∀ t, x t ∈ 𝒳) →
          (∀ t, HasDerivAt x (f (x t)) t) →
          (∀ t, HasDerivAt z ((EuclideanSpace.equiv (Fin nz) ℝ).symm
            (A *ᵥ (z t).ofLp + B *ᵥ (h (x t)).ofLp)) t) →
          ∀ t : ℝ, 0 ≤ t →
            ‖z t - T (x t)‖ ≤ K * Real.exp (-α * t) * ‖z 0 - T (x 0)‖ := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := hA.exists_l2_opNorm_exp_smul_le
  refine ⟨K, α, hK, hα, @fun f h B 𝒳 T hT h𝒳 x z hx_mem hx hz t ht ↦ ?_⟩
  let e : ℝ → EuclideanSpace ℝ (Fin nz) := fun s ↦ z s - T (x s)
  have he : ∀ s : ℝ, HasDerivAt e
      ((EuclideanSpace.equiv (Fin nz) ℝ).symm (A *ᵥ (e s).ofLp)) s :=
    fun s ↦ hasDerivAt_kklObserverError hT h𝒳 (hx_mem s) (hx s) (hz s)
  have he_eq := eq_toEuclideanCLM_exp_smul_of_hasDerivAt A he t
  change ‖e t‖ ≤ K * Real.exp (-α * t) * ‖e 0‖
  rw [he_eq]
  calc
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A)) (e 0)‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A))‖ * ‖e 0‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ = ‖NormedSpace.exp (t • A)‖ * ‖e 0‖ := by
          rw [Matrix.l2_opNorm_toEuclideanCLM]
    _ ≤ (K * Real.exp (-α * t)) * ‖e 0‖ :=
          mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg _)

/-- **Asymptotic KKL observer error convergence**: when `A` is Hurwitz stable, the immersion error
`t ↦ z t - T (x t)` converges to `0` as `t → +∞` along any plant trajectory `x` in an open
domain `𝒳` and any KKL observer trajectory `z`. -/
theorem tendsto_kklObserverError_atTop_zero {n m nz : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin nz) (Fin nz) ℝ}
    {B : Matrix (Fin nz) (Fin m) ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    (hA : A.IsHurwitzStable)
    (hT : IsKKLImmersion f h A B 𝒳 T) (h𝒳 : IsOpen 𝒳)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {z : ℝ → EuclideanSpace ℝ (Fin nz)}
    (hx_mem : ∀ t, x t ∈ 𝒳)
    (hx : ∀ t, HasDerivAt x (f (x t)) t)
    (hz : ∀ t, HasDerivAt z ((EuclideanSpace.equiv (Fin nz) ℝ).symm
      (A *ᵥ (z t).ofLp + B *ᵥ (h (x t)).ofLp)) t) :
    Tendsto (fun t ↦ z t - T (x t)) atTop (𝓝 0) := by
  let e_lp : ℝ → (Fin nz → ℝ) := fun s ↦ (z s - T (x s)).ofLp
  have he_lp : ∀ s : ℝ, HasDerivAt e_lp (A *ᵥ e_lp s) s := fun s ↦ by
    have he := hasDerivAt_kklObserverError hT h𝒳 (hx_mem s) (hx s) (hz s)
    have hcomp :=
      (EuclideanSpace.equiv (Fin nz) ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s he
    refine hcomp.congr_deriv ?_
    rfl
  have hlim : Tendsto e_lp atTop (𝓝 0) := hA.tendsto_atTop_zero he_lp
  have hsymm := (EuclideanSpace.equiv (Fin nz) ℝ).symm.continuous.continuousAt.tendsto.comp hlim
  exact hsymm.congr fun s ↦ by ext i; rfl

/-- **State-reconstruction error bound**: for any `L_S`-Lipschitz decoder
`S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n)`, the state estimation error
`‖S (z t) - x t‖` is bounded by `L_S * ‖z t - T (x t)‖ + ‖S (T (x t)) - x t‖`. -/
theorem norm_stateEstimate_sub_le {n nz : ℕ}
    {L_S : ℝ≥0} {S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n)}
    (hS : LipschitzWith L_S S)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz))
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (z : ℝ → EuclideanSpace ℝ (Fin nz)) (t : ℝ) :
    ‖S (z t) - x t‖ ≤ (L_S : ℝ) * ‖z t - T (x t)‖ + ‖S (T (x t)) - x t‖ := by
  calc
    ‖S (z t) - x t‖
        = ‖(S (z t) - S (T (x t))) + (S (T (x t)) - x t)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖S (z t) - S (T (x t))‖ + ‖S (T (x t)) - x t‖ := norm_add_le _ _
    _ ≤ (L_S : ℝ) * ‖z t - T (x t)‖ + ‖S (T (x t)) - x t‖ := by
          gcongr
          simpa only [dist_eq_norm] using hS.dist_le_mul (z t) (T (x t))

/-- When `S` is a Lipschitz left-inverse of `T` along `x` and `z t - T (x t) → 0`, the decoded
state estimate `S (z t)` converges to `x t` as `t → +∞`. -/
theorem tendsto_stateEstimate_atTop_of_leftInverse {n nz : ℕ}
    {L_S : ℝ≥0} {S : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n)}
    (hS : LipschitzWith L_S S)
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {z : ℝ → EuclideanSpace ℝ (Fin nz)}
    (hinv : ∀ t, S (T (x t)) = x t)
    (htend : Tendsto (fun t ↦ z t - T (x t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ S (z t) - x t) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun t ↦ (L_S : ℝ) * ‖z t - T (x t)‖) (fun t ↦ ?_) ?_
  · have hle := norm_stateEstimate_sub_le hS T x z t
    simpa [hinv t] using hle
  · simpa [mul_zero] using htend.norm.const_mul (L_S : ℝ)

end KKLImmersionPDE

/-! ### 2. Continuous-Time LTI $H_2$ Norm via Infinite Controllability Gramian -/

section LTIH2Norm

/-- The squared continuous-time LTI $H_2$ norm of `(A, B)`, defined as the trace of the
infinite-horizon continuous controllability Gramian `Matrix.infiniteControllabilityGramian A B`. -/
noncomputable def ltiH2NormSq {nz m : ℕ}
    (A : Matrix (Fin nz) (Fin nz) ℝ) (B : Matrix (Fin nz) (Fin m) ℝ) : ℝ :=
  (Matrix.infiniteControllabilityGramian A B).trace

/-- Definitional unfolding of `Dynamics.ltiH2NormSq`. -/
theorem ltiH2NormSq_def {nz m : ℕ}
    (A : Matrix (Fin nz) (Fin nz) ℝ) (B : Matrix (Fin nz) (Fin m) ℝ) :
    ltiH2NormSq A B = (Matrix.infiniteControllabilityGramian A B).trace := rfl

/-- The continuous-time LTI $H_2$ norm of `(A, B)`, defined as `Real.sqrt (ltiH2NormSq A B)`. -/
noncomputable def ltiH2Norm {nz m : ℕ}
    (A : Matrix (Fin nz) (Fin nz) ℝ) (B : Matrix (Fin nz) (Fin m) ℝ) : ℝ :=
  Real.sqrt (ltiH2NormSq A B)

/-- Definitional unfolding of `Dynamics.ltiH2Norm`. -/
theorem ltiH2Norm_def {nz m : ℕ}
    (A : Matrix (Fin nz) (Fin nz) ℝ) (B : Matrix (Fin nz) (Fin m) ℝ) :
    ltiH2Norm A B = Real.sqrt (ltiH2NormSq A B) := rfl

/-- `Dynamics.ltiH2Norm A B` is always nonnegative. -/
theorem ltiH2Norm_nonneg {nz m : ℕ}
    (A : Matrix (Fin nz) (Fin nz) ℝ) (B : Matrix (Fin nz) (Fin m) ℝ) :
    0 ≤ ltiH2Norm A B :=
  Real.sqrt_nonneg _

/-- Squaring `Dynamics.ltiH2Norm A B` recovers `Dynamics.ltiH2NormSq A B` whenever
`0 ≤ ltiH2NormSq A B`. -/
theorem sq_ltiH2Norm {nz m : ℕ}
    {A : Matrix (Fin nz) (Fin nz) ℝ} {B : Matrix (Fin nz) (Fin m) ℝ}
    (h : 0 ≤ ltiH2NormSq A B) :
    ltiH2Norm A B ^ 2 = ltiH2NormSq A B :=
  Real.sq_sqrt h

/-- `Dynamics.ltiH2NormSq A B` is nonnegative since `Matrix.infiniteControllabilityGramian A B` is
positive semidefinite. -/
theorem ltiH2NormSq_nonneg {nz m : ℕ}
    (A : Matrix (Fin nz) (Fin nz) ℝ) (B : Matrix (Fin nz) (Fin m) ℝ) :
    0 ≤ ltiH2NormSq A B :=
  (Matrix.posSemidef_infiniteControllabilityGramian A B).trace_nonneg

/-- Under Hurwitz stability of `A`, `Dynamics.ltiH2NormSq A B` is nonnegative. -/
theorem ltiH2NormSq_nonneg_of_isHurwitzStable {nz m : ℕ}
    {A : Matrix (Fin nz) (Fin nz) ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix (Fin nz) (Fin m) ℝ) :
    0 ≤ ltiH2NormSq A B := by
  rw [ltiH2NormSq_def, Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hdiag : (Matrix.infiniteControllabilityGramian A B).diag i =
      (Pi.single i (1 : ℝ)) ⬝ᵥ
        (Matrix.infiniteControllabilityGramian A B *ᵥ Pi.single i (1 : ℝ)) := by
    simp
  rw [hdiag, hA.dotProduct_infiniteControllabilityGramian_mulVec B (Pi.single i 1)]
  refine setIntegral_nonneg measurableSet_Ici fun s _ ↦ ?_
  exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _

/-- Under Hurwitz stability of `A`, squaring `Dynamics.ltiH2Norm A B` recovers
`Dynamics.ltiH2NormSq A B`. -/
theorem sq_ltiH2Norm_of_isHurwitzStable {nz m : ℕ}
    {A : Matrix (Fin nz) (Fin nz) ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix (Fin nz) (Fin m) ℝ) :
    ltiH2Norm A B ^ 2 = ltiH2NormSq A B :=
  sq_ltiH2Norm (ltiH2NormSq_nonneg_of_isHurwitzStable hA B)

/-- The squared LTI $H_2$ norm of `(A, 0)` vanishes. -/
@[simp]
theorem ltiH2NormSq_zero_right {nz m : ℕ} (A : Matrix (Fin nz) (Fin nz) ℝ) :
    ltiH2NormSq A (0 : Matrix (Fin nz) (Fin m) ℝ) = 0 := by
  open scoped Matrix.Norms.L2Operator in
  rw [ltiH2NormSq_def, Matrix.infiniteControllabilityGramian_def]
  simp

/-- The LTI $H_2$ norm of `(A, 0)` vanishes. -/
@[simp]
theorem ltiH2Norm_zero_right {nz m : ℕ} (A : Matrix (Fin nz) (Fin nz) ℝ) :
    ltiH2Norm A (0 : Matrix (Fin nz) (Fin m) ℝ) = 0 := by
  rw [ltiH2Norm_def, ltiH2NormSq_zero_right, Real.sqrt_zero]

/-- A negated positive diagonal matrix `-Matrix.diagonal d` is Hurwitz stable. -/
theorem isHurwitzStable_neg_diagonal {nz : ℕ} (d : Fin nz → ℝ) (hd : ∀ i, 0 < d i) :
    (-Matrix.diagonal d).IsHurwitzStable := by
  have hneg : -Matrix.diagonal d = Matrix.diagonal (-d) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hneg, Matrix.isHurwitzStable_diagonal_iff]
  exact fun i ↦ neg_lt_zero.mpr (hd i)

/-- Closed-form infinite controllability Gramian for a negated positive diagonal matrix
`-Matrix.diagonal d`: its `(i, k)` entry is `(B * Bᵀ) i k / (d i + d k)`. -/
theorem infiniteControllabilityGramian_neg_diagonal {nz m : ℕ}
    (d : Fin nz → ℝ) (hd : ∀ i, 0 < d i) (B : Matrix (Fin nz) (Fin m) ℝ) :
    Matrix.infiniteControllabilityGramian (-Matrix.diagonal d) B =
      Matrix.of fun i k ↦ (B * Bᵀ) i k / (d i + d k) := by
  symm
  have hst := isHurwitzStable_neg_diagonal d hd
  refine hst.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq ?_
  ext i k
  have hne : d i + d k ≠ 0 := (add_pos (hd i) (hd k)).ne'
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.transpose_neg, Matrix.diagonal_transpose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.neg_apply,
    Matrix.of_apply]
  have hsum : d i * ((B * Bᵀ) i k / (d i + d k)) +
      (B * Bᵀ) i k / (d i + d k) * d k =
      (d i + d k) * ((B * Bᵀ) i k / (d i + d k)) := by ring
  rw [← neg_add, hsum, mul_div_cancel₀ _ hne]

/-- **Closed-form diagonal $H_2$-norm formula**: for `d : Fin nz → ℝ` with `∀ i, 0 < d i` and
`B : Matrix (Fin nz) (Fin m) ℝ`,
`ltiH2NormSq (-Matrix.diagonal d) B = ∑ i : Fin nz, (∑ j : Fin m, (B i j) ^ 2) / (2 * d i)`. -/
theorem ltiH2NormSq_neg_diagonal {nz m : ℕ}
    (d : Fin nz → ℝ) (hd : ∀ i, 0 < d i) (B : Matrix (Fin nz) (Fin m) ℝ) :
    ltiH2NormSq (-Matrix.diagonal d) B =
      ∑ i : Fin nz, (∑ j : Fin m, (B i j) ^ 2) / (2 * d i) := by
  rw [ltiH2NormSq_def, infiniteControllabilityGramian_neg_diagonal d hd B, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq,
    ← two_mul]

/-- Closed-form diagonal $H_2$-norm formula in unsquared form. -/
theorem ltiH2Norm_neg_diagonal {nz m : ℕ}
    (d : Fin nz → ℝ) (hd : ∀ i, 0 < d i) (B : Matrix (Fin nz) (Fin m) ℝ) :
    ltiH2Norm (-Matrix.diagonal d) B =
      Real.sqrt (∑ i : Fin nz, (∑ j : Fin m, (B i j) ^ 2) / (2 * d i)) := by
  rw [ltiH2Norm_def, ltiH2NormSq_neg_diagonal d hd B]

end LTIH2Norm

/-! ### 3. Improper-Integral KKL Immersion Formula -/

section IntegralImmersion

/-- Improper-integral KKL immersion candidate
`ξ ↦ ∫ s in Set.Iic 0, exp ((-s) • A) *ᵥ (B *ᵥ (h (Φ s ξ)).ofLp)` along a backward flow `Φ`. -/
noncomputable def kklIntegralImmersion {n m nz : ℕ}
    (A : Matrix (Fin nz) (Fin nz) ℝ)
    (B : Matrix (Fin nz) (Fin m) ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin nz) :=
  ∫ s in Set.Iic (0 : ℝ),
    (EuclideanSpace.equiv (Fin nz) ℝ).symm
      (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ (h (Φ s ξ)).ofLp))

/-- Definitional unfolding of `Dynamics.kklIntegralImmersion`. -/
theorem kklIntegralImmersion_def {n m nz : ℕ}
    (A : Matrix (Fin nz) (Fin nz) ℝ)
    (B : Matrix (Fin nz) (Fin m) ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    kklIntegralImmersion A B Φ h ξ =
      ∫ s in Set.Iic (0 : ℝ),
        (EuclideanSpace.equiv (Fin nz) ℝ).symm
          (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ (h (Φ s ξ)).ofLp)) := rfl

/-- Evaluating `Dynamics.kklIntegralImmersion` at the zero output map `h = 0` yields `0`. -/
@[simp]
theorem kklIntegralImmersion_zero_right {n m nz : ℕ}
    (A : Matrix (Fin nz) (Fin nz) ℝ)
    (B : Matrix (Fin nz) (Fin m) ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    kklIntegralImmersion A B Φ 0 ξ = 0 := by
  simp [kklIntegralImmersion_def]

private lemma continuous_exp_neg_smul_mul {nz m : ℕ}
    (A : Matrix (Fin nz) (Fin nz) ℝ) (B : Matrix (Fin nz) (Fin m) ℝ) :
    Continuous fun s : ℝ ↦
      (Matrix.toEuclideanLin (NormedSpace.exp ((-s) • A) * B)).toContinuousLinearMap := by
  open scoped Matrix.Norms.L2Operator in
  have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • A) := by
    let : NormedAlgebra ℚ (Matrix (Fin nz) (Fin nz) ℝ) := .restrictScalars ℚ ℝ _
    exact NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)
  have hmul : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • A) * B :=
    hexp.matrix_mul continuous_const
  open scoped Matrix.Norms.L2Operator in
  let clm : Matrix (Fin nz) (Fin m) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin nz)) :=
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin nz) (n := Fin m)).trans
      LinearMap.toContinuousLinearMap).toContinuousLinearMap
  exact clm.continuous.comp hmul

private lemma continuous_fderiv_flow_space {n : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiff ℝ 1 (Function.uncurry Φ)) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous fun s : ℝ ↦ fderiv ℝ (Φ s) x := by
  let inrCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))
  have hfderiv_eq : ∀ s : ℝ,
      fderiv ℝ (Φ s) x = (fderiv ℝ (Function.uncurry Φ) (s, x)).comp inrCLM := by
    intro s
    have h1 : HasFDerivAt (Function.uncurry Φ) (fderiv ℝ (Function.uncurry Φ) (s, x)) (s, x) :=
      (hΦ.differentiable one_ne_zero (s, x)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (s, y)) inrCLM x :=
      (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
    exact (h1.comp x h2).fderiv
  simp_rw [hfderiv_eq]
  let postComp : (ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (ℝ × EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).flip inrCLM
  exact postComp.continuous.comp
    ((hΦ.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const))

open scoped Matrix.Norms.L2Operator in
private lemma integrableOn_kklIntegrand_Iic {n m nz : ℕ}
    {A : Matrix (Fin nz) (Fin nz) ℝ}
    {B : Matrix (Fin nz) (Fin m) ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hΦ_c1 : ContDiff ℝ 1 (Function.uncurry Φ))
    (hh_c1 : ContDiff ℝ 1 h)
    {M_h K_A lamA : ℝ}
    (hh_bound : ∀ x, ‖h x‖ ≤ M_h)
    (hlam : 0 < lamA)
    (hA_decay : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ K_A * Real.exp (-lamA * t))
    (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn
      (fun s : ℝ ↦
        (EuclideanSpace.equiv (Fin nz) ℝ).symm
          (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ (h (Φ s x)).ofLp)))
      (Set.Iic (0 : ℝ)) := by
  have hcont : Continuous fun s : ℝ ↦
      (EuclideanSpace.equiv (Fin nz) ℝ).symm
        (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ (h (Φ s x)).ofLp)) := by
    have hL := continuous_exp_neg_smul_mul A B
    have hhΦ : Continuous fun s : ℝ ↦ h (Φ s x) :=
      hh_c1.continuous.comp (hΦ_c1.continuous.comp (continuous_id.prodMk continuous_const))
    refine (hL.clm_apply hhΦ).congr fun s ↦ ?_
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hdom : IntegrableOn (fun s : ℝ ↦ (K_A * ‖B‖ * M_h) * Real.exp (lamA * s))
      (Set.Iic (0 : ℝ)) :=
    (integrableOn_exp_mul_Iic hlam 0).const_mul (K_A * ‖B‖ * M_h)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
  have hs0 : s ≤ 0 := hs
  have hns : 0 ≤ -s := neg_nonneg.mpr hs0
  have hM_nonneg : 0 ≤ M_h := (norm_nonneg (h x)).trans (hh_bound x)
  have hvec :
      (EuclideanSpace.equiv (Fin nz) ℝ).symm
        (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ (h (Φ s x)).ofLp)) =
      (Matrix.toEuclideanLin (NormedSpace.exp ((-s) • A) * B)).toContinuousLinearMap
        (h (Φ s x)) := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hnorm_eq :
      ‖(Matrix.toEuclideanLin (NormedSpace.exp ((-s) • A) * B)).toContinuousLinearMap‖ =
        ‖NormedSpace.exp ((-s) • A) * B‖ := rfl
  have hKA_nonneg : 0 ≤ K_A * Real.exp (-lamA * (-s)) :=
    (norm_nonneg (NormedSpace.exp ((-s) • A))).trans (hA_decay (-s) hns)
  rw [hvec]
  calc
    ‖(Matrix.toEuclideanLin (NormedSpace.exp ((-s) • A) * B)).toContinuousLinearMap
        (h (Φ s x))‖
        ≤ ‖(Matrix.toEuclideanLin (NormedSpace.exp ((-s) • A) * B)).toContinuousLinearMap‖ *
            ‖h (Φ s x)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖NormedSpace.exp ((-s) • A) * B‖ * ‖h (Φ s x)‖ := by
          rw [hnorm_eq]
    _ ≤ (‖NormedSpace.exp ((-s) • A)‖ * ‖B‖) * ‖h (Φ s x)‖ := by
          gcongr
          exact Matrix.l2_opNorm_mul _ _
    _ ≤ ((K_A * Real.exp (-lamA * (-s))) * ‖B‖) * M_h := by
          gcongr
          · exact hA_decay (-s) hns
          · exact hh_bound (Φ s x)
    _ = (K_A * ‖B‖ * M_h) * Real.exp (lamA * s) := by
          ring_nf

open scoped Matrix.Norms.L2Operator in
/-- **Fréchet differentiability of the improper-integral KKL immersion**: under $C^1$ regularity of
`Φ` and `h`, boundedness of `h` and `fderiv ℝ h`, exponential decay
`‖exp (t • A)‖ ≤ K_A e^{-lamA t}` (`t ≥ 0`, `lamA > 0`), and local uniform backward flow
sensitivity bound `‖fderiv ℝ (Φ s) x‖ ≤ K_Φ e^{-μ s}` (`s ≤ 0`) with `μ < lamA`,
`kklIntegralImmersion A B Φ h` is Fréchet differentiable at `ξ` with derivative obtained by
differentiating under the integral sign. -/
theorem hasFDerivAt_kklIntegralImmersion {n m nz : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin nz) (Fin nz) ℝ}
    {B : Matrix (Fin nz) (Fin m) ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ξ : EuclideanSpace ℝ (Fin n)}
    {M_h M_dh K_A lamA K_Φ μ : ℝ}
    (hΦ_c1 : ContDiff ℝ 1 (Function.uncurry Φ))
    (hh_c1 : ContDiff ℝ 1 h)
    (hh_bound : ∀ x, ‖h x‖ ≤ M_h)
    (hdh_bound : ∀ x, ‖fderiv ℝ h x‖ ≤ M_dh)
    (hlam : 0 < lamA)
    (hA_decay : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ K_A * Real.exp (-lamA * t))
    (hμ : μ < lamA)
    (hΦ_deriv_bound : ∀ᶠ x in 𝓝 ξ, ∀ s : ℝ, s ≤ 0 →
      ‖fderiv ℝ (Φ s) x‖ ≤ K_Φ * Real.exp (-μ * s)) :
    HasFDerivAt (kklIntegralImmersion A B Φ h)
      (∫ s in Set.Iic (0 : ℝ),
        ((Matrix.toEuclideanLin (NormedSpace.exp ((-s) • A) * B)).toContinuousLinearMap).comp
          ((fderiv ℝ h (Φ s ξ)).comp (fderiv ℝ (Φ s) ξ))) ξ := by
  obtain ⟨U, hU_sub, hU_open, hξU⟩ := _root_.eventually_nhds_iff.mp hΦ_deriv_bound
  have hU_nhds : U ∈ 𝓝 ξ := hU_open.mem_nhds hξU
  let L : ℝ → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin nz)) :=
    fun s ↦ (Matrix.toEuclideanLin (NormedSpace.exp ((-s) • A) * B)).toContinuousLinearMap
  let F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin nz) :=
    fun x s ↦ L s (h (Φ s x))
  let F' : EuclideanSpace ℝ (Fin n) → ℝ →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin nz)) :=
    fun x s ↦ (L s).comp ((fderiv ℝ h (Φ s x)).comp (fderiv ℝ (Φ s) x))
  let bound : ℝ → ℝ := fun s ↦ (K_A * ‖B‖ * M_dh * K_Φ) * Real.exp ((lamA - μ) * s)
  have hL_cont : Continuous L := continuous_exp_neg_smul_mul A B
  have hF_meas : ∀ᶠ x in 𝓝 ξ, AEStronglyMeasurable (F x) (volume.restrict (Set.Iic (0 : ℝ))) :=
    Eventually.of_forall fun x ↦ by
      have hhΦ : Continuous fun s : ℝ ↦ h (Φ s x) :=
        hh_c1.continuous.comp (hΦ_c1.continuous.comp (continuous_id.prodMk continuous_const))
      exact (hL_cont.clm_apply hhΦ).aestronglyMeasurable
  have hF_int : Integrable (F ξ) (volume.restrict (Set.Iic (0 : ℝ))) := by
    have hint := integrableOn_kklIntegrand_Iic (B := B) hΦ_c1 hh_c1 hh_bound hlam hA_decay ξ
    refine hint.congr_fun (fun s _ ↦ ?_) measurableSet_Iic
    simp [F, L, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hF'_meas : AEStronglyMeasurable (F' ξ) (volume.restrict (Set.Iic (0 : ℝ))) := by
    have hdh_cont : Continuous fun s : ℝ ↦ fderiv ℝ h (Φ s ξ) :=
      (hh_c1.continuous_fderiv one_ne_zero).comp
        (hΦ_c1.continuous.comp (continuous_id.prodMk continuous_const))
    have hdΦ_cont : Continuous fun s : ℝ ↦ fderiv ℝ (Φ s) ξ :=
      continuous_fderiv_flow_space hΦ_c1 ξ
    have h12 : Continuous fun s : ℝ ↦ (L s).comp (fderiv ℝ h (Φ s ξ)) :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin nz))).continuous.comp
          hL_cont).clm_apply hdh_cont
    exact (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin nz))).continuous.comp h12).clm_apply
        hdΦ_cont).aestronglyMeasurable
  have h_bound : ∀ᵐ s ∂(volume.restrict (Set.Iic (0 : ℝ))), ∀ x ∈ U, ‖F' x s‖ ≤ bound s := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs x hx
    have hs0 : s ≤ 0 := hs
    have hns : 0 ≤ -s := neg_nonneg.mpr hs0
    have hMdh : 0 ≤ M_dh := (norm_nonneg (fderiv ℝ h x)).trans (hdh_bound x)
    have hΦ_le := hU_sub x hx s hs0
    have hΦ_nonneg : 0 ≤ K_Φ * Real.exp (-μ * s) :=
      (norm_nonneg (fderiv ℝ (Φ s) x)).trans hΦ_le
    have hnormL : ‖L s‖ = ‖NormedSpace.exp ((-s) • A) * B‖ := rfl
    have hKA_nonneg : 0 ≤ K_A * Real.exp (-lamA * (-s)) :=
      (norm_nonneg (NormedSpace.exp ((-s) • A))).trans (hA_decay (-s) hns)
    calc
      ‖F' x s‖
          ≤ ‖L s‖ * ‖(fderiv ℝ h (Φ s x)).comp (fderiv ℝ (Φ s) x)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖L s‖ * (‖fderiv ℝ h (Φ s x)‖ * ‖fderiv ℝ (Φ s) x‖) := by
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖NormedSpace.exp ((-s) • A) * B‖ * (‖fderiv ℝ h (Φ s x)‖ * ‖fderiv ℝ (Φ s) x‖) := by
            rw [hnormL]
      _ ≤ (‖NormedSpace.exp ((-s) • A)‖ * ‖B‖) *
            (M_dh * (K_Φ * Real.exp (-μ * s))) := by
            gcongr
            · exact Matrix.l2_opNorm_mul _ _
            · exact hdh_bound (Φ s x)
      _ ≤ ((K_A * Real.exp (-lamA * (-s))) * ‖B‖) *
            (M_dh * (K_Φ * Real.exp (-μ * s))) := by
            gcongr
            exact hA_decay (-s) hns
      _ = (K_A * ‖B‖ * M_dh * K_Φ) * Real.exp ((lamA - μ) * s) := by
            have hexp : Real.exp (-lamA * (-s)) * Real.exp (-μ * s) =
                Real.exp ((lamA - μ) * s) := by
              rw [← Real.exp_add]
              congr 1
              ring
            rw [← hexp]
            ring
  have bound_integrable : Integrable bound (volume.restrict (Set.Iic (0 : ℝ))) :=
    (integrableOn_exp_mul_Iic (sub_pos.mpr hμ) 0).const_mul (K_A * ‖B‖ * M_dh * K_Φ)
  have h_diff : ∀ᵐ s ∂(volume.restrict (Set.Iic (0 : ℝ))),
      ∀ x ∈ U, HasFDerivAt (fun y ↦ F y s) (F' x s) x := by
    filter_upwards with s x _
    have hΦs : Differentiable ℝ (Φ s) :=
      (hΦ_c1.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
    exact (L s).hasFDerivAt.comp x
      ((hh_c1.differentiable one_ne_zero (Φ s x)).hasFDerivAt.comp x (hΦs x).hasFDerivAt)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    hU_nhds hF_meas hF_int hF'_meas h_bound bound_integrable h_diff
  refine hmain.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
  simp [F, L, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

open scoped Matrix.Norms.L2Operator in
private lemma kklIntegralImmersion_flow_shift {n m nz : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin nz) (Fin nz) ℝ}
    {B : Matrix (Fin nz) (Fin m) ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ_c1 : ContDiff ℝ 1 (Function.uncurry Φ))
    (hΦ_add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hh_c1 : ContDiff ℝ 1 h)
    {M_h K_A lamA : ℝ}
    (hh_bound : ∀ x, ‖h x‖ ≤ M_h)
    (hlam : 0 < lamA)
    (hA_decay : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ K_A * Real.exp (-lamA * t))
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    kklIntegralImmersion A B Φ h (Φ t ξ) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A))
        (kklIntegralImmersion A B Φ h ξ +
          ∫ τ in (0 : ℝ)..t,
            (EuclideanSpace.equiv (Fin nz) ℝ).symm
              (NormedSpace.exp ((-τ) • A) *ᵥ (B *ᵥ (h (Φ τ ξ)).ofLp))) := by
  let ψ : ℝ → EuclideanSpace ℝ (Fin nz) := fun τ ↦
    (EuclideanSpace.equiv (Fin nz) ℝ).symm
      (NormedSpace.exp ((-τ) • A) *ᵥ (B *ᵥ (h (Φ τ ξ)).ofLp))
  have hψ_cont : Continuous ψ := by
    have hL := continuous_exp_neg_smul_mul A B
    have hhΦ : Continuous fun τ : ℝ ↦ h (Φ τ ξ) :=
      hh_c1.continuous.comp (hΦ_c1.continuous.comp (continuous_id.prodMk continuous_const))
    refine (hL.clm_apply hhΦ).congr fun τ ↦ ?_
    simp [ψ, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hψ_iic0 : IntegrableOn ψ (Set.Iic (0 : ℝ)) :=
    integrableOn_kklIntegrand_Iic hΦ_c1 hh_c1 hh_bound hlam hA_decay ξ
  have hψ_iict : IntegrableOn ψ (Set.Iic t) := by
    have hsub : Set.Iic t ⊆ Set.Iic (0 : ℝ) ∪ Set.uIcc (0 : ℝ) t := fun τ hτ ↦ by
      rcases le_total τ 0 with hτ0 | h0τ
      · exact Or.inl hτ0
      · exact Or.inr (Set.mem_uIcc_of_le h0τ hτ)
    have huicc : IntegrableOn ψ (Set.uIcc (0 : ℝ) t) :=
      hψ_cont.continuousOn.integrableOn_uIcc
    exact (hψ_iic0.union huicc).mono_set hsub
  have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) t
  have hemb := measurableEmbedding_addRight t
  have hpre : (fun s : ℝ ↦ s + t) ⁻¹' Set.Iic t = Set.Iic (0 : ℝ) := by ext s; simp
  have hshift : (∫ s in Set.Iic (0 : ℝ), ψ (s + t)) = ∫ τ in Set.Iic t, ψ τ := by
    simpa [hpre] using hmp.setIntegral_preimage_emb hemb ψ (Set.Iic t)
  have hsplit : (∫ τ in Set.Iic t, ψ τ) =
      kklIntegralImmersion A B Φ h ξ + ∫ τ in (0 : ℝ)..t, ψ τ := by
    change (∫ τ in Set.Iic t, ψ τ) = (∫ τ in Set.Iic (0 : ℝ), ψ τ) + ∫ τ in (0 : ℝ)..t, ψ τ
    rcases le_total 0 t with ht | ht
    · rw [← Set.Iic_union_Ioc_eq_Iic ht, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc hψ_iic0 (hψ_cont.intervalIntegrable 0 t).1,
        intervalIntegral.integral_of_le ht]
    · have h0 : (∫ τ in Set.Iic (0 : ℝ), ψ τ) =
          (∫ τ in Set.Iic t, ψ τ) + ∫ τ in t..(0 : ℝ), ψ τ := by
        rw [← Set.Iic_union_Ioc_eq_Iic ht, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hψ_iict (hψ_cont.intervalIntegrable t 0).1,
          intervalIntegral.integral_of_le ht]
      rw [intervalIntegral.integral_symm 0 t] at h0
      rw [h0]
      abel
  have hshift_int : IntegrableOn (fun s : ℝ ↦ ψ (s + t)) (Set.Iic (0 : ℝ)) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage hemb).mpr hψ_iict
  let E : EuclideanSpace ℝ (Fin nz) →L[ℝ] EuclideanSpace ℝ (Fin nz) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A))
  have hcomm := E.integral_comp_comm hshift_int
  rw [kklIntegralImmersion_def]
  have hint_eq :
      (∫ s in Set.Iic (0 : ℝ),
        (EuclideanSpace.equiv (Fin nz) ℝ).symm
          (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ (h (Φ s (Φ t ξ))).ofLp))) =
      ∫ s in Set.Iic (0 : ℝ), E (ψ (s + t)) := by
    refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    rw [hΦ_add s t ξ]
    have hexp : NormedSpace.exp ((-s) • A) =
        NormedSpace.exp (t • A) * NormedSpace.exp ((-(s + t)) • A) := by
      rw [← Matrix.exp_add_of_commute _ _
        (((Commute.refl A).smul_left t).smul_right (-(s + t)))]
      congr 1; rw [← add_smul]; congr 1; ring
    have hid : ∀ v : Fin nz → ℝ, ((EuclideanSpace.equiv (Fin nz) ℝ).symm v).ofLp = v :=
      fun _ ↦ rfl
    dsimp [E, ψ]
    rw [PiLp.continuousLinearEquiv_symm_apply, Matrix.toEuclideanCLM_toLp, hid, hexp]
    exact congrArg (WithLp.toLp 2) (Matrix.mulVec_mulVec _ _ _).symm
  rw [hint_eq, hcomm]
  change E (∫ s in Set.Iic (0 : ℝ), ψ (s + t)) = _
  rw [hshift, hsplit]

open scoped Matrix.Norms.L2Operator in
/-- **Improper-integral KKL immersion theorem (local-uniform sensitivity version)**: if `Φ` is a
$C^1$ global flow of `f`, `h` is $C^1$ and bounded with bounded derivative,
`‖exp (t • A)‖ ≤ K_A e^{-lamA t}` for `t ≥ 0` (`lamA > 0`), and around every point `ξ` the
backward flow sensitivity satisfies `‖fderiv ℝ (Φ s) x‖ ≤ K_Φ e^{-μ s}` (`s ≤ 0`) with
`μ < lamA`, then `kklIntegralImmersion A B Φ h` satisfies `IsKKLImmersion f h A B Set.univ`. -/
theorem isKKLImmersion_kklIntegralImmersion_of_eventually {n m nz : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin nz) (Fin nz) ℝ}
    {B : Matrix (Fin nz) (Fin m) ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M_h M_dh K_A lamA K_Φ μ : ℝ}
    (hΦ_c1 : ContDiff ℝ 1 (Function.uncurry Φ))
    (hΦ_zero : ∀ x, Φ 0 x = x)
    (hΦ_ode : ∀ t x, HasDerivAt (fun s ↦ Φ s x) (f (Φ t x)) t)
    (hΦ_add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hh_c1 : ContDiff ℝ 1 h)
    (hh_bound : ∀ x, ‖h x‖ ≤ M_h)
    (hdh_bound : ∀ x, ‖fderiv ℝ h x‖ ≤ M_dh)
    (hlam : 0 < lamA)
    (hA_decay : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ K_A * Real.exp (-lamA * t))
    (hμ : μ < lamA)
    (hΦ_deriv_bound : ∀ ξ : EuclideanSpace ℝ (Fin n), ∀ᶠ x in 𝓝 ξ, ∀ s : ℝ, s ≤ 0 →
      ‖fderiv ℝ (Φ s) x‖ ≤ K_Φ * Real.exp (-μ * s)) :
    IsKKLImmersion f h A B Set.univ (kklIntegralImmersion A B Φ h) := by
  let T := kklIntegralImmersion A B Φ h
  have hT_diff : ∀ ξ : EuclideanSpace ℝ (Fin n), DifferentiableAt ℝ T ξ := fun ξ ↦
    (hasFDerivAt_kklIntegralImmersion hΦ_c1 hh_c1 hh_bound hdh_bound hlam hA_decay hμ
      (hΦ_deriv_bound ξ)).differentiableAt
  refine ⟨fun ξ _ ↦ (hT_diff ξ).differentiableWithinAt, fun ξ _ ↦ ?_⟩
  have hlhs : HasDerivAt (fun t : ℝ ↦ T (Φ t ξ)) (fderiv ℝ T ξ (f ξ)) 0 := by
    have hode0 : HasDerivAt (fun t : ℝ ↦ Φ t ξ) (f ξ) 0 := by
      have h0 := hΦ_ode 0 ξ; rwa [hΦ_zero ξ] at h0
    have hTd0 : DifferentiableAt ℝ T (Φ 0 ξ) := by simpa [hΦ_zero ξ] using hT_diff ξ
    exact (hTd0.hasFDerivAt.comp_hasDerivAt 0 hode0).congr_deriv (by rw [hΦ_zero ξ])
  let ψ : ℝ → EuclideanSpace ℝ (Fin nz) := fun τ ↦
    (EuclideanSpace.equiv (Fin nz) ℝ).symm
      (NormedSpace.exp ((-τ) • A) *ᵥ (B *ᵥ (h (Φ τ ξ)).ofLp))
  have hψ_cont : Continuous ψ := by
    have hhΦ : Continuous fun τ : ℝ ↦ h (Φ τ ξ) :=
      hh_c1.continuous.comp (hΦ_c1.continuous.comp (continuous_id.prodMk continuous_const))
    refine ((continuous_exp_neg_smul_mul A B).clm_apply hhΦ).congr fun τ ↦ ?_
    simp [ψ, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  let M : ℝ → (EuclideanSpace ℝ (Fin nz) →L[ℝ] EuclideanSpace ℝ (Fin nz)) :=
    fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A))
  let v : ℝ → EuclideanSpace ℝ (Fin nz) := fun t ↦ T ξ + ∫ τ in (0 : ℝ)..t, ψ τ
  have hM_deriv : HasDerivAt M (Matrix.toEuclideanCLM (𝕜 := ℝ) A) 0 := by
    have hexp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A))
        (A * NormedSpace.exp ((0 : ℝ) • A)) 0 := by
      let : NormedAlgebra ℚ (Matrix (Fin nz) (Fin nz) ℝ) := .restrictScalars ℚ ℝ _
      exact hasDerivAt_exp_smul_const' A 0
    let clm : Matrix (Fin nz) (Fin nz) ℝ →L[ℝ]
        (EuclideanSpace ℝ (Fin nz) →L[ℝ] EuclideanSpace ℝ (Fin nz)) :=
      ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin nz) (n := Fin nz)).trans
        LinearMap.toContinuousLinearMap).toContinuousLinearMap
    have hclm : HasDerivAt M
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (A * NormedSpace.exp ((0 : ℝ) • A))) 0 :=
      clm.hasFDerivAt.comp_hasDerivAt 0 hexp
    exact hclm.congr_deriv (by simp [NormedSpace.exp_zero])
  have hv_deriv : HasDerivAt v (ψ 0) 0 :=
    (intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 0)
      hψ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hψ_cont.continuousAt).const_add (T ξ)
  have hrhs_prod : HasDerivAt (fun t : ℝ ↦ M t (v t))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A (v 0) + M 0 (ψ 0)) 0 :=
    hM_deriv.clm_apply hv_deriv
  have heq_curves : (fun t : ℝ ↦ T (Φ t ξ)) = fun t : ℝ ↦ M t (v t) :=
    funext (kklIntegralImmersion_flow_shift hΦ_c1 hΦ_add hh_c1 hh_bound hlam hA_decay ξ)
  rw [← heq_curves] at hrhs_prod
  have hderiv_eq := hlhs.unique hrhs_prod
  have hv0 : v 0 = T ξ := by simp [v]
  have hM0 : M 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin nz)) := by
    ext z i; simp [M, NormedSpace.exp_zero]
  have hψ0 : ψ 0 = (EuclideanSpace.equiv (Fin nz) ℝ).symm (B *ᵥ (h ξ).ofLp) := by
    simp [ψ, NormedSpace.exp_zero, hΦ_zero ξ]
  rw [hv0, hM0, ContinuousLinearMap.id_apply, hψ0] at hderiv_eq
  rw [hderiv_eq]
  ext i
  rfl

open scoped Matrix.Norms.L2Operator in
/-- **Improper-integral KKL immersion theorem**: for a $C^1$ global flow `Φ` of `f` with bounded
$C^1$ output `h` (`‖h x‖ ≤ M_h`, `‖fderiv ℝ h x‖ ≤ M_dh`), if
`‖NormedSpace.exp (t • A)‖ ≤ K_A * Real.exp (-lamA * t)` for `t ≥ 0` (`lamA > 0`) and
`‖fderiv ℝ (Φ s) x‖ ≤ K_Φ * Real.exp (-μ * s)` for `s ≤ 0` with `μ < lamA`, then
`kklIntegralImmersion A B Φ h` satisfies `IsKKLImmersion f h A B Set.univ`. -/
theorem isKKLImmersion_kklIntegralImmersion {n m nz : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin nz) (Fin nz) ℝ}
    {B : Matrix (Fin nz) (Fin m) ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M_h M_dh K_A lamA K_Φ μ : ℝ}
    (hΦ_c1 : ContDiff ℝ 1 (Function.uncurry Φ))
    (hΦ_zero : ∀ x, Φ 0 x = x)
    (hΦ_ode : ∀ t x, HasDerivAt (fun s ↦ Φ s x) (f (Φ t x)) t)
    (hΦ_add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hh_c1 : ContDiff ℝ 1 h)
    (hh_bound : ∀ x, ‖h x‖ ≤ M_h)
    (hdh_bound : ∀ x, ‖fderiv ℝ h x‖ ≤ M_dh)
    (hlam : 0 < lamA)
    (hA_decay : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ K_A * Real.exp (-lamA * t))
    (hμ : μ < lamA)
    (hΦ_deriv_bound : ∀ x : EuclideanSpace ℝ (Fin n), ∀ s : ℝ, s ≤ 0 →
      ‖fderiv ℝ (Φ s) x‖ ≤ K_Φ * Real.exp (-μ * s)) :
    IsKKLImmersion f h A B Set.univ (kklIntegralImmersion A B Φ h) :=
  isKKLImmersion_kklIntegralImmersion_of_eventually hΦ_c1 hΦ_zero hΦ_ode hΦ_add hh_c1 hh_bound
    hdh_bound hlam hA_decay hμ fun _ ↦ Eventually.of_forall (hΦ_deriv_bound ·)

end IntegralImmersion

/-! ### 4. Backward Exit Time, Backward Distinguishability, and Benchmark Witnesses -/

section BackwardDistinguishability

/-- The **backward exit time** of a trajectory `s ↦ Φ s ξ` from a set `U`, defined as the
infimum in `EReal` of all nonpositive times `r ≤ 0` such that `Φ s ξ ∈ U` for all `s ∈ [r, 0]`.
It equals `⊥` (`-∞`) when the backward orbit remains in `U` for all `s ≤ 0`, and `⊤` (`+∞`) when
`Φ 0 ξ ∉ U`. -/
noncomputable def backwardExitTime {n : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) : EReal :=
  sInf { t : EReal | ∃ r : ℝ, t = r ∧ r ≤ 0 ∧ ∀ s ∈ Set.Icc r 0, Φ s ξ ∈ U }

/-- Definitional unfolding of `Dynamics.backwardExitTime`. -/
theorem backwardExitTime_def {n : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    backwardExitTime Φ U ξ =
      sInf { t : EReal | ∃ r : ℝ, t = r ∧ r ≤ 0 ∧ ∀ s ∈ Set.Icc r 0, Φ s ξ ∈ U } := rfl

/-- If `Φ 0 ξ ∈ U`, then `backwardExitTime Φ U ξ ≤ 0`. -/
theorem backwardExitTime_nonpos_of_mem {n : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {U : Set (EuclideanSpace ℝ (Fin n))} {ξ : EuclideanSpace ℝ (Fin n)}
    (h0 : Φ 0 ξ ∈ U) :
    backwardExitTime Φ U ξ ≤ 0 := by
  refine sInf_le ⟨0, rfl, le_rfl, fun s hs ↦ ?_⟩
  have hs0 : s = 0 := le_antisymm hs.2 hs.1
  rwa [hs0]

/-- If `Φ 0 ξ ∉ U`, then `backwardExitTime Φ U ξ = ⊤`. -/
theorem backwardExitTime_eq_top_of_not_mem {n : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {U : Set (EuclideanSpace ℝ (Fin n))} {ξ : EuclideanSpace ℝ (Fin n)}
    (h0 : Φ 0 ξ ∉ U) :
    backwardExitTime Φ U ξ = ⊤ := by
  have hempty :
      { t : EReal | ∃ r : ℝ, t = r ∧ r ≤ 0 ∧ ∀ s ∈ Set.Icc r 0, Φ s ξ ∈ U } = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro r _ hr hIcc
    exact h0 (hIcc 0 ⟨hr, le_rfl⟩)
  rw [backwardExitTime_def, hempty, sInf_empty]

/-- If `r ≤ 0` and `Φ s ξ ∈ U` for all `s ∈ Set.Icc r 0`, then `backwardExitTime Φ U ξ ≤ r`. -/
theorem backwardExitTime_le_of_forall_mem_Icc {n : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {U : Set (EuclideanSpace ℝ (Fin n))} {ξ : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (hr : r ≤ 0) (hIcc : ∀ s ∈ Set.Icc r 0, Φ s ξ ∈ U) :
    backwardExitTime Φ U ξ ≤ (r : EReal) :=
  sInf_le ⟨r, rfl, hr, hIcc⟩

/-- If `backwardExitTime Φ U ξ < (r : EReal)`, then `Φ s ξ ∈ U` for every `s ∈ Set.Icc r 0`. -/
theorem forall_mem_Icc_of_backwardExitTime_lt {n : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {U : Set (EuclideanSpace ℝ (Fin n))} {ξ : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (hlt : backwardExitTime Φ U ξ < (r : EReal)) :
    ∀ s ∈ Set.Icc r 0, Φ s ξ ∈ U := by
  obtain ⟨t, ⟨r', rfl, _, hIcc⟩, htr⟩ := sInf_lt_iff.mp hlt
  have hrr' : r' < r := EReal.coe_lt_coe_iff.mp htr
  intro s hs
  exact hIcc s ⟨hrr'.le.trans hs.1, hs.2⟩

/-- `backwardExitTime Φ U ξ = ⊥` if and only if `Φ s ξ ∈ U` for all `s ≤ 0`. -/
theorem backwardExitTime_eq_bot_iff {n : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    backwardExitTime Φ U ξ = ⊥ ↔ ∀ s ≤ 0, Φ s ξ ∈ U := by
  constructor
  · intro hbot s hs
    have hlt : backwardExitTime Φ U ξ < (s : EReal) := by
      rw [hbot]
      exact EReal.bot_lt_coe s
    exact forall_mem_Icc_of_backwardExitTime_lt Φ hlt s ⟨le_rfl, hs⟩
  · intro hall
    have ha : ∀ r : ℝ, r ≤ 0 → backwardExitTime Φ U ξ ≤ (r : EReal) :=
      fun r hr ↦ backwardExitTime_le_of_forall_mem_Icc Φ hr fun s hs ↦ hall s hs.2
    refine le_antisymm ?_ bot_le
    by_contra hnot
    have hbot : ⊥ < backwardExitTime Φ U ξ := not_le.mp hnot
    have htop : backwardExitTime Φ U ξ < ⊤ :=
      lt_of_le_of_lt (ha 0 le_rfl) (EReal.coe_lt_top 0)
    have hcoe : (backwardExitTime Φ U ξ).toReal = backwardExitTime Φ U ξ :=
      EReal.coe_toReal (ne_of_lt htop) (ne_of_gt hbot)
    set x : ℝ := (backwardExitTime Φ U ξ).toReal
    have hx : (x : EReal) ≤ ((min 0 (x - 1) : ℝ) : EReal) := by
      rw [hcoe]
      exact ha (min 0 (x - 1)) (min_le_left _ _)
    rw [EReal.coe_le_coe_iff] at hx
    linarith [min_le_right 0 (x - 1)]

/-- A system `(Φ, h)` is **backward `𝒪`-distinguishable on `𝒳` with time margin `ε`** if
`0 < ε` and for every pair of distinct states `ξ₁, ξ₂ ∈ 𝒳`, there exists a backward time `t ≤ 0`
strictly after `max (backwardExitTime Φ 𝒪 ξ₁) (backwardExitTime Φ 𝒪 ξ₂) + ε` at which
`h (Φ t ξ₁) ≠ h (Φ t ξ₂)`. -/
def IsBackwardDistinguishable {n m : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (𝒳 𝒪 : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) : Prop :=
  0 < ε ∧
    ∀ ξ₁ ∈ 𝒳, ∀ ξ₂ ∈ 𝒳, ξ₁ ≠ ξ₂ →
      ∃ t : ℝ,
        max (backwardExitTime Φ 𝒪 ξ₁) (backwardExitTime Φ 𝒪 ξ₂) + (ε : EReal) <
          (t : EReal) ∧
        t ≤ 0 ∧ h (Φ t ξ₁) ≠ h (Φ t ξ₂)

/-- Definitional unfolding of `Dynamics.IsBackwardDistinguishable`. -/
theorem isBackwardDistinguishable_def {n m : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (𝒳 𝒪 : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    IsBackwardDistinguishable Φ h 𝒳 𝒪 ε =
      (0 < ε ∧
        ∀ ξ₁ ∈ 𝒳, ∀ ξ₂ ∈ 𝒳, ξ₁ ≠ ξ₂ →
          ∃ t : ℝ,
            max (backwardExitTime Φ 𝒪 ξ₁) (backwardExitTime Φ 𝒪 ξ₂) + (ε : EReal) <
              (t : EReal) ∧
            t ≤ 0 ∧ h (Φ t ξ₁) ≠ h (Φ t ξ₂)) := rfl

/-- Characterization of `Dynamics.IsBackwardDistinguishable`. -/
@[grind =]
theorem isBackwardDistinguishable_iff {n m : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {𝒳 𝒪 : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ} :
    IsBackwardDistinguishable Φ h 𝒳 𝒪 ε ↔
      0 < ε ∧
        ∀ ξ₁ ∈ 𝒳, ∀ ξ₂ ∈ 𝒳, ξ₁ ≠ ξ₂ →
          ∃ t : ℝ,
            max (backwardExitTime Φ 𝒪 ξ₁) (backwardExitTime Φ 𝒪 ξ₂) + (ε : EReal) <
              (t : EReal) ∧
            t ≤ 0 ∧ h (Φ t ξ₁) ≠ h (Φ t ξ₂) := Iff.rfl

/-- Enlarging the target set `U ⊆ V` can only make `backwardExitTime` earlier (smaller or equal).
-/
theorem backwardExitTime_antitone_set {n : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hUV : U ⊆ V)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    backwardExitTime Φ V ξ ≤ backwardExitTime Φ U ξ :=
  sInf_le_sInf fun _ ⟨r, hr, hr0, hIcc⟩ ↦ ⟨r, hr, hr0, fun s hs ↦ hUV (hIcc s hs)⟩

/-- `backwardExitTime Φ Set.univ ξ = ⊥` everywhere. -/
@[simp]
theorem backwardExitTime_univ {n : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    backwardExitTime Φ Set.univ ξ = ⊥ :=
  (backwardExitTime_eq_bot_iff Φ Set.univ ξ).mpr fun _ _ ↦ Set.mem_univ _

/-- `backwardExitTime Φ ∅ ξ = ⊤` everywhere. -/
@[simp]
theorem backwardExitTime_empty {n : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    backwardExitTime Φ ∅ ξ = ⊤ :=
  backwardExitTime_eq_top_of_not_mem Φ (Set.notMem_empty _)

/-- When `𝒪 = Set.univ`, `backwardExitTime Φ Set.univ ξ = ⊥` everywhere, so backward
distinguishability reduces to `0 < ε` together with output separation on `(-∞, 0]`. -/
theorem isBackwardDistinguishable_univ_iff {n m : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (𝒳 : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    IsBackwardDistinguishable Φ h 𝒳 Set.univ ε ↔
      0 < ε ∧ ∀ ξ₁ ∈ 𝒳, ∀ ξ₂ ∈ 𝒳, ξ₁ ≠ ξ₂ →
        ∃ t : ℝ, t ≤ 0 ∧ h (Φ t ξ₁) ≠ h (Φ t ξ₂) := by
  simp [isBackwardDistinguishable_iff]

/-- From backward `𝒪`-distinguishability, any two distinct states `ξ₁, ξ₂ ∈ 𝒳` admit a backward
time `t ≤ 0` at which both trajectories remain in `𝒪` and `h (Φ t ξ₁) ≠ h (Φ t ξ₂)`. -/
theorem IsBackwardDistinguishable.exists_mem_obs_and_ne {n m : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {𝒳 𝒪 : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hdist : IsBackwardDistinguishable Φ h 𝒳 𝒪 ε)
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)} (h₁ : ξ₁ ∈ 𝒳) (h₂ : ξ₂ ∈ 𝒳) (hne : ξ₁ ≠ ξ₂) :
    ∃ t : ℝ, t ≤ 0 ∧ Φ t ξ₁ ∈ 𝒪 ∧ Φ t ξ₂ ∈ 𝒪 ∧ h (Φ t ξ₁) ≠ h (Φ t ξ₂) := by
  obtain ⟨t, hlt, ht0, hne_h⟩ := hdist.2 ξ₁ h₁ ξ₂ h₂ hne
  set m := max (backwardExitTime Φ 𝒪 ξ₁) (backwardExitTime Φ 𝒪 ξ₂)
  have hmlt : m < (t : EReal) := by
    by_contra hle
    have htm : (t : EReal) ≤ m := not_lt.mp hle
    have h1 : ((t + ε : ℝ) : EReal) ≤ m + (ε : EReal) := by
      rw [EReal.coe_add]
      exact add_le_add_left htm (ε : EReal)
    have h2 : (t : EReal) < ((t + ε : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right t hdist.1)
    exact not_lt.mpr (h2.le.trans h1) hlt
  have hmem₁ := forall_mem_Icc_of_backwardExitTime_lt Φ
    (lt_of_le_of_lt (le_max_left _ _) hmlt) t ⟨le_rfl, ht0⟩
  have hmem₂ := forall_mem_Icc_of_backwardExitTime_lt Φ
    (lt_of_le_of_lt (le_max_right _ _) hmlt) t ⟨le_rfl, ht0⟩
  exact ⟨t, ht0, hmem₁, hmem₂, hne_h⟩

end BackwardDistinguishability

/-! ### 5. Concrete 2D Benchmark Witnesses -/

section BenchmarkWitnesses

/-- Diagonal Hurwitz observer drift matrix `diag(-2, -3)` on `Fin 2`. -/
noncomputable def kklBenchmarkA : Matrix (Fin 2) (Fin 2) ℝ :=
  -Matrix.diagonal ![2, 3]

/-- Single-input observer injection vector `[1, 1]ᵀ` on `Fin 2`. -/
noncomputable def kklBenchmarkB : Matrix (Fin 2) (Fin 1) ℝ :=
  !![1; 1]

/-- Planar harmonic oscillator vector field `f(x₀, x₁) = (x₁, -x₀)`. -/
noncomputable def kklBenchmarkPlantField (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, -x 0]

/-- Scalar position readout `h(x₀, x₁) = x₀`. -/
noncomputable def kklBenchmarkOutput (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm ![x 0]

/-- Sylvester KKL immersion matrix `[[2/5, -1/5], [3/10, -1/10]]`. -/
noncomputable def kklBenchmarkImmersionMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 / 5, -1 / 5; 3 / 10, -1 / 10]

/-- Exact integer inverse matrix `[[-5, 10], [-15, 20]]` of `kklBenchmarkImmersionMat`. -/
noncomputable def kklBenchmarkInverseMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-5, 10; -15, 20]

/-- Exact KKL immersion `T(x) = kklBenchmarkImmersionMat *ᵥ x`. -/
noncomputable def kklBenchmarkImmersion (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin kklBenchmarkImmersionMat).toContinuousLinearMap x

/-- Exact state-reconstruction decoder `S(z) = kklBenchmarkInverseMat *ᵥ z`. -/
noncomputable def kklBenchmarkInverse (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin kklBenchmarkInverseMat).toContinuousLinearMap z

/-- Global rotational flow `Φ(s, (x₀, x₁)) = (x₀ cos s + x₁ sin s, -x₀ sin s + x₁ cos s)`. -/
noncomputable def kklBenchmarkFlow (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![x 0 * Real.cos s + x 1 * Real.sin s, -x 0 * Real.sin s + x 1 * Real.cos s]

/-- Evaluating `kklBenchmarkFlow` at `s = 0` yields the identity map. -/
@[simp]
theorem kklBenchmarkFlow_zero (x : EuclideanSpace ℝ (Fin 2)) :
    kklBenchmarkFlow 0 x = x := by
  ext i
  fin_cases i <;> simp [kklBenchmarkFlow]

/-- `kklBenchmarkA` is Hurwitz stable. -/
theorem isHurwitzStable_kklBenchmarkA : kklBenchmarkA.IsHurwitzStable := by
  refine isHurwitzStable_neg_diagonal ![2, 3] fun i ↦ ?_
  fin_cases i <;> norm_num

/-- `(kklBenchmarkA, kklBenchmarkB)` is Kalman controllable. -/
theorem isControllable_kklBenchmarkAB : kklBenchmarkA.IsControllable kklBenchmarkB := by
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  have h0 := congrFun (hv 0) 0
  have h1 := congrFun (hv 1) 0
  rw [pow_zero, Matrix.mul_one] at h0
  rw [pow_one] at h1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.transpose_apply, kklBenchmarkA, kklBenchmarkB, Matrix.neg_apply,
    Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, zero_ne_one, one_ne_zero, neg_zero, mul_zero, add_zero, zero_add,
    Pi.zero_apply] at h0 h1
  have hv0 : v 0 = 0 := by linarith
  have hv1 : v 1 = 0 := by linarith
  ext i
  fin_cases i <;> assumption

/-- Exact squared $H_2$ norm `ltiH2NormSq kklBenchmarkA kklBenchmarkB = 5 / 12`. -/
theorem ltiH2NormSq_kklBenchmarkAB : ltiH2NormSq kklBenchmarkA kklBenchmarkB = 5 / 12 := by
  rw [kklBenchmarkA, ltiH2NormSq_neg_diagonal ![2, 3] (fun i ↦ by fin_cases i <;> norm_num)]
  simp [kklBenchmarkB, Fin.sum_univ_two]
  norm_num

/-- Exact $H_2$ norm `ltiH2Norm kklBenchmarkA kklBenchmarkB = √(5 / 12)`. -/
theorem ltiH2Norm_kklBenchmarkAB :
    ltiH2Norm kklBenchmarkA kklBenchmarkB = Real.sqrt (5 / 12) := by
  rw [ltiH2Norm_def, ltiH2NormSq_kklBenchmarkAB]

/-- `kklBenchmarkImmersion` solves the KKL immersion PDE on `Set.univ`. -/
theorem isKKLImmersion_kklBenchmark :
    IsKKLImmersion kklBenchmarkPlantField kklBenchmarkOutput
      kklBenchmarkA kklBenchmarkB Set.univ kklBenchmarkImmersion := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin kklBenchmarkImmersionMat).toContinuousLinearMap
  have hL_eq : kklBenchmarkImmersion = L := rfl
  rw [hL_eq]
  refine ⟨L.differentiable.differentiableOn, fun x _ ↦ ?_⟩
  rw [ContinuousLinearMap.fderiv]
  ext i
  fin_cases i <;>
    simp [L, kklBenchmarkImmersionMat, kklBenchmarkPlantField,
      kklBenchmarkOutput, kklBenchmarkA, kklBenchmarkB, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- `kklBenchmarkInverse` is a global left-inverse of `kklBenchmarkImmersion`. -/
theorem kklBenchmarkInverse_leftInverse (x : EuclideanSpace ℝ (Fin 2)) :
    kklBenchmarkInverse (kklBenchmarkImmersion x) = x := by
  ext i
  fin_cases i <;>
    simp [kklBenchmarkInverse, kklBenchmarkImmersion, kklBenchmarkInverseMat,
      kklBenchmarkImmersionMat, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- `kklBenchmarkInverse` is globally Lipschitz. -/
theorem lipschitzWith_kklBenchmarkInverse :
    ∃ L_S : ℝ≥0, LipschitzWith L_S kklBenchmarkInverse :=
  ⟨‖(Matrix.toEuclideanLin kklBenchmarkInverseMat).toContinuousLinearMap‖₊,
    (Matrix.toEuclideanLin kklBenchmarkInverseMat).toContinuousLinearMap.lipschitzWith⟩

/-- `(kklBenchmarkFlow, kklBenchmarkOutput)` is backward distinguishable on `Set.univ` with margin
`ε = 1`. -/
theorem isBackwardDistinguishable_kklBenchmark :
    IsBackwardDistinguishable kklBenchmarkFlow kklBenchmarkOutput Set.univ Set.univ 1 := by
  rw [isBackwardDistinguishable_univ_iff]
  refine ⟨zero_lt_one, fun ξ₁ _ ξ₂ _ hne ↦ ?_⟩
  by_cases h0 : ξ₁ 0 = ξ₂ 0
  · refine ⟨-(Real.pi / 2), by linarith [Real.pi_pos], fun heq ↦ hne ?_⟩
    have hcoord := congrFun (congrArg WithLp.ofLp heq) 0
    change (kklBenchmarkFlow (-(Real.pi / 2)) ξ₁) 0 =
      (kklBenchmarkFlow (-(Real.pi / 2)) ξ₂) 0 at hcoord
    dsimp [kklBenchmarkFlow] at hcoord
    simp only [Real.cos_neg, Real.cos_pi_div_two, mul_zero, Real.sin_neg, Real.sin_pi_div_two,
      mul_neg, mul_one, zero_add] at hcoord
    ext i
    fin_cases i <;> [exact h0; exact neg_inj.mp hcoord]
  · refine ⟨0, le_rfl, fun heq ↦ h0 ?_⟩
    have hcoord := congrFun (congrArg WithLp.ofLp heq) 0
    change (kklBenchmarkFlow 0 ξ₁) 0 = (kklBenchmarkFlow 0 ξ₂) 0 at hcoord
    dsimp [kklBenchmarkFlow] at hcoord
    simpa using hcoord

/-- **Concrete 2D Hurwitz controllable KKL observer benchmark witness**: packages Hurwitz
stability of `A = diag(-2, -3)`, Kalman controllability of `(A, B)`, exact $H_2$ norm
`√(5 / 12)`, exact global KKL immersion `T`, Lipschitz left-inverse `S`, backward
distinguishability on `Set.univ`, and exponential observer convergence `z t - T (x t) → 0` and
`S (z t) - x t → 0` along any plant/observer trajectory pair. -/
theorem kkl_linear_benchmark_witness :
    kklBenchmarkA.IsHurwitzStable ∧
      kklBenchmarkA.IsControllable kklBenchmarkB ∧
      ltiH2NormSq kklBenchmarkA kklBenchmarkB = 5 / 12 ∧
      ltiH2Norm kklBenchmarkA kklBenchmarkB = Real.sqrt (5 / 12) ∧
      IsKKLImmersion kklBenchmarkPlantField kklBenchmarkOutput
        kklBenchmarkA kklBenchmarkB Set.univ kklBenchmarkImmersion ∧
      (∀ x, kklBenchmarkInverse (kklBenchmarkImmersion x) = x) ∧
      (∃ L_S : ℝ≥0, LipschitzWith L_S kklBenchmarkInverse) ∧
      IsBackwardDistinguishable kklBenchmarkFlow kklBenchmarkOutput Set.univ Set.univ 1 ∧
      (∀ (x z : ℝ → EuclideanSpace ℝ (Fin 2)),
        (∀ t, HasDerivAt x (kklBenchmarkPlantField (x t)) t) →
        (∀ t, HasDerivAt z ((EuclideanSpace.equiv (Fin 2) ℝ).symm
          (kklBenchmarkA *ᵥ (z t).ofLp +
            kklBenchmarkB *ᵥ (kklBenchmarkOutput (x t)).ofLp)) t) →
        Tendsto (fun t ↦ z t - kklBenchmarkImmersion (x t)) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ kklBenchmarkInverse (z t) - x t) atTop (𝓝 0)) := by
  refine ⟨isHurwitzStable_kklBenchmarkA, isControllable_kklBenchmarkAB,
    ltiH2NormSq_kklBenchmarkAB, ltiH2Norm_kklBenchmarkAB, isKKLImmersion_kklBenchmark,
    kklBenchmarkInverse_leftInverse, lipschitzWith_kklBenchmarkInverse,
    isBackwardDistinguishable_kklBenchmark, fun x z hx hz ↦ ?_⟩
  have herr : Tendsto (fun t ↦ z t - kklBenchmarkImmersion (x t)) atTop (𝓝 0) :=
    tendsto_kklObserverError_atTop_zero isHurwitzStable_kklBenchmarkA
      isKKLImmersion_kklBenchmark isOpen_univ (fun _ ↦ Set.mem_univ _) hx hz
  obtain ⟨L_S, hL_S⟩ := lipschitzWith_kklBenchmarkInverse
  exact ⟨herr, tendsto_stateEstimate_atTop_of_leftInverse hL_S
    (fun t ↦ kklBenchmarkInverse_leftInverse (x t)) herr⟩

private noncomputable def pairToEuclidean2 : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun q ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q.1, q.2]
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    cont := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> continuity) }

private lemma contDiff_kklBenchmarkFlow : ContDiff ℝ 1 (Function.uncurry kklBenchmarkFlow) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hcomp : Function.uncurry kklBenchmarkFlow = fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      pairToEuclidean2 (p.2 0 * Real.cos p.1 + p.2 1 * Real.sin p.1,
        -p.2 0 * Real.sin p.1 + p.2 1 * Real.cos p.1) := by
    ext ⟨s, x⟩ i
    fin_cases i <;> simp [kklBenchmarkFlow, pairToEuclidean2]
  rw [hcomp]
  refine pairToEuclidean2.contDiff.comp (ContDiff.prodMk ?_ ?_)
  · exact ((p0.contDiff.comp contDiff_snd).mul (Real.contDiff_cos.comp contDiff_fst)).add
      ((p1.contDiff.comp contDiff_snd).mul (Real.contDiff_sin.comp contDiff_fst))
  · exact (((p0.contDiff.comp contDiff_snd).neg).mul
      (Real.contDiff_sin.comp contDiff_fst)).add
      ((p1.contDiff.comp contDiff_snd).mul (Real.contDiff_cos.comp contDiff_fst))

/-- **Concrete 2D rotational-flow witness for `isKKLImmersion_kklIntegralImmersion`**: for the
planar harmonic oscillator flow `kklBenchmarkFlow`, bounded $C^1$ nonlinear output
`h(x) = sin(x₀)`, and `A = diag(-2, -3)`, the improper-integral immersion
`kklIntegralImmersion kklBenchmarkA kklBenchmarkB kklBenchmarkFlow h` satisfies `IsKKLImmersion` on
`Set.univ`. -/
theorem kkl_integral_immersion_rotational_witness :
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm ![Real.sin (x 0)]
    IsKKLImmersion kklBenchmarkPlantField h kklBenchmarkA kklBenchmarkB Set.univ
      (kklIntegralImmersion kklBenchmarkA kklBenchmarkB kklBenchmarkFlow h) := by
  intro h
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toContinuousLinearMap
  have he1_eq : ∀ r : ℝ, e1 r = (EuclideanSpace.equiv (Fin 1) ℝ).symm ![r] := fun r ↦ by
    ext i; fin_cases i; rfl
  have hΦ_ode : ∀ t x, HasDerivAt (fun s ↦ kklBenchmarkFlow s x)
      (kklBenchmarkPlantField (kklBenchmarkFlow t x)) t := fun t x ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ x 0 * Real.cos s + x 1 * Real.sin s)
        (x 0 * (-Real.sin t) + x 1 * Real.cos t) t :=
      ((Real.hasDerivAt_cos t).const_mul (x 0)).add ((Real.hasDerivAt_sin t).const_mul (x 1))
    have hd2 : HasDerivAt (fun s : ℝ ↦ -x 0 * Real.sin s + x 1 * Real.cos s)
        (-x 0 * Real.cos t + x 1 * (-Real.sin t)) t :=
      ((Real.hasDerivAt_sin t).const_mul (-x 0)).add ((Real.hasDerivAt_cos t).const_mul (x 1))
    refine (pairToEuclidean2.hasFDerivAt.comp_hasDerivAt t (hd1.prodMk hd2)).congr_deriv ?_
    ext i
    fin_cases i
    · simp [pairToEuclidean2, kklBenchmarkPlantField, kklBenchmarkFlow]
    · simp [pairToEuclidean2, kklBenchmarkPlantField, kklBenchmarkFlow]; ring
  have hΦ_add : ∀ s t x, kklBenchmarkFlow s (kklBenchmarkFlow t x) =
      kklBenchmarkFlow (s + t) x := fun s t x ↦ by
    ext i
    simp only [kklBenchmarkFlow, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply]
    fin_cases i <;> [simp [Real.cos_add, Real.sin_add]; simp [Real.cos_add, Real.sin_add]] <;> ring
  have hh_c1 : ContDiff ℝ 1 h := by
    have heq : h = fun x ↦ e1 (Real.sin (p0 x)) := funext fun x ↦ (he1_eq (Real.sin (x 0))).symm
    rw [heq]
    exact e1.contDiff.comp (Real.contDiff_sin.comp p0.contDiff)
  have hh_bound : ∀ x, ‖h x‖ ≤ 1 := fun x ↦ by
    rw [← Real.sqrt_one, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp only [h, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs, sq_abs,
      Finset.sum_singleton, sq_le_one_iff_abs_le_one]
    exact Real.abs_sin_le_one (x 0)
  have hdh_bound : ∀ x, ‖fderiv ℝ h x‖ ≤ 1 := fun x ↦ by
    have heq : h = fun y ↦ e1 (Real.sin (p0 y)) := funext fun y ↦ (he1_eq (Real.sin (y 0))).symm
    have hderiv_eq : fderiv ℝ h x = (Real.cos (x 0)) • (e1.comp p0) := by
      rw [heq]
      have h1 : HasFDerivAt (fun r : ℝ ↦ e1 (Real.sin r))
          ((Real.cos (p0 x)) • e1) (p0 x) := by
        have hcomp :=
          (e1.hasFDerivAt.comp_hasDerivAt (p0 x) (Real.hasDerivAt_sin (p0 x))).hasFDerivAt
        refine hcomp.congr_fderiv ?_
        refine ContinuousLinearMap.ext fun r ↦ PiLp.ext fun i ↦ ?_
        fin_cases i; simp [e1, mul_comm]
      have hf : fderiv ℝ (fun y ↦ e1 (Real.sin (p0 y))) x =
          ((Real.cos (p0 x)) • e1).comp p0 :=
        (h1.comp x p0.hasFDerivAt).fderiv
      rw [hf]
      refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
      fin_cases i; simp [e1, p0]
    rw [hderiv_eq, norm_smul, Real.norm_eq_abs]
    have he1_norm : ‖e1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound e1 zero_le_one fun r ↦ by
      rw [he1_eq r, EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    have hp0_norm : ‖p0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound p0 zero_le_one fun v ↦ by
      simpa [p0] using PiLp.norm_apply_le v 0
    calc
      |Real.cos (x 0)| * ‖e1.comp p0‖
          ≤ 1 * (‖e1‖ * ‖p0‖) := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact ContinuousLinearMap.opNorm_comp_le e1 p0
      _ ≤ 1 * (1 * 1) := by gcongr
      _ = 1 := by norm_num
  open scoped Matrix.Norms.L2Operator in
  have hA_decay : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • kklBenchmarkA)‖ ≤ 1 * Real.exp (-2 * t) := fun t ht ↦ by
    have hdiag : t • kklBenchmarkA = Matrix.diagonal (fun i : Fin 2 ↦ -(t * ![2, 3] i)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [kklBenchmarkA]
    rw [hdiag, Matrix.exp_diagonal, Matrix.l2_opNorm_diagonal, one_mul,
      pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
    intro i
    rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    fin_cases i <;> simp <;> linarith
  have hΦ_deriv_bound : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ s : ℝ, s ≤ 0 →
      ‖fderiv ℝ (kklBenchmarkFlow s) x‖ ≤ 1 * Real.exp (-0 * s) := fun x s _ ↦ by
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
    let rot : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := kklBenchmarkFlow s
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [kklBenchmarkFlow] <;> ring
        map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [kklBenchmarkFlow] <;> ring
        cont := contDiff_kklBenchmarkFlow.continuous.comp
          (continuous_const.prodMk continuous_id) }
    have hrot : fderiv ℝ (kklBenchmarkFlow s) x = rot := rot.hasFDerivAt.fderiv
    rw [hrot]
    refine ContinuousLinearMap.opNorm_le_bound rot zero_le_one fun v ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have hid : (rot v 0) ^ 2 + (rot v 1) ^ 2 =
        (v 0 ^ 2 + v 1 ^ 2) * (Real.sin s ^ 2 + Real.cos s ^ 2) := by
      change (kklBenchmarkFlow s v) 0 ^ 2 + (kklBenchmarkFlow s v) 1 ^ 2 =
        (v 0 ^ 2 + v 1 ^ 2) * (Real.sin s ^ 2 + Real.cos s ^ 2)
      simp only [kklBenchmarkFlow, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hid, Real.sin_sq_add_cos_sq, mul_one]
  exact isKKLImmersion_kklIntegralImmersion contDiff_kklBenchmarkFlow kklBenchmarkFlow_zero
    hΦ_ode hΦ_add hh_c1 hh_bound hdh_bound (by norm_num) hA_decay (by norm_num) hΦ_deriv_bound

end BenchmarkWitnesses

end Dynamics
