module

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time SISO ODE Plants, Steady-State Sensitivity, and Cone Monotonicity

First-order variational theory, local Hurwitz exponential stability, pointed-cone orderings, and
Kamke–Müller cooperative comparison theorems for continuous-time $C^1$ single-input single-output
(SISO) ODE plants on `EuclideanSpace ℝ (Fin n)`:

* `Dynamics.SisoPlant`: continuous-time $C^1$ SISO plant with state vector field `vf` and scalar
  output map `out` on `EuclideanSpace ℝ (Fin n)`.
* `Dynamics.SisoPlant.IsTrajectoryOn`, `Dynamics.SisoPlant.IsEquilibrium`,
  `Dynamics.SisoPlant.IsSteadyStateMapOn`, and `Dynamics.SisoPlant.transferFun`.
* `Dynamics.SisoPlant.hasFDerivAt_vf`, `Dynamics.SisoPlant.hasDerivAt_steadyStateMap`, and
  `Dynamics.SisoPlant.hasDerivAt_transferFun`: total Fréchet derivative and steady-state transfer
  sensitivity `T'(u₀) = -C (A⁻¹ b)`.
* `Dynamics.SisoPlant.exists_ball_localExpDecay_of_isHurwitzStable`: local exponential stability
  of Hurwitz equilibria under constant nominal input.
* `Dynamics.ConeLE` and `Dynamics.nonnegOrthantCone`: pointed-cone order relation `y - x ∈ K` on
  general real modules and the standard nonnegative orthant cone on `EuclideanSpace ℝ (Fin n)`.
* `Dynamics.SisoPlant.IsMonotoneOn`, `Dynamics.SisoPlant.steadyState_coneLE_of_isMonotoneOn`,
  `Dynamics.SisoPlant.isMonotoneOn_nonnegOrthant_of_cooperative`, and
  `Dynamics.SisoPlant.isMonotoneOn_affine`: cone-monotone SISO systems and cooperative comparison.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Pointwise

namespace Dynamics

/-- A continuous-time $C^1$ single-input single-output (SISO) ODE plant on
`EuclideanSpace ℝ (Fin n)` with state vector field `vf` and scalar readout `out`. -/
@[ext]
structure SisoPlant (n : ℕ) where
  /-- State dynamics `x' = vf x u`. -/
  vf : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)
  /-- Scalar output readout `y = out x`. -/
  out : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Continuous differentiability of `(x, u) ↦ vf x u`. -/
  contDiff_vf : ContDiff ℝ 1 (Function.uncurry vf)
  /-- Continuous differentiability of `x ↦ out x`. -/
  contDiff_out : ContDiff ℝ 1 out

namespace SisoPlant

variable {n : ℕ}

/-- A curve `x : ℝ → EuclideanSpace ℝ (Fin n)` is a trajectory of `P` driven by `u : ℝ → ℝ` on
`s : Set ℝ` if `HasDerivWithinAt x (P.vf (x t) (u t)) s t` for all `t ∈ s`. -/
def IsTrajectoryOn (P : SisoPlant n) (u : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt x (P.vf (x t) (u t)) s t

/-- Definitional unfolding of `Dynamics.SisoPlant.IsTrajectoryOn`. -/
theorem isTrajectoryOn_def (P : SisoPlant n) (u : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (s : Set ℝ) :
    P.IsTrajectoryOn u x s = ∀ t ∈ s, HasDerivWithinAt x (P.vf (x t) (u t)) s t := by rfl

/-- Characterization of `Dynamics.SisoPlant.IsTrajectoryOn`. -/
@[simp, grind =]
theorem isTrajectoryOn_iff {P : SisoPlant n} {u : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {s : Set ℝ} :
    P.IsTrajectoryOn u x s ↔ ∀ t ∈ s, HasDerivWithinAt x (P.vf (x t) (u t)) s t := by rfl

/-- Restricting a trajectory of `P` to a subset `s₁ ⊆ s₂`. -/
theorem IsTrajectoryOn.mono {P : SisoPlant n} {u : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {s₁ s₂ : Set ℝ} (hx : P.IsTrajectoryOn u x s₂) (hs : s₁ ⊆ s₂) :
    P.IsTrajectoryOn u x s₁ :=
  fun t ht ↦ (hx t (hs ht)).mono hs

/-- Every trajectory of `P` on `s` is continuous on `s`. -/
theorem IsTrajectoryOn.continuousOn {P : SisoPlant n} {u : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ} (hx : P.IsTrajectoryOn u x s) :
    ContinuousOn x s :=
  fun t ht ↦ (hx t ht).continuousWithinAt

/-- A pair `(x₀, u₀)` is an equilibrium of `P` if `P.vf x₀ u₀ = 0`. -/
def IsEquilibrium (P : SisoPlant n) (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : ℝ) : Prop :=
  P.vf x₀ u₀ = 0

/-- Definitional unfolding of `Dynamics.SisoPlant.IsEquilibrium`. -/
theorem isEquilibrium_def (P : SisoPlant n) (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : ℝ) :
    P.IsEquilibrium x₀ u₀ = (P.vf x₀ u₀ = 0) := by rfl

/-- Characterization of `Dynamics.SisoPlant.IsEquilibrium`. -/
@[simp, grind =]
theorem isEquilibrium_iff {P : SisoPlant n} {x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : ℝ} :
    P.IsEquilibrium x₀ u₀ ↔ P.vf x₀ u₀ = 0 := by rfl

/-- A map `S : ℝ → EuclideanSpace ℝ (Fin n)` is a steady-state map of `P` on `U : Set ℝ` if
`P.vf (S u) u = 0` for all `u ∈ U`. -/
def IsSteadyStateMapOn (P : SisoPlant n) (S : ℝ → EuclideanSpace ℝ (Fin n))
    (U : Set ℝ) : Prop :=
  ∀ u ∈ U, P.vf (S u) u = 0

/-- Definitional unfolding of `Dynamics.SisoPlant.IsSteadyStateMapOn`. -/
theorem isSteadyStateMapOn_def (P : SisoPlant n) (S : ℝ → EuclideanSpace ℝ (Fin n))
    (U : Set ℝ) :
    P.IsSteadyStateMapOn S U = ∀ u ∈ U, P.vf (S u) u = 0 := by rfl

/-- Characterization of `Dynamics.SisoPlant.IsSteadyStateMapOn`. -/
@[simp, grind =]
theorem isSteadyStateMapOn_iff {P : SisoPlant n} {S : ℝ → EuclideanSpace ℝ (Fin n)}
    {U : Set ℝ} :
    P.IsSteadyStateMapOn S U ↔ ∀ u ∈ U, P.vf (S u) u = 0 := by rfl

/-- Pointwise equilibrium membership from a steady-state map. -/
theorem IsSteadyStateMapOn.isEquilibrium {P : SisoPlant n} {S : ℝ → EuclideanSpace ℝ (Fin n)}
    {U : Set ℝ} (hS : P.IsSteadyStateMapOn S U) {u : ℝ} (hu : u ∈ U) :
    P.IsEquilibrium (S u) u :=
  hS u hu

/-- The characteristic steady-state input-output transfer function `u ↦ P.out (S u)`. -/
def transferFun (P : SisoPlant n) (S : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ) : ℝ :=
  P.out (S u)

/-- Definitional unfolding of `Dynamics.SisoPlant.transferFun`. -/
theorem transferFun_def (P : SisoPlant n) (S : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    P.transferFun S u = P.out (S u) := by rfl

/-- Pointwise evaluation of `Dynamics.SisoPlant.transferFun`. -/
@[simp, grind =]
theorem transferFun_apply (P : SisoPlant n) (S : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    P.transferFun S u = P.out (S u) := by rfl

/-- Total Fréchet derivative of `Function.uncurry P.vf` at `(x₀, u₀)` expressed in terms of the
partial state Jacobian `A` and input sensitivity vector `b`. -/
theorem hasFDerivAt_vf (P : SisoPlant n) {x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n)}
    (hA : HasFDerivAt (fun x ↦ P.vf x u₀) A x₀)
    (hb : HasDerivAt (fun u ↦ P.vf x₀ u) b u₀) :
    HasFDerivAt (Function.uncurry P.vf)
      (A.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) +
        (ContinuousLinearMap.toSpanSingleton ℝ b).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
      (x₀, u₀) := by
  let E := EuclideanSpace ℝ (Fin n)
  let F : E × ℝ → E := Function.uncurry P.vf
  have hdiff : DifferentiableAt ℝ F (x₀, u₀) :=
    (P.contDiff_vf.differentiable one_ne_zero).differentiableAt
  let DF : E × ℝ →L[ℝ] E := fderiv ℝ F (x₀, u₀)
  have hDF : HasFDerivAt F DF (x₀, u₀) := hdiff.hasFDerivAt
  have hfst : DF.comp (ContinuousLinearMap.inl ℝ E ℝ) = A := by
    have h0 : HasFDerivAt (fun x : E ↦ (x, u₀)) (ContinuousLinearMap.inl ℝ E ℝ) x₀ := by
      have hadd : (fun x : E ↦ (x, u₀)) =
          fun x : E ↦ ContinuousLinearMap.inl ℝ E ℝ x + ((0 : E), u₀) := by
        ext x <;> simp
      rw [hadd]
      exact (ContinuousLinearMap.inl ℝ E ℝ).hasFDerivAt.add_const ((0 : E), u₀)
    have h1 : HasFDerivAt (Function.uncurry P.vf ∘ fun x : E ↦ (x, u₀))
        (DF.comp (ContinuousLinearMap.inl ℝ E ℝ)) x₀ :=
      HasFDerivAt.comp x₀ hDF h0
    have h1' : HasFDerivAt (fun x : E ↦ P.vf x u₀)
        (DF.comp (ContinuousLinearMap.inl ℝ E ℝ)) x₀ := h1
    exact h1'.unique hA
  have hsnd : DF ((0 : E), (1 : ℝ)) = b := by
    have h0 : HasDerivAt (fun u : ℝ ↦ (x₀, u)) ((0 : E), (1 : ℝ)) u₀ :=
      (hasDerivAt_const u₀ x₀).prodMk (hasDerivAt_id u₀)
    have h2 : HasDerivAt (Function.uncurry P.vf ∘ fun u : ℝ ↦ (x₀, u))
        (DF ((0 : E), (1 : ℝ))) u₀ :=
      HasFDerivAt.comp_hasDerivAt u₀ hDF h0
    have h2' : HasDerivAt (fun u : ℝ ↦ P.vf x₀ u) (DF ((0 : E), (1 : ℝ))) u₀ := h2
    exact h2'.unique hb
  have hDF_eq : DF =
      A.comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.toSpanSingleton ℝ b).comp (ContinuousLinearMap.snd ℝ E ℝ) := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    rcases p with ⟨v, s⟩
    have hsplit : (v, s) = ContinuousLinearMap.inl ℝ E ℝ v + s • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, ← ContinuousLinearMap.comp_apply, hfst, hsnd]
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  exact hDF_eq ▸ hDF

/-- Implicit derivative of a differentiable steady-state curve `S` of `P` at `u₀`:
`HasDerivAt S (- A.symm b) u₀`. -/
theorem hasDerivAt_steadyStateMap (P : SisoPlant n) {S : ℝ → EuclideanSpace ℝ (Fin n)} {u₀ : ℝ}
    {s' : EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n)}
    (hS_eq : ∀ᶠ u in 𝓝 u₀, P.vf (S u) u = 0)
    (hS_deriv : HasDerivAt S s' u₀)
    (hA : HasFDerivAt (fun x ↦ P.vf x u₀)
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (S u₀))
    (hb : HasDerivAt (fun u ↦ P.vf (S u₀) u) b u₀) :
    HasDerivAt S (- A.symm b) u₀ := by
  have htot := P.hasFDerivAt_vf hA hb
  have hpair : HasDerivAt (fun u : ℝ ↦ (S u, u)) (s', (1 : ℝ)) u₀ :=
    hS_deriv.prodMk (hasDerivAt_id u₀)
  let Aclm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := A
  have hcomp0 : HasDerivAt (Function.uncurry P.vf ∘ fun u : ℝ ↦ (S u, u))
      ((Aclm.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) +
        (ContinuousLinearMap.toSpanSingleton ℝ b).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) (s', (1 : ℝ))) u₀ :=
    HasFDerivAt.comp_hasDerivAt u₀ htot hpair
  have hcomp : HasDerivAt (fun u ↦ P.vf (S u) u) (A s' + b) u₀ := by
    refine hcomp0.congr_deriv ?_
    simp [Aclm, ContinuousLinearMap.toSpanSingleton_apply]
  have hzero : HasDerivAt (fun u ↦ P.vf (S u) u) 0 u₀ :=
    (hasDerivAt_const u₀ (0 : EuclideanSpace ℝ (Fin n))).congr_of_eventuallyEq hS_eq
  have hab : A s' + b = 0 := hcomp.unique hzero
  have hs' : s' = - A.symm b := by
    have hAs : A s' = -b := eq_neg_of_add_eq_zero_left hab
    calc s' = A.symm (A s') := (A.symm_apply_apply s').symm
      _ = A.symm (-b) := congrArg A.symm hAs
      _ = - A.symm b := map_neg A.symm b
  exact hs' ▸ hS_deriv

/-- **Derivative of the characteristic transfer function**: if `P.vf (S u) u = 0` near `u₀`,
`HasDerivAt S s' u₀`, and the partial derivatives at `(S u₀, u₀)` are `A` (invertible), `b`, and
`C`, then `HasDerivAt (P.transferFun S) (- C (A.symm b)) u₀`. -/
theorem hasDerivAt_transferFun (P : SisoPlant n) {S : ℝ → EuclideanSpace ℝ (Fin n)} {u₀ : ℝ}
    {s' : EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n)} {C : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hS_eq : ∀ᶠ u in 𝓝 u₀, P.vf (S u) u = 0)
    (hS_deriv : HasDerivAt S s' u₀)
    (hA : HasFDerivAt (fun x ↦ P.vf x u₀)
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (S u₀))
    (hb : HasDerivAt (fun u ↦ P.vf (S u₀) u) b u₀)
    (hC : HasFDerivAt P.out C (S u₀)) :
    HasDerivAt (P.transferFun S) (- C (A.symm b)) u₀ := by
  have hS := P.hasDerivAt_steadyStateMap hS_eq hS_deriv hA hb
  exact (hC.comp_hasDerivAt u₀ hS).congr_deriv (by simp)

/-- **Local exponential stability of a Hurwitz equilibrium** under constant nominal input `u₀`. -/
theorem exists_ball_localExpDecay_of_isHurwitzStable (P : SisoPlant n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {u₀ : ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (heq : P.IsEquilibrium x₀ u₀)
    (hA_deriv : HasFDerivAt (fun x ↦ P.vf x u₀) A x₀)
    (hA_hurwitz : A.IsHurwitzStable) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        P.IsTrajectoryOn (fun _ ↦ u₀) x (Set.Ici 0) →
        ‖x 0 - x₀‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ < r ∧
          ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := by
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr
      (isEquilibrium_iff.mp heq) hA_deriv hA_hurwitz
  exact ⟨δ, hδ, K, hK, α, hα, fun x hx hx0 t ht ↦ hdec x hx.continuousOn hx hx0 t ht⟩

end SisoPlant

/-! ### Pointed-Cone Ordering and Cone-Monotone SISO Plants -/

/-- Cone-induced order relation `x ≤_K y` defined by `y - x ∈ K` for a pointed cone `K`. -/
def ConeLE {E : Type*} [AddCommGroup E] [Module ℝ E] (K : PointedCone ℝ E) (x y : E) : Prop :=
  y - x ∈ K

/-- Definitional unfolding of `Dynamics.ConeLE`. -/
theorem coneLE_def {E : Type*} [AddCommGroup E] [Module ℝ E] (K : PointedCone ℝ E) (x y : E) :
    ConeLE K x y = (y - x ∈ K) := by rfl

/-- Characterization of `Dynamics.ConeLE`. -/
@[simp, grind =]
theorem coneLE_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {K : PointedCone ℝ E} {x y : E} :
    ConeLE K x y ↔ y - x ∈ K := by rfl

/-- Reflexivity of `Dynamics.ConeLE`. -/
theorem coneLE_refl {E : Type*} [AddCommGroup E] [Module ℝ E] (K : PointedCone ℝ E) (x : E) :
    ConeLE K x x := by
  simp [coneLE_iff]

/-- Reflexivity accessor for `Dynamics.ConeLE`. -/
theorem ConeLE.refl {E : Type*} [AddCommGroup E] [Module ℝ E] {K : PointedCone ℝ E} (x : E) :
    ConeLE K x x :=
  coneLE_refl K x

/-- Transitivity of `Dynamics.ConeLE`. -/
theorem ConeLE.trans {E : Type*} [AddCommGroup E] [Module ℝ E] {K : PointedCone ℝ E} {x y z : E}
    (hxy : ConeLE K x y) (hyz : ConeLE K y z) : ConeLE K x z := by
  simpa [coneLE_iff, sub_add_sub_cancel] using K.add_mem hyz hxy

/-- Antisymmetry of `Dynamics.ConeLE` when `K` is salient (`K ⊓ -K = ⊥`). -/
theorem ConeLE.antisymm {E : Type*} [AddCommGroup E] [Module ℝ E] {K : PointedCone ℝ E}
    (hsal : K ⊓ -K = ⊥) {x y : E} (hxy : ConeLE K x y) (hyx : ConeLE K y x) : x = y := by
  have hmem : y - x ∈ K ⊓ -K :=
    Submodule.mem_inf.mpr ⟨hxy, Submodule.mem_neg.mpr (by simpa using hyx)⟩
  rw [hsal, Submodule.mem_bot] at hmem
  exact (sub_eq_zero.mp hmem).symm

/-- Every pointed cone induces a preorder via `Dynamics.ConeLE`. -/
theorem coneLE_isPreorder {E : Type*} [AddCommGroup E] [Module ℝ E] (K : PointedCone ℝ E) :
    IsPreorder E (ConeLE K) where
  refl := coneLE_refl K
  trans _ _ _ := ConeLE.trans

/-- Every salient pointed cone (`K ⊓ -K = ⊥`) induces a partial order via `Dynamics.ConeLE`. -/
theorem coneLE_isPartialOrder {E : Type*} [AddCommGroup E] [Module ℝ E] {K : PointedCone ℝ E}
    (hsal : K ⊓ -K = ⊥) : IsPartialOrder E (ConeLE K) where
  refl := coneLE_refl K
  trans _ _ _ := ConeLE.trans
  antisymm _ _ := ConeLE.antisymm hsal

/-- Additivity of `Dynamics.ConeLE`. -/
theorem ConeLE.add {E : Type*} [AddCommGroup E] [Module ℝ E] {K : PointedCone ℝ E}
    {x₁ y₁ x₂ y₂ : E} (h₁ : ConeLE K x₁ y₁) (h₂ : ConeLE K x₂ y₂) :
    ConeLE K (x₁ + x₂) (y₁ + y₂) := by
  rw [coneLE_iff, add_sub_add_comm]
  exact K.add_mem h₁ h₂

/-- Nonnegative scalar homogeneity of `Dynamics.ConeLE`. -/
theorem ConeLE.smul {E : Type*} [AddCommGroup E] [Module ℝ E] {K : PointedCone ℝ E}
    {c : ℝ} (hc : 0 ≤ c) {x y : E} (h : ConeLE K x y) :
    ConeLE K (c • x) (c • y) := by
  rw [coneLE_iff, ← smul_sub]
  exact K.smul_mem hc h

/-- Characterization of `ConeLE K 0 x`. -/
theorem coneLE_zero_left {E : Type*} [AddCommGroup E] [Module ℝ E] (K : PointedCone ℝ E) (x : E) :
    ConeLE K 0 x ↔ x ∈ K := by
  simp [coneLE_iff]

/-- Characterization of `ConeLE (PointedCone.positive ℝ E) x y` on an ordered module. -/
theorem coneLE_positive_iff {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] {x y : E} :
    ConeLE (PointedCone.positive ℝ E) x y ↔ x ≤ y := by
  simp [coneLE_iff, sub_nonneg]

/-- Standard nonnegative orthant cone on `EuclideanSpace ℝ (Fin n)`. -/
def nonnegOrthantCone (n : ℕ) : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) :=
  PointedCone.comap (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
    (PointedCone.positive ℝ (Fin n → ℝ))

/-- Membership characterization for `Dynamics.nonnegOrthantCone`. -/
@[simp, grind =]
theorem mem_nonnegOrthantCone_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegOrthantCone n ↔ ∀ i : Fin n, 0 ≤ x i := by
  change (∀ i : Fin n, 0 ≤ x i) ↔ ∀ i : Fin n, 0 ≤ x i
  rfl

/-- Coordinatewise characterization of `ConeLE (nonnegOrthantCone n)`. -/
theorem coneLE_nonnegOrthantCone_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} :
    ConeLE (nonnegOrthantCone n) x y ↔ ∀ i : Fin n, x i ≤ y i := by
  simp [coneLE_iff, mem_nonnegOrthantCone_iff, sub_nonneg]

/-- `Dynamics.nonnegOrthantCone n` is salient (`K ⊓ -K = ⊥`). -/
theorem nonnegOrthantCone_inf_neg (n : ℕ) :
    nonnegOrthantCone n ⊓ -(nonnegOrthantCone n) = ⊥ := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_neg, mem_nonnegOrthantCone_iff, PiLp.neg_apply,
    neg_nonneg, Submodule.mem_bot]
  constructor
  · rintro ⟨h1, h2⟩; ext i; exact le_antisymm (h2 i) (h1 i)
  · rintro rfl; simp

/-- `Dynamics.nonnegOrthantCone n` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_nonnegOrthantCone (n : ℕ) :
    IsClosed (nonnegOrthantCone n : Set (EuclideanSpace ℝ (Fin n))) := by
  have heq : (nonnegOrthantCone n : Set (EuclideanSpace ℝ (Fin n))) =
      ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x i} := by
    ext x; simp [mem_nonnegOrthantCone_iff]
  rw [heq]
  have hpi : ∀ i : Fin n, Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
    fun i ↦ PiLp.continuous_apply (p := 2) (β := fun _ : Fin n ↦ ℝ) i
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (hpi i)

namespace SisoPlant

variable {n : ℕ}

/-- Pointed-cone monotonicity of a SISO plant `P` on `(DX, DU)` with respect to state cone `KX`,
input cone `KU`, and output cone `KY`. -/
def IsMonotoneOn (P : SisoPlant n) (KX : PointedCone ℝ (EuclideanSpace ℝ (Fin n)))
    (KU KY : PointedCone ℝ ℝ) (DX : Set (EuclideanSpace ℝ (Fin n))) (DU : Set ℝ) : Prop :=
  (∀ (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)) (u₁ u₂ : ℝ → ℝ),
    P.IsTrajectoryOn u₁ x₁ (Set.Ici 0) →
    P.IsTrajectoryOn u₂ x₂ (Set.Ici 0) →
    (∀ t ≥ (0 : ℝ), x₁ t ∈ DX ∧ x₂ t ∈ DX ∧ u₁ t ∈ DU ∧ u₂ t ∈ DU) →
    ConeLE KX (x₁ 0) (x₂ 0) →
    (∀ t ≥ (0 : ℝ), ConeLE KU (u₁ t) (u₂ t)) →
    ∀ t ≥ (0 : ℝ), ConeLE KX (x₁ t) (x₂ t)) ∧
  (∀ x₁ ∈ DX, ∀ x₂ ∈ DX, ConeLE KX x₁ x₂ → ConeLE KY (P.out x₁) (P.out x₂))

/-- Definitional unfolding of `Dynamics.SisoPlant.IsMonotoneOn`. -/
theorem isMonotoneOn_def (P : SisoPlant n) (KX : PointedCone ℝ (EuclideanSpace ℝ (Fin n)))
    (KU KY : PointedCone ℝ ℝ) (DX : Set (EuclideanSpace ℝ (Fin n))) (DU : Set ℝ) :
    P.IsMonotoneOn KX KU KY DX DU =
      ((∀ (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)) (u₁ u₂ : ℝ → ℝ),
        P.IsTrajectoryOn u₁ x₁ (Set.Ici 0) →
        P.IsTrajectoryOn u₂ x₂ (Set.Ici 0) →
        (∀ t ≥ (0 : ℝ), x₁ t ∈ DX ∧ x₂ t ∈ DX ∧ u₁ t ∈ DU ∧ u₂ t ∈ DU) →
        ConeLE KX (x₁ 0) (x₂ 0) →
        (∀ t ≥ (0 : ℝ), ConeLE KU (u₁ t) (u₂ t)) →
        ∀ t ≥ (0 : ℝ), ConeLE KX (x₁ t) (x₂ t)) ∧
      (∀ x₁ ∈ DX, ∀ x₂ ∈ DX, ConeLE KX x₁ x₂ → ConeLE KY (P.out x₁) (P.out x₂))) := by rfl

/-- Characterization of `Dynamics.SisoPlant.IsMonotoneOn`. -/
@[simp, grind =]
theorem isMonotoneOn_iff {P : SisoPlant n} {KX : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    {KU KY : PointedCone ℝ ℝ} {DX : Set (EuclideanSpace ℝ (Fin n))} {DU : Set ℝ} :
    P.IsMonotoneOn KX KU KY DX DU ↔
      (∀ (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)) (u₁ u₂ : ℝ → ℝ),
        P.IsTrajectoryOn u₁ x₁ (Set.Ici 0) →
        P.IsTrajectoryOn u₂ x₂ (Set.Ici 0) →
        (∀ t ≥ (0 : ℝ), x₁ t ∈ DX ∧ x₂ t ∈ DX ∧ u₁ t ∈ DU ∧ u₂ t ∈ DU) →
        ConeLE KX (x₁ 0) (x₂ 0) →
        (∀ t ≥ (0 : ℝ), ConeLE KU (u₁ t) (u₂ t)) →
        ∀ t ≥ (0 : ℝ), ConeLE KX (x₁ t) (x₂ t)) ∧
      (∀ x₁ ∈ DX, ∀ x₂ ∈ DX, ConeLE KX x₁ x₂ → ConeLE KY (P.out x₁) (P.out x₂)) := by rfl

/-- Trajectory comparison accessor for `Dynamics.SisoPlant.IsMonotoneOn`. -/
theorem IsMonotoneOn.state_mono {P : SisoPlant n} {KX : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    {KU KY : PointedCone ℝ ℝ} {DX : Set (EuclideanSpace ℝ (Fin n))} {DU : Set ℝ}
    (hP : P.IsMonotoneOn KX KU KY DX DU)
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} {u₁ u₂ : ℝ → ℝ}
    (hx₁ : P.IsTrajectoryOn u₁ x₁ (Set.Ici 0))
    (hx₂ : P.IsTrajectoryOn u₂ x₂ (Set.Ici 0))
    (hdom : ∀ t ≥ (0 : ℝ), x₁ t ∈ DX ∧ x₂ t ∈ DX ∧ u₁ t ∈ DU ∧ u₂ t ∈ DU)
    (h0 : ConeLE KX (x₁ 0) (x₂ 0))
    (hu : ∀ t ≥ (0 : ℝ), ConeLE KU (u₁ t) (u₂ t)) :
    ∀ t ≥ (0 : ℝ), ConeLE KX (x₁ t) (x₂ t) :=
  hP.1 x₁ x₂ u₁ u₂ hx₁ hx₂ hdom h0 hu

/-- Output comparison accessor for `Dynamics.SisoPlant.IsMonotoneOn`. -/
theorem IsMonotoneOn.out_mono {P : SisoPlant n} {KX : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    {KU KY : PointedCone ℝ ℝ} {DX : Set (EuclideanSpace ℝ (Fin n))} {DU : Set ℝ}
    (hP : P.IsMonotoneOn KX KU KY DX DU)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ DX) (hx₂ : x₂ ∈ DX)
    (hle : ConeLE KX x₁ x₂) :
    ConeLE KY (P.out x₁) (P.out x₂) :=
  hP.2 x₁ hx₁ x₂ hx₂ hle

/-- Restricting the state and input domains preserves `Dynamics.SisoPlant.IsMonotoneOn`. -/
theorem IsMonotoneOn.mono_domain {P : SisoPlant n} {KX : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    {KU KY : PointedCone ℝ ℝ} {DX DX' : Set (EuclideanSpace ℝ (Fin n))} {DU DU' : Set ℝ}
    (hP : P.IsMonotoneOn KX KU KY DX DU) (hDX : DX' ⊆ DX) (hDU : DU' ⊆ DU) :
    P.IsMonotoneOn KX KU KY DX' DU' :=
  ⟨fun x₁ x₂ u₁ u₂ hx₁ hx₂ hdom h0 hu ↦ hP.1 x₁ x₂ u₁ u₂ hx₁ hx₂
    (fun t ht ↦ ⟨hDX (hdom t ht).1, hDX (hdom t ht).2.1,
      hDU (hdom t ht).2.2.1, hDU (hdom t ht).2.2.2⟩) h0 hu,
   fun x₁ hx₁ x₂ hx₂ hle ↦ hP.2 x₁ (hDX hx₁) x₂ (hDX hx₂) hle⟩

/-- Steady-state ordering from cone monotonicity: if `KX` is closed, `(x₁, u₁)` is an
equilibrium in `DX × DU` with `u₁ ≤_{KU} u₂`, and the trajectory under constant input `u₂`
from `x₁` stays in `DX` and converges to `x₂ ∈ DX`, then `x₁ ≤_{KX} x₂` and
`P.out x₁ ≤_{KY} P.out x₂`. -/
theorem steadyState_coneLE_of_isMonotoneOn {P : SisoPlant n}
    {KX : PointedCone ℝ (EuclideanSpace ℝ (Fin n))}
    {KU KY : PointedCone ℝ ℝ} {DX : Set (EuclideanSpace ℝ (Fin n))} {DU : Set ℝ}
    (hP : P.IsMonotoneOn KX KU KY DX DU)
    (hKX : IsClosed (KX : Set (EuclideanSpace ℝ (Fin n))))
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {u₁ u₂ : ℝ}
    (hx₁_dom : x₁ ∈ DX) (hx₂_dom : x₂ ∈ DX) (hu₁_dom : u₁ ∈ DU) (hu₂_dom : u₂ ∈ DU)
    (heq₁ : P.IsEquilibrium x₁ u₁) (hu : ConeLE KU u₁ u₂)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_traj : P.IsTrajectoryOn (fun _ ↦ u₂) x (Set.Ici 0))
    (hx0 : x 0 = x₁) (hx_dom : ∀ t ≥ (0 : ℝ), x t ∈ DX)
    (hlim : Tendsto x atTop (𝓝 x₂)) :
    ConeLE KX x₁ x₂ ∧ ConeLE KY (P.out x₁) (P.out x₂) := by
  have hconst : P.IsTrajectoryOn (fun _ ↦ u₁) (fun _ ↦ x₁) (Set.Ici 0) := fun t _ ↦ by
    rw [isEquilibrium_iff] at heq₁
    simpa [heq₁] using (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) x₁)
  have hord : ∀ t ≥ (0 : ℝ), ConeLE KX x₁ (x t) :=
    hP.state_mono hconst hx_traj
      (fun t ht ↦ ⟨hx₁_dom, hx_dom t ht, hu₁_dom, hu₂_dom⟩)
      (by rw [hx0]; exact coneLE_refl KX x₁) (fun _ _ ↦ hu)
  have htend : Tendsto (fun t ↦ x t - x₁) atTop (𝓝 (x₂ - x₁)) :=
    hlim.sub tendsto_const_nhds
  have hmem : x₂ - x₁ ∈ KX :=
    hKX.mem_of_tendsto htend (eventually_atTop.mpr ⟨0, fun t ht ↦ hord t ht⟩)
  exact ⟨hmem, hP.out_mono hx₁_dom hx₂_dom hmem⟩

private lemma hasDerivAt_max_neg_zero_sq (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ max (-x) 0 ^ 2) (-2 * max (-r) 0) r := by
  let φ : ℝ → ℝ := fun x ↦ max (-x) 0 ^ 2
  have hle : HasDerivWithinAt φ (-2 * max (-r) 0) (Set.Iic 0) r := by
    rcases lt_or_ge r 0 with hr | hr
    · have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      refine (hd.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun x (hx : x ≤ 0) ↦ ?_) ?_).congr_deriv ?_
      · simp [φ, max_eq_left (neg_nonneg.mpr hx)]
      · simp [φ, max_eq_left (neg_nonneg.mpr hr.le)]
      · rw [max_eq_left (neg_nonneg.mpr hr.le)]; ring
    · obtain rfl | hr_pos := hr.eq_or_lt
      · refine ((hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt.congr
          (fun x (hx : x ≤ 0) ↦ ?_) (by simp [φ])).congr_deriv (by simp)
        simp [φ, max_eq_left (neg_nonneg.mpr hx)]
      · refine ((hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
          ((eventually_gt_nhds hr_pos).filter_mono nhdsWithin_le_nhds |>.mono fun x hx ↦ ?_)
          ?_).congr_deriv ?_
        · simp [φ, max_eq_right (neg_nonpos.mpr hx.le)]
        · simp [φ, max_eq_right (neg_nonpos.mpr hr_pos.le)]
        · rw [max_eq_right (neg_nonpos.mpr hr_pos.le)]; ring
  have hge : HasDerivWithinAt φ (-2 * max (-r) 0) (Set.Ici 0) r := by
    rcases lt_or_ge 0 r with hr | hr
    · refine ((hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
        ((eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds |>.mono fun x hx ↦ ?_)
        ?_).congr_deriv ?_
      · simp [φ, max_eq_right (neg_nonpos.mpr hx.le)]
      · simp [φ, max_eq_right (neg_nonpos.mpr hr.le)]
      · rw [max_eq_right (neg_nonpos.mpr hr.le)]; ring
    · obtain rfl | hr_neg := hr.eq_or_lt
      · refine ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
          (fun x (hx : 0 ≤ x) ↦ ?_) (by simp [φ])).congr_deriv (by simp)
        simp [φ, max_eq_right (neg_nonpos.mpr hx)]
      · have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
        refine (hd.hasDerivWithinAt.congr_of_eventuallyEq
          ((eventually_lt_nhds hr_neg).filter_mono nhdsWithin_le_nhds |>.mono fun x hx ↦ ?_)
          ?_).congr_deriv ?_
        · simp [φ, max_eq_left (neg_nonneg.mpr hx.le)]
        · simp [φ, max_eq_left (neg_nonneg.mpr hr_neg.le)]
        · rw [max_eq_left (neg_nonneg.mpr hr_neg.le)]; ring
  have hunion := hle.union hge
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion

private lemma nonneg_of_cooperative_deriv_bound_Icc {n : ℕ} {z z' : ℝ → EuclideanSpace ℝ (Fin n)}
    {T M : ℝ} (hM : 0 ≤ M)
    (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hz_deriv : ∀ t ∈ Set.Ico (0 : ℝ) T, HasDerivWithinAt z (z' t) (Set.Ici t) t)
    (hz0 : ∀ i : Fin n, 0 ≤ z 0 i)
    (hcoop : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ i : Fin n, z t i ≤ 0 →
      -(M * ∑ j : Fin n, max (-(z t j)) 0) ≤ z' t i) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i : Fin n, 0 ≤ z t i := by
  let Φ : ℝ → ℝ := fun t ↦ ∑ i : Fin n, max (-(z t i)) 0 ^ 2
  let Φ' : ℝ → ℝ := fun t ↦ ∑ i : Fin n, (-2 * max (-(z t i)) 0) * z' t i
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T) := by
    let term : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i y ↦ max (-(y i)) 0 ^ 2
    have hterm_cont : ∀ i : Fin n, Continuous (term i) := fun i ↦
      ((continuous_neg.comp (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n ↦ ℝ) i)).max
        continuous_const).pow 2
    have hψ : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ Finset.univ, term i y) := by
      have hind : ∀ s : Finset (Fin n), Continuous fun y ↦ ∑ i ∈ s, term i y := fun s ↦ by
        classical
        induction s using Finset.induction with
        | empty => simp [continuous_const]
        | @insert a s ha ih =>
          have hadd : (fun y ↦ ∑ i ∈ insert a s, term i y) = fun y ↦ term a y + ∑ i ∈ s, term i y :=
            funext fun y ↦ Finset.sum_insert ha
          rw [hadd]
          exact Continuous.add (hterm_cont a) ih
      exact hind Finset.univ
    exact hψ.comp_continuousOn hz_cont
  have hΦ_deriv : ∀ t ∈ Set.Ico (0 : ℝ) T, HasDerivWithinAt Φ (Φ' t) (Set.Ici t) t := by
    intro t ht
    have hsum : HasDerivWithinAt (fun y ↦ ∑ i : Fin n, max (-(z y i)) 0 ^ 2)
        (∑ i : Fin n, (-2 * max (-(z t i)) 0) * z' t i) (Set.Ici t) t :=
      HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ by
        have hcomp := (hasDerivAt_max_neg_zero_sq (z t i)).comp_hasDerivWithinAt t
          ((PiLp.proj (p := (2 : ENNReal)) (β := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
            |>.comp_hasDerivWithinAt t (hz_deriv t ht))
        exact hcomp
    exact hsum
  have hΦ0 : Φ 0 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [max_eq_right (neg_nonpos.mpr (hz0 i))]
  have hΦ_le : ∀ t ∈ Set.Ico (0 : ℝ) T, Φ' t ≤ (2 * (n : ℝ) * M) * Φ t := by
    intro t ht
    set S : ℝ := ∑ j : Fin n, max (-(z t j)) 0
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ le_max_right _ _
    have hterm : ∀ i : Fin n, (-2 * max (-(z t i)) 0) * z' t i ≤
        (2 * M * S) * max (-(z t i)) 0 := by
      intro i
      rcases le_or_gt (z t i) 0 with hzi | hzi
      · have h1 := hcoop t ht i hzi
        have h2 : 0 ≤ 2 * max (-(z t i)) 0 := by positivity
        nlinarith
      · rw [max_eq_right (neg_nonpos.mpr hzi.le)]; simp
    have hsum1 : Φ' t ≤ (2 * M) * S ^ 2 := by
      calc Φ' t ≤ ∑ i : Fin n, (2 * M * S) * max (-(z t i)) 0 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (2 * M * S) * S := by rw [← Finset.mul_sum]
        _ = (2 * M) * S ^ 2 := by ring
    have hS_sq : S ^ 2 ≤ (n : ℝ) * Φ t := by
      simpa [S, Φ, Finset.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n ↦ max (-(z t i)) 0)
    calc Φ' t ≤ (2 * M) * S ^ 2 := hsum1
      _ ≤ (2 * M) * ((n : ℝ) * Φ t) := mul_le_mul_of_nonneg_left hS_sq (by positivity)
      _ = (2 * (n : ℝ) * M) * Φ t := by ring
  intro t ht i
  have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -(2 * (n : ℝ) * M))
    hΦ_cont hΦ_deriv (fun s hs ↦ by simpa using hΦ_le s hs) ht
  rw [hΦ0, zero_mul] at hcomp
  have hi_sq : max (-(z t i)) 0 ^ 2 ≤ 0 :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (max (-(z t j)) 0)) (Finset.mem_univ i)).trans hcomp
  have hi_zero : max (-(z t i)) 0 = 0 := by nlinarith [sq_nonneg (max (-(z t i)) 0)]
  linarith [le_max_left (-(z t i)) 0]

private lemma euclideanSpace_sum_apply {n : ℕ} (s : Finset (Fin n))
    (f : Fin n → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k := by
  exact (congrFun (map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toAddMonoidHom f s) k).trans
    (Finset.sum_apply k s _)

private lemma coord_sub_eq_sum_erase {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (hvi : v i = 0) :
    v = ∑ j ∈ Finset.univ.erase i, (v j) • PiLp.single 2 j (1 : ℝ) := by
  ext k
  rw [euclideanSpace_sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hk : k = i
  · subst hk; simp [hvi]
  · simp [hk]

private lemma norm_euclideanSpace_le_sum_abs {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ∑ j : Fin n, |v j| := by
  have hsq : ∀ s : Finset (Fin n), ∑ j ∈ s, (v j) ^ 2 ≤ (∑ j ∈ s, |v j|) ^ 2 := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq, sq_abs]
      have hcross : 0 ≤ 2 * |v a| * ∑ j ∈ s, |v j| :=
        mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      linarith
  have hnorm_sq : ‖v‖ ^ 2 = ∑ j : Fin n, (v j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hsum_nn : 0 ≤ ∑ j : Fin n, |v j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact (sq_le_sq₀ (norm_nonneg v) hsum_nn).mp (hnorm_sq ▸ hsq Finset.univ)

private lemma cooperative_vf_sub_ge {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ContDiff ℝ 1 g) {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {M : ℝ} (hM : 0 ≤ M)
    (i : Fin n) (hzi : (x₂ - x₁) i ≤ 0)
    (hcoop : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin n, j ≠ i →
      0 ≤ (fderiv ℝ g ((1 - r) • x₁ + r • x₂) (PiLp.single 2 j (1 : ℝ))) i)
    (hnorm : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ g ((1 - r) • x₁ + r • x₂)‖ ≤ M) :
    -(M * ∑ j : Fin n, max (-((x₂ - x₁) j)) 0) ≤ (g x₂ - g x₁) i := by
  set z : EuclideanSpace ℝ (Fin n) := x₂ - x₁
  let zpos : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ max (z j) 0)
  let zneg : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ max (-(z j)) 0)
  have hz_split : z = zpos - zneg := by
    ext j; simp only [PiLp.sub_apply, zpos, zneg]
    rcases le_total (z j) 0 with hj | hj
    · rw [max_eq_right hj, max_eq_left (neg_nonneg.mpr hj)]; ring
    · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj)]; ring
  have hzpos_sum : zpos = ∑ j ∈ Finset.univ.erase i, (zpos j) • PiLp.single 2 j (1 : ℝ) :=
    coord_sub_eq_sum_erase zpos i (max_eq_right hzi)
  have hzneg_norm : ‖zneg‖ ≤ ∑ j : Fin n, max (-(z j)) 0 := by
    refine (norm_euclideanSpace_le_sum_abs zneg).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact abs_of_nonneg (le_max_right _ _)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ (1 - r) • x₁ + r • x₂
  have hψ_deriv : ∀ r : ℝ, HasDerivAt (fun q ↦ g (γ q)) (fderiv ℝ g (γ r) z) r := fun r ↦ by
    have hγ : HasDerivAt γ z r := by
      have h1 : HasDerivAt (fun q : ℝ ↦ (1 - q) • x₁ + q • x₂) ((0 - 1 : ℝ) • x₁ + (1 : ℝ) • x₂)
          r :=
        (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).smul_const x₁).add
          ((hasDerivAt_id r).smul_const x₂)
      exact h1.congr_deriv (by simp [z, sub_eq_add_neg, add_comm])
    exact (hg.differentiable one_ne_zero (γ r)).hasFDerivAt.comp_hasDerivAt r hγ
  have hint_ψ : IntervalIntegrable (fun r ↦ fderiv ℝ g (γ r) z) volume 0 1 := by
    have hcont : Continuous (fun r ↦ fderiv ℝ g (γ r) z) :=
      (hg.continuous_fderiv one_ne_zero |>.comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).clm_apply continuous_const
    exact hcont.intervalIntegrable 0 1
  have hint_eq : g x₂ - g x₁ = ∫ r in (0 : ℝ)..1, fderiv ℝ g (γ r) z := by
    simpa [γ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hψ_deriv r) hint_ψ).symm
  rw [hint_eq]
  let π : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    PiLp.proj (p := (2 : ENNReal)) (β := fun _ : Fin n ↦ ℝ) i
  change -(M * ∑ j : Fin n, max (-(z j)) 0) ≤ π (∫ r in (0 : ℝ)..1, fderiv ℝ g (γ r) z)
  rw [← π.intervalIntegral_comp_comm hint_ψ]
  have hpt : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      -(M * ∑ j : Fin n, max (-(z j)) 0) ≤ π (fderiv ℝ g (γ r) z) := by
    intro r hr
    set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ g (γ r)
    have hL_pos : 0 ≤ (L zpos) i := by
      rw [hzpos_sum, map_sum, euclideanSpace_sum_apply]
      refine Finset.sum_nonneg fun j hj ↦ ?_
      rw [map_smul, PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (le_max_right _ _) (hcoop r hr j (Finset.ne_of_mem_erase hj))
    have hL_neg : (L zneg) i ≤ M * ∑ j : Fin n, max (-(z j)) 0 :=
      (le_abs_self _).trans ((PiLp.norm_apply_le (L zneg) i).trans
        ((L.le_opNorm zneg).trans (mul_le_mul (hnorm r hr) hzneg_norm (norm_nonneg _) hM)))
    have hpi : π (L z) = (L zpos) i - (L zneg) i := by
      change (L z) i = _
      rw [hz_split, map_sub, PiLp.sub_apply]
    rw [hpi]
    linarith
  have hcont_pi : Continuous (fun r ↦ π (fderiv ℝ g (γ r) z)) :=
    π.continuous.comp ((hg.continuous_fderiv one_ne_zero |>.comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))).clm_apply continuous_const)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (intervalIntegrable_const (μ := volume)) (hcont_pi.intervalIntegrable 0 1) hpt
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hmono

/-- **Kamke–Müller cooperative monotonicity theorem** for $C^1$ SISO plants on convex domains
`(DX, DU)` with respect to the nonnegative orthant cone `Dynamics.nonnegOrthantCone n`. -/
theorem isMonotoneOn_nonnegOrthant_of_cooperative (P : SisoPlant n)
    {DX : Set (EuclideanSpace ℝ (Fin n))} {DU : Set ℝ}
    (hDX : Convex ℝ DX) (hDU : Convex ℝ DU)
    (hcoop_x : ∀ x ∈ DX, ∀ u ∈ DU, ∀ i j : Fin n, j ≠ i →
      0 ≤ (fderiv ℝ (fun y ↦ P.vf y u) x (PiLp.single 2 j (1 : ℝ))) i)
    (hcoop_u : ∀ x ∈ DX, ∀ u ∈ DU, ∀ i : Fin n,
      0 ≤ (deriv (fun v ↦ P.vf x v) u) i)
    (hout : ∀ x₁ ∈ DX, ∀ x₂ ∈ DX,
      ConeLE (nonnegOrthantCone n) x₁ x₂ → P.out x₁ ≤ P.out x₂)
    (hbdd : ∀ K ⊆ DX, IsCompact K →
      BddAbove {‖fderiv ℝ (fun y ↦ P.vf y u) x‖ | (x ∈ K) (u ∈ DU)}) :
    P.IsMonotoneOn (nonnegOrthantCone n) (PointedCone.positive ℝ ℝ)
      (PointedCone.positive ℝ ℝ) DX DU := by
  refine ⟨fun x₁ x₂ u₁ u₂ hx₁ hx₂ hdom h0 hu t ht ↦ ?_,
    fun x₁ hx₁ x₂ hx₂ hle ↦ by simpa [coneLE_positive_iff] using hout x₁ hx₁ x₂ hx₂ hle⟩
  rw [coneLE_nonnegOrthantCone_iff]
  set T : ℝ := max t 0
  let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x₂ s - x₁ s
  let z' : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ P.vf (x₂ s) (u₂ s) - P.vf (x₁ s) (u₁ s)
  have hz_cont : ContinuousOn z (Set.Icc 0 T) :=
    (hx₂.continuousOn.sub hx₁.continuousOn).mono Set.Icc_subset_Ici_self
  have hz_deriv : ∀ s ∈ Set.Ico (0 : ℝ) T, HasDerivWithinAt z (z' s) (Set.Ici s) s :=
    fun s hs ↦ ((hx₂ s hs.1).sub (hx₁ s hs.1)).mono (Set.Ici_subset_Ici.mpr hs.1)
  have hz0 : ∀ i : Fin n, 0 ≤ z 0 i := fun i ↦ by
    have h0' := (coneLE_nonnegOrthantCone_iff.mp h0) i
    simp only [z, PiLp.sub_apply, sub_nonneg]; exact h0'
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    (fun p : ℝ × ℝ ↦ (1 - p.2) • x₁ p.1 + p.2 • x₂ p.1) '' (Set.Icc 0 T ×ˢ Set.Icc 0 1)
  have hK_sub : K ⊆ DX := by
    rintro y ⟨⟨s, r⟩, ⟨hs, hr⟩, rfl⟩
    exact hDX (hdom s hs.1).1 (hdom s hs.1).2.1 (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  have hK_comp : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
    have hf1 : ContinuousOn (fun p : ℝ × ℝ ↦ x₁ p.1) (Set.Icc 0 T ×ˢ Set.Icc 0 1) :=
      (hx₁.continuousOn.mono Set.Icc_subset_Ici_self).comp continuousOn_fst (fun _ hp ↦ hp.1)
    have hf2 : ContinuousOn (fun p : ℝ × ℝ ↦ x₂ p.1) (Set.Icc 0 T ×ˢ Set.Icc 0 1) :=
      (hx₂.continuousOn.mono Set.Icc_subset_Ici_self).comp continuousOn_fst (fun _ hp ↦ hp.1)
    exact ((continuousOn_const.sub continuousOn_snd).smul hf1).add (continuousOn_snd.smul hf2)
  obtain ⟨M₀, hM₀⟩ := hbdd K hK_sub hK_comp
  set M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hcoop_bound : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ i : Fin n, z s i ≤ 0 →
      -(M * ∑ j : Fin n, max (-(z s j)) 0) ≤ z' s i := by
    intro s hs i hzi
    obtain ⟨hx₁s, hx₂s, hu₁s, hu₂s⟩ := hdom s hs.1
    have hus : u₁ s ≤ u₂ s := by have h := hu s hs.1; rwa [coneLE_positive_iff] at h
    have hstep_u : (P.vf (x₂ s) (u₁ s)) i ≤ (P.vf (x₂ s) (u₂ s)) i := by
      let φ : ℝ → ℝ := fun r ↦ (P.vf (x₂ s) ((1 - r) * u₁ s + r * u₂ s)) i
      have hφ_diff : Differentiable ℝ (fun v : ℝ ↦ P.vf (x₂ s) v) :=
        (P.contDiff_vf.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
      have hφ_deriv : ∀ r : ℝ, HasDerivAt φ ((u₂ s - u₁ s) *
          (deriv (fun v ↦ P.vf (x₂ s) v) ((1 - r) * u₁ s + r * u₂ s)) i) r := fun r ↦ by
        let q : ℝ → ℝ := fun t ↦ (1 - t) * u₁ s + t * u₂ s
        have hlin : HasDerivAt q (u₂ s - u₁ s) r :=
          ((((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).mul_const (u₁ s)).add
            ((hasDerivAt_id r).mul_const (u₂ s))).congr_deriv (by ring)
        let π₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
          PiLp.proj (p := (2 : ENNReal)) (β := fun _ : Fin n ↦ ℝ) i
        let g₁ : ℝ → EuclideanSpace ℝ (Fin n) := fun v ↦ P.vf (x₂ s) v
        have hg₁ : HasDerivAt (g₁ ∘ q) ((u₂ s - u₁ s) • deriv g₁ (q r)) r :=
          (hφ_diff (q r)).hasDerivAt.scomp r hlin
        have hcomp : HasDerivAt (fun t ↦ π₀ ((g₁ ∘ q) t))
            (π₀ ((u₂ s - u₁ s) • deriv g₁ (q r))) r :=
          π₀.hasFDerivAt.comp_hasDerivAt r hg₁
        have hcomp' : HasDerivAt φ ((u₂ s - u₁ s) * (deriv g₁ (q r)) i) r :=
          hcomp.congr_deriv (by rw [map_smul, smul_eq_mul]; rfl)
        exact hcomp'
      have hmono : MonotoneOn φ (Set.Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
          (fun r _ ↦ (hφ_deriv r).continuousAt.continuousWithinAt)
          (fun r _ ↦ (hφ_deriv r).differentiableAt.differentiableWithinAt) fun r hr ↦ ?_
        have hr' := interior_subset hr
        rw [(hφ_deriv r).deriv]
        exact mul_nonneg (sub_nonneg.mpr hus) (hcoop_u (x₂ s) hx₂s _
          (hDU hu₁s hu₂s (sub_nonneg.mpr hr'.2) hr'.1 (sub_add_cancel 1 r)) i)
      simpa [φ] using hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hstep_x : -(M * ∑ j : Fin n, max (-(z s j)) 0) ≤
        (P.vf (x₂ s) (u₁ s) - P.vf (x₁ s) (u₁ s)) i :=
      cooperative_vf_sub_ge (P.contDiff_vf.comp (contDiff_id.prodMk contDiff_const)) hM i hzi
        (fun r hr j hij ↦ hcoop_x ((1 - r) • x₁ s + r • x₂ s)
          (hK_sub ⟨(s, r), ⟨⟨hs.1, hs.2.le⟩, hr⟩, rfl⟩) (u₁ s) hu₁s i j hij)
        (fun r hr ↦ le_trans (hM₀ ⟨(1 - r) • x₁ s + r • x₂ s,
          ⟨(s, r), ⟨⟨hs.1, hs.2.le⟩, hr⟩, rfl⟩, u₁ s, hu₁s, rfl⟩) (le_max_left M₀ 0))
    simp only [z', PiLp.sub_apply]
    linarith [show (P.vf (x₂ s) (u₁ s) - P.vf (x₁ s) (u₁ s)) i =
      (P.vf (x₂ s) (u₁ s)) i - (P.vf (x₁ s) (u₁ s)) i from rfl]
  intro i
  exact sub_nonneg.mp (nonneg_of_cooperative_deriv_bound_Icc hM hz_cont hz_deriv hz0
    hcoop_bound t ⟨ht, le_max_left t 0⟩ i)

/-- **Cone similarity transfer**: if `e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)`
and `eOut : ℝ ≃L[ℝ] ℝ` transport `(KX, KY)` to `(nonnegOrthantCone n, PointedCone.positive ℝ ℝ)`,
and the conjugated plant is monotone on `(nonnegOrthantCone n, KU, PointedCone.positive ℝ ℝ)` over
`(e '' DX, DU)`, then `P` is monotone on `(KX, KU, KY)` over `(DX, DU)`. -/
theorem isMonotoneOn_of_continuousLinearEquiv (P : SisoPlant n)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (eOut : ℝ ≃L[ℝ] ℝ)
    {KX : PointedCone ℝ (EuclideanSpace ℝ (Fin n))} {KU KY : PointedCone ℝ ℝ}
    {DX : Set (EuclideanSpace ℝ (Fin n))} {DU : Set ℝ}
    (hKX : ∀ x, x ∈ KX ↔ e x ∈ nonnegOrthantCone n)
    (hKY : ∀ y, y ∈ KY ↔ eOut y ∈ PointedCone.positive ℝ ℝ)
    (hconj :
      ({ vf := fun z u ↦ e (P.vf (e.symm z) u)
         out := fun z ↦ eOut (P.out (e.symm z))
         contDiff_vf :=
           e.contDiff.comp
             (P.contDiff_vf.comp ((e.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd))
         contDiff_out := eOut.contDiff.comp (P.contDiff_out.comp e.symm.contDiff) } :
        SisoPlant n).IsMonotoneOn
        (nonnegOrthantCone n) KU (PointedCone.positive ℝ ℝ) (e '' DX) DU) :
    P.IsMonotoneOn KX KU KY DX DU := by
  let Q : SisoPlant n :=
    { vf := fun z u ↦ e (P.vf (e.symm z) u)
      out := fun z ↦ eOut (P.out (e.symm z))
      contDiff_vf :=
        e.contDiff.comp
          (P.contDiff_vf.comp ((e.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd))
      contDiff_out := eOut.contDiff.comp (P.contDiff_out.comp e.symm.contDiff) }
  refine ⟨fun x₁ x₂ u₁ u₂ hx₁ hx₂ hdom h0 hu t ht ↦ ?_, fun x₁ hx₁ x₂ hx₂ hle ↦ ?_⟩
  · have htraj : ∀ (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → ℝ),
        P.IsTrajectoryOn u x (Set.Ici 0) → Q.IsTrajectoryOn u (fun s ↦ e (x s)) (Set.Ici 0) :=
      fun x u hx s hs ↦ by
        have hcomp : HasDerivWithinAt ((e : EuclideanSpace ℝ (Fin n) →L[ℝ]
              EuclideanSpace ℝ (Fin n)) ∘ x)
            (e (P.vf (x s) (u s))) (Set.Ici 0) s :=
          HasFDerivAt.comp_hasDerivWithinAt s
            (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt (hx s hs)
        have hcomp' : HasDerivWithinAt (fun r ↦ e (x r))
            (Q.vf (e (x s)) (u s)) (Set.Ici 0) s := by
          simpa only [Q, Function.comp_def, ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.symm_apply_apply] using hcomp
        exact hcomp'
    have hq := hconj.state_mono (htraj x₁ u₁ hx₁) (htraj x₂ u₂ hx₂)
      (fun s hs ↦ ⟨Set.mem_image_of_mem e (hdom s hs).1,
        Set.mem_image_of_mem e (hdom s hs).2.1, (hdom s hs).2.2.1, (hdom s hs).2.2.2⟩)
      ((hKX (x₂ 0 - x₁ 0)).mp h0 |> fun h ↦ by simpa [map_sub] using h) hu t ht
    rw [coneLE_iff, hKX, map_sub]
    exact hq
  · have hq := hconj.out_mono (Set.mem_image_of_mem e hx₁) (Set.mem_image_of_mem e hx₂)
      ((hKX (x₂ - x₁)).mp hle |> fun h ↦ by simpa [map_sub] using h)
    rw [coneLE_iff, hKY, map_sub]
    simpa [Q] using hq

/-- Unconditional pointed-cone monotonicity for cooperative affine SISO plants
`vf x u = A x + u • b + c₀`, `out x = C x + d₀` on `Set.univ × Set.univ`. -/
theorem isMonotoneOn_affine (P : SisoPlant n)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (b c₀ : EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (d₀ : ℝ)
    (hvf : ∀ x u, P.vf x u = A x + u • b + c₀)
    (hout_eq : ∀ x, P.out x = C x + d₀)
    (hA_metzler : ∀ i j : Fin n, j ≠ i → 0 ≤ (A (PiLp.single 2 j (1 : ℝ))) i)
    (hb_nonneg : ∀ i : Fin n, 0 ≤ b i)
    (hC_nonneg : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ nonnegOrthantCone n → 0 ≤ C x) :
    P.IsMonotoneOn (nonnegOrthantCone n) (PointedCone.positive ℝ ℝ)
      (PointedCone.positive ℝ ℝ) Set.univ Set.univ := by
  have hfx_deriv : ∀ x u, HasFDerivAt (fun y ↦ P.vf y u) A x := fun x u ↦ by
    have hf : (fun y ↦ P.vf y u) = fun y ↦ A y + (u • b + c₀) := by
      ext y; rw [hvf y u, add_assoc]
    rw [hf]; exact A.hasFDerivAt.add_const (u • b + c₀)
  refine P.isMonotoneOn_nonnegOrthant_of_cooperative convex_univ convex_univ ?_ ?_ ?_ ?_
  · intro x _ u _ i j hij; rw [(hfx_deriv x u).fderiv]; exact hA_metzler i j hij
  · intro x _ u _ i
    have hf : (fun v : ℝ ↦ P.vf x v) = fun v ↦ A x + c₀ + v • b := by
      ext v; simp only [hvf x v]; abel_nf
    have hd : HasDerivAt (fun v ↦ P.vf x v) b u := by
      rw [hf]
      have h0 : HasDerivAt (fun v : ℝ ↦ A x + c₀ + v • b) (0 + (1 : ℝ) • b) u :=
        (hasDerivAt_const u (A x + c₀)).add ((hasDerivAt_id u).smul_const b)
      exact h0.congr_deriv (by simp)
    rw [hd.deriv]; exact hb_nonneg i
  · intro x₁ _ x₂ _ hle
    rw [hout_eq x₁, hout_eq x₂]
    have hsub : 0 ≤ C (x₂ - x₁) := hC_nonneg (x₂ - x₁) hle
    rw [map_sub] at hsub; linarith
  · intro K _ _; refine ⟨‖A‖, ?_⟩; rintro _ ⟨x, _, u, _, rfl⟩; rw [(hfx_deriv x u).fderiv]

end SisoPlant

end Dynamics
