module

public import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
public import TauCeti.Analysis.Semigroups.ExponentialShift
public import TauCeti.Analysis.Semigroups.Identity

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/-!
# Infinite-Dimensional LTI Realizations, Lower LFTs, Exponential Stability, and Boundary Lifting

Functional-analytic infrastructure for infinite-dimensional LTI control realizations on
`LinearPMap` and `TauCeti.Semigroups.StronglyContinuousSemigroup`: bounded- and
unbounded-observation realizations, generalized four-block plants, lower LFTs with Woodbury
identities, Gang-of-Four sensitivities and modulus margin, controller Fréchet differentiation,
exponential stability of C₀-semigroups, and Salamon–Curtain–Zwart boundary control lifting.

## Main declarations

- `StateSpaceLTI`, `StateSpaceLTI.transferFun`, `StateSpaceLTI.freqResponse`,
  `StateSpaceLTI.transferFun_sub_transferFun`, `StateSpaceLTI.laplace_output_eq_transferFun`,
  `StateSpaceLTI.hasDerivAt_transferFun`, `UnboundedObsLTI`, `UnboundedObsLTI.transferFun`,
  `StateSpaceLTI.toUnboundedObsLTI`.
- `GeneralizedPlant`, `IsWellPosedLFT`, `lowerLFT`, `lowerLFTEquiv`, `lowerLFTMap`,
  `lowerLFT_elimination_iff`, `IsWellPosedLFT.pushThrough`, `sensitivityOp`, `inputSensitivityOp`,
  `complementarySensitivityOp`, `controlSensitivityOp`, `loadDisturbanceOp`,
  `inv_norm_sensitivityOp_le`, `lowerLFT_sub_lowerLFT`, `lowerLFTFDeriv`, `hasFDerivAt_lowerLFT`.
- `IsExpStable`, `IsExpStable.tendsto_norm_atTop`, `isExpStable_id_expShift`, `not_isExpStable_id`.
- `BoundaryLifting`, `BoundaryLifting.homOp`, `BoundaryLifting.hasDerivAt_sub_lift`,
  `BoundaryLifting.ellipticState`, `BoundaryLifting.transferFun`, `BoundaryLifting.ellipticBVP_iff`,
  `BoundaryLifting.hasDerivAt_ellipticState`, `BoundaryLifting.hasDerivAt_transferFun`,
  `BoundaryLifting.diff_ellipticBVP_of_eventually_sol`.
- `scalarLagLTI`, `shiftBoundaryLifting`.
-/

@[expose] public section

noncomputable section

open scoped Topology NNReal

namespace RobustControl

/-! ## Section 1: Infinite-Dimensional LTI Realizations -/

/-- Infinite-dimensional LTI realization `(A, B, C, D)` on `A : X →ₗ.[ℂ] X` with bounded
`B`, `C`, `D`. -/
@[ext]
structure StateSpaceLTI (X U Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup Y] [NormedSpace ℂ Y] where
  /-- Unbounded state operator `A` on `X`. -/
  A : X →ₗ.[ℂ] X
  /-- Bounded input operator `B : U →L[ℂ] X`. -/
  B : U →L[ℂ] X
  /-- Bounded observation operator `C : X →L[ℂ] Y`. -/
  C : X →L[ℂ] Y
  /-- Bounded feedthrough operator `D : U →L[ℂ] Y`. -/
  D : U →L[ℂ] Y

/-- Infinite-dimensional LTI realization `(A, B, C, D)` with unbounded observation `C : X →ₗ.[ℂ] Y`
satisfying `A.domain ≤ C.domain`. -/
@[ext]
structure UnboundedObsLTI (X U Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup Y] [NormedSpace ℂ Y] where
  /-- Unbounded state operator `A` on `X`. -/
  A : X →ₗ.[ℂ] X
  /-- Bounded input operator `B : U →L[ℂ] X`. -/
  B : U →L[ℂ] X
  /-- Unbounded observation operator `C : X →ₗ.[ℂ] Y`. -/
  C : X →ₗ.[ℂ] Y
  /-- Domain inclusion `D(A) ⊆ D(C)`. -/
  domain_le : A.domain ≤ C.domain
  /-- Bounded feedthrough operator `D : U →L[ℂ] Y`. -/
  D : U →L[ℂ] Y

section LTIRealization

variable {X U Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

namespace StateSpaceLTI

variable (G : StateSpaceLTI X U Y)

/-- Transfer function `G(s) = C (sI - A)⁻¹ B + D` (meaningful on `G.A.resolventSet`). -/
def transferFun (s : ℂ) : U →L[ℂ] Y := G.C.comp ((G.A.resolvent s).comp G.B) + G.D

theorem transferFun_def (s : ℂ) :
    G.transferFun s = G.C.comp ((G.A.resolvent s).comp G.B) + G.D := rfl

@[simp, grind =]
theorem transferFun_apply (s : ℂ) (u : U) :
    G.transferFun s u = G.C (G.A.resolvent s (G.B u)) + G.D u := rfl

/-- Imaginary-axis frequency response `G(iω)` for `ω : ℝ`. -/
def freqResponse (ω : ℝ) : U →L[ℂ] Y := G.transferFun (Complex.I * ω)

theorem freqResponse_def (ω : ℝ) : G.freqResponse ω = G.transferFun (Complex.I * ω) := rfl

@[simp, grind =]
theorem freqResponse_apply (ω : ℝ) (u : U) :
    G.freqResponse ω u = G.C (G.A.resolvent (Complex.I * ω) (G.B u)) + G.D u := rfl

/-- Resolvent-difference identity `G(s₁) - G(s₂) = (s₂ - s₁) • (C ∘ R(s₁) ∘ R(s₂) ∘ B)`. -/
theorem transferFun_sub_transferFun {s₁ s₂ : ℂ} (hs₁ : s₁ ∈ G.A.resolventSet)
    (hs₂ : s₂ ∈ G.A.resolventSet) :
    G.transferFun s₁ - G.transferFun s₂ =
      (s₂ - s₁) • (G.C.comp ((G.A.resolvent s₁).comp ((G.A.resolvent s₂).comp G.B))) := by
  ext u
  simp only [sub_apply, transferFun_apply, add_sub_add_right_eq_sub, smul_apply,
    ContinuousLinearMap.comp_apply]
  rw [← map_sub, LinearPMap.resolvent_sub_resolvent_apply hs₁ hs₂ (G.B u), map_smul]

/-- On `G.A.resolventSet`, `s • x - A x = B u` iff `x = R(s, A) (B u)`. -/
theorem laplace_state_eq_iff {s : ℂ} (hs : s ∈ G.A.resolventSet) (x : G.A.domain) (u : U) :
    s • (x : X) - G.A x = G.B u ↔ (x : X) = G.A.resolvent s (G.B u) := by
  refine ⟨fun h ↦ by rw [← h, LinearPMap.resolvent_smul_sub_apply hs x], fun h ↦ ?_⟩
  have hx : x = ⟨G.A.resolvent s (G.B u), LinearPMap.resolvent_mem_domain hs (G.B u)⟩ :=
    Subtype.ext h
  rw [hx]; exact LinearPMap.smul_sub_apply_resolvent hs (G.B u)

/-- Laplace-domain input–output theorem: if `s ∈ G.A.resolventSet`, `s • x - A x = B u`, and
`y = C x + D u`, then `y = G.transferFun s u`. -/
theorem laplace_output_eq_transferFun {s : ℂ} (hs : s ∈ G.A.resolventSet) {x : X}
    (hx : x ∈ G.A.domain) {u : U} {y : Y} (hstate : s • x - G.A ⟨x, hx⟩ = G.B u)
    (hout : y = G.C x + G.D u) : y = G.transferFun s u := by
  have hsol : x = G.A.resolvent s (G.B u) := (G.laplace_state_eq_iff hs ⟨x, hx⟩ u).mp hstate
  rw [hout, hsol, transferFun_apply]

end StateSpaceLTI

private theorem hasDerivAt_resolvent [HasSummableGeomSeries (X →L[ℂ] X)]
    {A : X →ₗ.[ℂ] X} {s₀ : ℂ} (hs₀ : s₀ ∈ A.resolventSet) :
    HasDerivAt A.resolvent (-(A.resolvent s₀ ∘L A.resolvent s₀)) s₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have htend : Filter.Tendsto (fun s : ℂ ↦ -(A.resolvent s ∘L A.resolvent s₀))
      (𝓝[≠] s₀) (𝓝 (-(A.resolvent s₀ ∘L A.resolvent s₀))) := by
    have hmul : ContinuousAt (fun s : ℂ ↦ -(A.resolvent s * A.resolvent s₀)) s₀ :=
      (((TauCeti.LinearPMap.analyticAt_resolvent hs₀).continuousAt).mul continuousAt_const).neg
    simpa only [ContinuousLinearMap.mul_def] using hmul.continuousWithinAt.tendsto
  refine htend.congr' ?_
  filter_upwards [nhdsWithin_le_nhds ((LinearPMap.isOpen_resolventSet A).mem_nhds hs₀),
    self_mem_nhdsWithin] with s hs hne
  rw [slope_def_module, LinearPMap.resolvent_sub_resolvent hs hs₀, ← neg_sub s s₀, neg_smul,
    smul_neg, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]

/-- Complex derivative `G'(s₀) = -C ∘ R(s₀) ∘ R(s₀) ∘ B` at `s₀ ∈ G.A.resolventSet`. -/
theorem StateSpaceLTI.hasDerivAt_transferFun [HasSummableGeomSeries (X →L[ℂ] X)]
    (G : StateSpaceLTI X U Y) {s₀ : ℂ} (hs₀ : s₀ ∈ G.A.resolventSet) :
    HasDerivAt G.transferFun
      (-(G.C.comp ((G.A.resolvent s₀).comp ((G.A.resolvent s₀).comp G.B)))) s₀ := by
  let L : (X →L[ℂ] X) →L[ℂ] (U →L[ℂ] Y) :=
    ((ContinuousLinearMap.compL ℂ U X Y).flip G.B).comp (ContinuousLinearMap.compL ℂ X X Y G.C)
  have hcomp : HasDerivAt (fun s ↦ L (G.A.resolvent s))
      (L (-(G.A.resolvent s₀ ∘L G.A.resolvent s₀))) s₀ :=
    L.hasFDerivAt.comp_hasDerivAt s₀ (hasDerivAt_resolvent hs₀)
  have hadd : HasDerivAt (fun s ↦ L (G.A.resolvent s) + G.D)
      (L (-(G.A.resolvent s₀ ∘L G.A.resolvent s₀))) s₀ := by
    simpa only [add_zero] using hcomp.fun_add (hasDerivAt_const s₀ G.D)
  exact (hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by ext u; simp [L]))
    |>.congr_deriv (by ext u; simp [L])

namespace UnboundedObsLTI

variable (G : UnboundedObsLTI X U Y)

/-- Linear transfer operator `G(s) = C (sI - A)⁻¹ B + D : U →ₗ[ℂ] Y` at `s ∈ G.A.resolventSet`. -/
def transferFun {s : ℂ} (hs : s ∈ G.A.resolventSet) : U →ₗ[ℂ] Y where
  toFun u :=
    G.C ⟨G.A.resolvent s (G.B u), G.domain_le (LinearPMap.resolvent_mem_domain hs (G.B u))⟩ + G.D u
  map_add' u₁ u₂ := by
    have hsub : (⟨G.A.resolvent s (G.B (u₁ + u₂)),
        G.domain_le (LinearPMap.resolvent_mem_domain hs (G.B (u₁ + u₂)))⟩ : G.C.domain) =
        ⟨G.A.resolvent s (G.B u₁), G.domain_le (LinearPMap.resolvent_mem_domain hs (G.B u₁))⟩ +
        ⟨G.A.resolvent s (G.B u₂), G.domain_le (LinearPMap.resolvent_mem_domain hs (G.B u₂))⟩ :=
      Subtype.ext (by simp [map_add])
    rw [hsub, G.C.map_add, map_add]; abel
  map_smul' c u := by
    have hsub : (⟨G.A.resolvent s (G.B (c • u)),
        G.domain_le (LinearPMap.resolvent_mem_domain hs (G.B (c • u)))⟩ : G.C.domain) =
        c • ⟨G.A.resolvent s (G.B u), G.domain_le (LinearPMap.resolvent_mem_domain hs (G.B u))⟩ :=
      Subtype.ext (by simp [map_smul])
    rw [hsub, G.C.map_smul, map_smul, RingHom.id_apply, smul_add]

@[simp, grind =]
theorem transferFun_apply {s : ℂ} (hs : s ∈ G.A.resolventSet) (u : U) :
    G.transferFun hs u =
      G.C ⟨G.A.resolvent s (G.B u), G.domain_le (LinearPMap.resolvent_mem_domain hs (G.B u))⟩ +
        G.D u := rfl

/-- Laplace-domain input–output theorem for an unbounded-observation LTI realization. -/
theorem laplace_output_eq_transferFun {s : ℂ} (hs : s ∈ G.A.resolventSet) {x : X}
    (hx : x ∈ G.A.domain) {u : U} {y : Y} (hstate : s • x - G.A ⟨x, hx⟩ = G.B u)
    (hout : y = G.C ⟨x, G.domain_le hx⟩ + G.D u) : y = G.transferFun hs u := by
  have hsol : x = G.A.resolvent s (G.B u) := by
    rw [← hstate, LinearPMap.resolvent_smul_sub_apply hs ⟨x, hx⟩]
  have hsub : (⟨x, G.domain_le hx⟩ : G.C.domain) =
      ⟨G.A.resolvent s (G.B u), G.domain_le (LinearPMap.resolvent_mem_domain hs (G.B u))⟩ :=
    Subtype.ext hsol
  rw [hout, hsub, transferFun_apply]

end UnboundedObsLTI

/-- Embed a bounded-observation `StateSpaceLTI` into `UnboundedObsLTI` with `C.domain = ⊤`. -/
def StateSpaceLTI.toUnboundedObsLTI (G : StateSpaceLTI X U Y) : UnboundedObsLTI X U Y :=
  ⟨G.A, G.B, G.C.toLinearMap.toPMap ⊤, le_top, G.D⟩

@[simp]
theorem StateSpaceLTI.toUnboundedObsLTI_transferFun_apply (G : StateSpaceLTI X U Y) {s : ℂ}
    (hs : s ∈ G.A.resolventSet) (u : U) :
    G.toUnboundedObsLTI.transferFun hs u = G.transferFun s u := rfl

/-- Converting `StateSpaceLTI` to `UnboundedObsLTI` preserves the transfer function. -/
theorem StateSpaceLTI.toUnboundedObsLTI_transferFun (G : StateSpaceLTI X U Y) {s : ℂ}
    (hs : s ∈ G.A.resolventSet) :
    G.toUnboundedObsLTI.transferFun hs = (G.transferFun s).toLinearMap := LinearMap.ext fun _ ↦ rfl

end LTIRealization

/-! ## Section 2: Generalized Four-Block Plant, Lower LFT, Gang-of-Four, and Fréchet Derivative -/

/-- Generalized four-block infinite-dimensional LTI plant with exogenous input `W`, control
input `U`, performance output `Z`, and measured output `Y`. -/
@[ext]
structure GeneralizedPlant (X W U Z Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedAddCommGroup Y] [NormedSpace ℂ Y] where
  /-- Unbounded state operator `A` on `X`. -/
  A : X →ₗ.[ℂ] X
  /-- Exogenous input operator `B₁ : W →L[ℂ] X`. -/
  B₁ : W →L[ℂ] X
  /-- Control input operator `B₂ : U →L[ℂ] X`. -/
  B₂ : U →L[ℂ] X
  /-- Performance observation operator `C₁ : X →L[ℂ] Z`. -/
  C₁ : X →L[ℂ] Z
  /-- Measurement observation operator `C₂ : X →L[ℂ] Y`. -/
  C₂ : X →L[ℂ] Y
  /-- Exogenous-to-performance feedthrough `D₁₁ : W →L[ℂ] Z`. -/
  D₁₁ : W →L[ℂ] Z
  /-- Control-to-performance feedthrough `D₁₂ : U →L[ℂ] Z`. -/
  D₁₂ : U →L[ℂ] Z
  /-- Exogenous-to-measurement feedthrough `D₂₁ : W →L[ℂ] Y`. -/
  D₂₁ : W →L[ℂ] Y
  /-- Control-to-measurement feedthrough `D₂₂ : U →L[ℂ] Y`. -/
  D₂₂ : U →L[ℂ] Y

namespace GeneralizedPlant

variable {X W U Z Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Exogenous-to-performance channel `P₁₁`. -/
def plantP11 (P : GeneralizedPlant X W U Z Y) : StateSpaceLTI X W Z := ⟨P.A, P.B₁, P.C₁, P.D₁₁⟩

/-- Control-to-performance channel `P₁₂`. -/
def plantP12 (P : GeneralizedPlant X W U Z Y) : StateSpaceLTI X U Z := ⟨P.A, P.B₂, P.C₁, P.D₁₂⟩

/-- Exogenous-to-measurement channel `P₂₁`. -/
def plantP21 (P : GeneralizedPlant X W U Z Y) : StateSpaceLTI X W Y := ⟨P.A, P.B₁, P.C₂, P.D₂₁⟩

/-- Control-to-measurement channel `P₂₂`. -/
def plantP22 (P : GeneralizedPlant X W U Z Y) : StateSpaceLTI X U Y := ⟨P.A, P.B₂, P.C₂, P.D₂₂⟩

/-- Laplace-domain four-block input–output equations for a generalized plant. -/
theorem laplace_outputs_eq (P : GeneralizedPlant X W U Z Y) {s : ℂ}
    (hs : s ∈ P.A.resolventSet) {x : X} (hx : x ∈ P.A.domain)
    {w : W} {u : U} {z : Z} {y : Y} (hstate : s • x - P.A ⟨x, hx⟩ = P.B₁ w + P.B₂ u)
    (hz : z = P.C₁ x + P.D₁₁ w + P.D₁₂ u) (hy : y = P.C₂ x + P.D₂₁ w + P.D₂₂ u) :
    z = P.plantP11.transferFun s w + P.plantP12.transferFun s u ∧
      y = P.plantP21.transferFun s w + P.plantP22.transferFun s u := by
  have hsol : x = P.A.resolvent s (P.B₁ w) + P.A.resolvent s (P.B₂ u) := by
    rw [← map_add, ← hstate, LinearPMap.resolvent_smul_sub_apply hs ⟨x, hx⟩]
  refine ⟨?_, ?_⟩
  · rw [hz, hsol, map_add]; simp only [StateSpaceLTI.transferFun_apply, plantP11, plantP12]; abel
  · rw [hy, hsol, map_add]; simp only [StateSpaceLTI.transferFun_apply, plantP21, plantP22]; abel

end GeneralizedPlant

section LowerLFTAndGangOfFour

open ContinuousLinearMap (compL flip mulLeftRight comp_apply comp_assoc id_comp comp_id id_apply
  one_def mul_def)

variable {𝕜 W U Z Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Well-posedness of the lower feedback loop `(P₂₂, K)`: `inv` is a two-sided inverse of
`I - P₂₂ ∘ K`. -/
def IsWellPosedLFT (P22 : U →L[𝕜] Y) (K : Y →L[𝕜] U) (inv : Y →L[𝕜] Y) : Prop :=
  inv.comp (ContinuousLinearMap.id 𝕜 Y - P22.comp K) = ContinuousLinearMap.id 𝕜 Y ∧
    (ContinuousLinearMap.id 𝕜 Y - P22.comp K).comp inv = ContinuousLinearMap.id 𝕜 Y

@[simp, grind =]
theorem isWellPosedLFT_iff (P22 : U →L[𝕜] Y) (K : Y →L[𝕜] U) (inv : Y →L[𝕜] Y) :
    IsWellPosedLFT P22 K inv ↔
      inv.comp (ContinuousLinearMap.id 𝕜 Y - P22.comp K) = ContinuousLinearMap.id 𝕜 Y ∧
      (ContinuousLinearMap.id 𝕜 Y - P22.comp K).comp inv = ContinuousLinearMap.id 𝕜 Y := Iff.rfl

namespace IsWellPosedLFT

variable {P22 : U →L[𝕜] Y} {K : Y →L[𝕜] U} {inv : Y →L[𝕜] Y}

/-- Uniqueness of the two-sided inverse in `IsWellPosedLFT`. -/
theorem unique {inv₁ inv₂ : Y →L[𝕜] Y} (h₁ : IsWellPosedLFT P22 K inv₁)
    (h₂ : IsWellPosedLFT P22 K inv₂) : inv₁ = inv₂ := by
  calc inv₁ = inv₁.comp ((ContinuousLinearMap.id 𝕜 Y - P22.comp K).comp inv₂) := by
        rw [h₂.2, comp_id]
    _ = inv₂ := by rw [← comp_assoc, h₁.1, id_comp]

/-- `IsWellPosedLFT P22 K inv` yields a unit in `Y →L[𝕜] Y`. -/
theorem isUnit (h : IsWellPosedLFT P22 K inv) : IsUnit (1 - P22.comp K) :=
  ⟨⟨1 - P22.comp K, inv, h.2, h.1⟩, rfl⟩

/-- When `IsWellPosedLFT P22 K inv`, `Ring.inverse (1 - P22.comp K) = inv`. -/
theorem ringInverse_eq (h : IsWellPosedLFT P22 K inv) : Ring.inverse (1 - P22.comp K) = inv :=
  Ring.inverse_unit ⟨1 - P22.comp K, inv, h.2, h.1⟩

/-- Canonical `ContinuousLinearEquiv` for `I - P₂₂ ∘ K` supplied by `IsWellPosedLFT`. -/
def toEquiv (h : IsWellPosedLFT P22 K inv) : Y ≃L[𝕜] Y :=
  ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.id 𝕜 Y - P22.comp K) inv
    (fun y ↦ by simpa using DFunLike.congr_fun h.1 y)
    (fun y ↦ by simpa using DFunLike.congr_fun h.2 y)

@[simp] theorem toEquiv_apply (h : IsWellPosedLFT P22 K inv) (y : Y) :
    h.toEquiv y = y - P22 (K y) := rfl

@[simp] theorem toEquiv_symm_apply (h : IsWellPosedLFT P22 K inv) (y : Y) :
    h.toEquiv.symm y = inv y := rfl

/-- Woodbury dual well-posedness: `inv` inverts `I - P₂₂ ∘ K` implies `I + K ∘ inv ∘ P₂₂` inverts
`I - K ∘ P₂₂`. -/
theorem inputLoop (h : IsWellPosedLFT P22 K inv) :
    IsWellPosedLFT K P22 (ContinuousLinearMap.id 𝕜 U + K.comp (inv.comp P22)) := by
  constructor <;> ext u
  · have hl := congrArg K (DFunLike.congr_fun h.1 (P22 u))
    simp only [comp_apply, add_apply, sub_apply, id_apply] at hl ⊢
    rw [map_sub P22, hl]; abel
  · have hr := congrArg K (DFunLike.congr_fun h.2 (P22 u))
    simp only [comp_apply, add_apply, sub_apply, id_apply, map_add, map_sub] at hr ⊢
    rw [hr]; abel

/-- Woodbury push-through identity: `K ∘ (I - P₂₂ ∘ K)⁻¹ = (I - K ∘ P₂₂)⁻¹ ∘ K`. -/
theorem pushThrough (h : IsWellPosedLFT P22 K inv) :
    K.comp inv = (ContinuousLinearMap.id 𝕜 U + K.comp (inv.comp P22)).comp K := by
  ext y
  have hl := congrArg K (DFunLike.congr_fun h.1 y)
  simp only [comp_apply, add_apply, sub_apply, id_apply, map_sub] at hl ⊢
  exact eq_add_of_sub_eq hl

end IsWellPosedLFT

section LowerLFTDefs

variable (P11 : W →L[𝕜] Z) (P12 : U →L[𝕜] Z) (P21 : W →L[𝕜] Y)

/-- Lower linear fractional transformation `ℱ_ℓ(P, K) = P₁₁ + P₁₂ ∘ K ∘ inv ∘ P₂₁`. -/
def lowerLFT (K : Y →L[𝕜] U) (inv : Y →L[𝕜] Y) : W →L[𝕜] Z :=
  P11 + P12.comp (K.comp (inv.comp P21))

theorem lowerLFT_def (K : Y →L[𝕜] U) (inv : Y →L[𝕜] Y) :
    lowerLFT P11 P12 P21 K inv = P11 + P12.comp (K.comp (inv.comp P21)) := rfl

@[simp, grind =]
theorem lowerLFT_apply (K : Y →L[𝕜] U) (inv : Y →L[𝕜] Y) (w : W) :
    lowerLFT P11 P12 P21 K inv w = P11 w + P12 (K (inv (P21 w))) := rfl

/-- Canonical `ContinuousLinearEquiv`-indexed lower LFT avoiding junk inverses. -/
def lowerLFTEquiv (K : Y →L[𝕜] U) (e : Y ≃L[𝕜] Y) : W →L[𝕜] Z :=
  P11 + P12.comp (K.comp ((e.symm : Y →L[𝕜] Y).comp P21))

theorem lowerLFTEquiv_def (K : Y →L[𝕜] U) (e : Y ≃L[𝕜] Y) :
    lowerLFTEquiv P11 P12 P21 K e = P11 + P12.comp (K.comp ((e.symm : Y →L[𝕜] Y).comp P21)) := rfl

@[simp, grind =]
theorem lowerLFTEquiv_apply (K : Y →L[𝕜] U) (e : Y ≃L[𝕜] Y) (w : W) :
    lowerLFTEquiv P11 P12 P21 K e w = P11 w + P12 (K (e.symm (P21 w))) := rfl

/-- `lowerLFTEquiv` on `h.toEquiv` agrees with `lowerLFT`. -/
theorem lowerLFTEquiv_toEquiv {P22 : U →L[𝕜] Y} {K : Y →L[𝕜] U} {inv : Y →L[𝕜] Y}
    (h : IsWellPosedLFT P22 K inv) :
    lowerLFTEquiv P11 P12 P21 K h.toEquiv = lowerLFT P11 P12 P21 K inv := by ext w; simp

/-- Lower LFT as a function of `K` via `Ring.inverse` (meaningful when `IsUnit (1 - P22 ∘ K)`). -/
def lowerLFTMap (P22 : U →L[𝕜] Y) (K : Y →L[𝕜] U) : W →L[𝕜] Z :=
  lowerLFT P11 P12 P21 K (Ring.inverse (1 - P22.comp K))

theorem lowerLFTMap_def (P22 : U →L[𝕜] Y) (K : Y →L[𝕜] U) :
    lowerLFTMap P11 P12 P21 P22 K = lowerLFT P11 P12 P21 K (Ring.inverse (1 - P22.comp K)) := rfl

/-- At a well-posed controller, `lowerLFTMap` agrees with `lowerLFT`. -/
theorem lowerLFTMap_eq_lowerLFT {P22 : U →L[𝕜] Y} {K : Y →L[𝕜] U} {inv : Y →L[𝕜] Y}
    (h : IsWellPosedLFT P22 K inv) :
    lowerLFTMap P11 P12 P21 P22 K = lowerLFT P11 P12 P21 K inv := by
  rw [lowerLFTMap_def, h.ringInverse_eq]

/-- Unique closed-loop elimination: `z = P₁₁ w + P₁₂ u`, `y = P₂₁ w + P₂₂ u`, `u = K y` has a
solution `(y, u)` iff `z = ℱ_ℓ(P, K) w`. -/
theorem lowerLFT_elimination_iff {P22 : U →L[𝕜] Y} {K : Y →L[𝕜] U} {inv : Y →L[𝕜] Y}
    (h : IsWellPosedLFT P22 K inv) (w : W) (z : Z) :
    (∃ y u, z = P11 w + P12 u ∧ y = P21 w + P22 u ∧ u = K y) ↔
      z = lowerLFT P11 P12 P21 K inv w := by
  constructor
  · rintro ⟨y, u, hz, hy, hu⟩
    have hl := DFunLike.congr_fun h.1 y
    simp only [comp_apply, sub_apply, id_apply] at hl
    rw [hz, hu, ← hl, ← hu, sub_eq_of_eq_add hy, lowerLFT_apply]
  · intro hz
    have hr := DFunLike.congr_fun h.2 (P21 w)
    simp only [comp_apply, sub_apply, id_apply] at hr
    exact ⟨inv (P21 w), K (inv (P21 w)), hz, eq_add_of_sub_eq hr, rfl⟩

end LowerLFTDefs

/-! ### Gang-of-Four Sensitivity Operators and Modulus Margin -/

/-- Output sensitivity operator `S = (I + G ∘ K)⁻¹`. -/
def sensitivityOp (G : U →L[𝕜] Y) (K : Y →L[𝕜] U) : Y →L[𝕜] Y := Ring.inverse (1 + G.comp K)

/-- Input sensitivity operator `Sᵢ = (I + K ∘ G)⁻¹`. -/
def inputSensitivityOp (G : U →L[𝕜] Y) (K : Y →L[𝕜] U) : U →L[𝕜] U := Ring.inverse (1 + K.comp G)

/-- Complementary sensitivity operator `T = G ∘ K ∘ S`. -/
def complementarySensitivityOp (G : U →L[𝕜] Y) (K : Y →L[𝕜] U) : Y →L[𝕜] Y :=
  (G.comp K).comp (sensitivityOp G K)

/-- Control sensitivity operator `K ∘ S`. -/
def controlSensitivityOp (G : U →L[𝕜] Y) (K : Y →L[𝕜] U) : Y →L[𝕜] U :=
  K.comp (sensitivityOp G K)

/-- Load disturbance sensitivity operator `G ∘ Sᵢ`. -/
def loadDisturbanceOp (G : U →L[𝕜] Y) (K : Y →L[𝕜] U) : U →L[𝕜] Y :=
  G.comp (inputSensitivityOp G K)

theorem sensitivityOp_def (G : U →L[𝕜] Y) (K : Y →L[𝕜] U) :
    sensitivityOp G K = Ring.inverse (1 + G.comp K) := rfl

theorem inputSensitivityOp_def (G : U →L[𝕜] Y) (K : Y →L[𝕜] U) :
    inputSensitivityOp G K = Ring.inverse (1 + K.comp G) := rfl

theorem complementarySensitivityOp_def (G : U →L[𝕜] Y) (K : Y →L[𝕜] U) :
    complementarySensitivityOp G K = (G.comp K).comp (sensitivityOp G K) := rfl

theorem controlSensitivityOp_def (G : U →L[𝕜] Y) (K : Y →L[𝕜] U) :
    controlSensitivityOp G K = K.comp (sensitivityOp G K) := rfl

theorem loadDisturbanceOp_def (G : U →L[𝕜] Y) (K : Y →L[𝕜] U) :
    loadDisturbanceOp G K = G.comp (inputSensitivityOp G K) := rfl

/-- Bridge between `IsWellPosedLFT (-G) K S` and `sensitivityOp G K`. -/
theorem sensitivityOp_eq_of_isWellPosed {G : U →L[𝕜] Y} {K : Y →L[𝕜] U} {S : Y →L[𝕜] Y}
    (h : IsWellPosedLFT (-G) K S) : sensitivityOp G K = S := by
  rw [sensitivityOp_def, show 1 + G.comp K = 1 - (-G).comp K by simp, h.ringInverse_eq]

private theorem isUnit_one_add_comp_mp {G : U →L[𝕜] Y} {K : Y →L[𝕜] U}
    (h : IsUnit (1 + G.comp K)) : IsUnit (1 + K.comp G) := by
  have hwp : IsWellPosedLFT (-G) K (Ring.inverse (1 + G.comp K)) :=
    ⟨by simpa [one_def, mul_def] using Ring.inverse_mul_cancel _ h,
     by simpa [one_def, mul_def] using Ring.mul_inverse_cancel _ h⟩
  simpa [sub_eq_add_neg] using hwp.inputLoop.isUnit

/-- Jacobson's unit equivalence: `I + G ∘ K` is a unit iff `I + K ∘ G` is a unit. -/
theorem isUnit_one_add_comp_iff (G : U →L[𝕜] Y) (K : Y →L[𝕜] U) :
    IsUnit (1 + G.comp K) ↔ IsUnit (1 + K.comp G) :=
  ⟨isUnit_one_add_comp_mp, isUnit_one_add_comp_mp⟩

/-- Fundamental sensitivity identity `S + T = I`. -/
theorem sensitivityOp_add_complementarySensitivityOp {G : U →L[𝕜] Y} {K : Y →L[𝕜] U}
    (h : IsUnit (1 + G.comp K)) :
    sensitivityOp G K + complementarySensitivityOp G K = ContinuousLinearMap.id 𝕜 Y := by
  have hmul := Ring.mul_inverse_cancel _ h; rw [add_mul, one_mul] at hmul
  simpa only [sensitivityOp_def, complementarySensitivityOp_def, mul_def, one_def] using hmul

/-- Gang-of-Four identity `G ∘ Sᵢ = S ∘ G`. -/
theorem comp_inputSensitivityOp_eq_sensitivityOp_comp {G : U →L[𝕜] Y} {K : Y →L[𝕜] U}
    (h : IsUnit (1 + G.comp K)) :
    G.comp (inputSensitivityOp G K) = (sensitivityOp G K).comp G := by
  have hS : (sensitivityOp G K).comp (1 + G.comp K) = ContinuousLinearMap.id 𝕜 Y := by
    simpa only [sensitivityOp_def, mul_def, one_def] using Ring.inverse_mul_cancel _ h
  have hSi : (1 + K.comp G).comp (inputSensitivityOp G K) = ContinuousLinearMap.id 𝕜 U := by
    simpa only [inputSensitivityOp_def, mul_def, one_def] using
      Ring.mul_inverse_cancel _ ((isUnit_one_add_comp_iff G K).mp h)
  have hinter : (1 + G.comp K).comp G = G.comp (1 + K.comp G) := by ext u; simp [one_def]
  calc G.comp (inputSensitivityOp G K)
      = ((sensitivityOp G K).comp (1 + G.comp K)).comp (G.comp (inputSensitivityOp G K)) := by
        rw [hS, id_comp]
    _ = (sensitivityOp G K).comp (G.comp ((1 + K.comp G).comp (inputSensitivityOp G K))) := by
        simp only [comp_assoc]; rw [← comp_assoc (1 + _), hinter, comp_assoc]
    _ = (sensitivityOp G K).comp G := by rw [hSi, comp_id]

/-- Gang-of-Four identity `K ∘ S = Sᵢ ∘ K`. -/
theorem comp_sensitivityOp_eq_inputSensitivityOp_comp {G : U →L[𝕜] Y} {K : Y →L[𝕜] U}
    (h : IsUnit (1 + G.comp K)) :
    K.comp (sensitivityOp G K) = (inputSensitivityOp G K).comp K :=
  comp_inputSensitivityOp_eq_sensitivityOp_comp (G := K) (K := G)
    ((isUnit_one_add_comp_iff G K).mp h)

/-- Division-free modulus-margin bound `1 ≤ ‖I + G ∘ K‖ * ‖S‖` on a nontrivial output space. -/
theorem one_le_norm_returnDiff_mul_norm_sensitivityOp [Nontrivial Y]
    {G : U →L[𝕜] Y} {K : Y →L[𝕜] U} (h : IsUnit (1 + G.comp K)) :
    1 ≤ ‖ContinuousLinearMap.id 𝕜 Y + G.comp K‖ * ‖sensitivityOp G K‖ := by
  have hmul : (ContinuousLinearMap.id 𝕜 Y + G.comp K).comp (sensitivityOp G K) =
      ContinuousLinearMap.id 𝕜 Y := by
    simpa only [sensitivityOp_def, mul_def, one_def] using Ring.mul_inverse_cancel _ h
  calc (1 : ℝ) = ‖ContinuousLinearMap.id 𝕜 Y‖ :=
        (ContinuousLinearMap.norm_id (𝕜 := 𝕜) (E := Y)).symm
    _ = ‖(ContinuousLinearMap.id 𝕜 Y + G.comp K).comp (sensitivityOp G K)‖ := by rw [hmul]
    _ ≤ ‖ContinuousLinearMap.id 𝕜 Y + G.comp K‖ * ‖sensitivityOp G K‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _

/-- Modulus-margin inequality `‖S‖⁻¹ ≤ ‖I + G ∘ K‖` on a nontrivial output space. -/
theorem inv_norm_sensitivityOp_le [Nontrivial Y]
    {G : U →L[𝕜] Y} {K : Y →L[𝕜] U} (h : IsUnit (1 + G.comp K)) :
    ‖sensitivityOp G K‖⁻¹ ≤ ‖ContinuousLinearMap.id 𝕜 Y + G.comp K‖ := by
  have h1 := one_le_norm_returnDiff_mul_norm_sensitivityOp h
  have hpos : 0 < ‖sensitivityOp G K‖ := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg _), mul_zero] at h1; linarith
  exact (inv_le_iff_one_le_mul₀ hpos).mpr h1

/-! ### Exact LFT Perturbation Identity and Fréchet Derivative -/

/-- Exact LFT perturbation identity:
`ℱ_ℓ(P, K₀ + δK) - ℱ_ℓ(P, K₀) = P₁₂ ∘ (I - (K₀ + δK) P₂₂)⁻¹ ∘ δK ∘ (I - P₂₂ K₀)⁻¹ ∘ P₂₁`. -/
theorem lowerLFT_sub_lowerLFT (P11 : W →L[𝕜] Z) (P12 : U →L[𝕜] Z) (P21 : W →L[𝕜] Y)
    {P22 : U →L[𝕜] Y} {K₀ δK : Y →L[𝕜] U} {inv₀ inv₁ : Y →L[𝕜] Y}
    (h₀ : IsWellPosedLFT P22 K₀ inv₀) (h₁ : IsWellPosedLFT P22 (K₀ + δK) inv₁) :
    lowerLFT P11 P12 P21 (K₀ + δK) inv₁ - lowerLFT P11 P12 P21 K₀ inv₀ =
      P12.comp ((ContinuousLinearMap.id 𝕜 U + (K₀ + δK).comp (inv₁.comp P22)).comp
        (δK.comp (inv₀.comp P21))) := by
  set Sᵢ₁ := ContinuousLinearMap.id 𝕜 U + (K₀ + δK).comp (inv₁.comp P22)
  have h1 : (K₀ + δK).comp inv₁ =
      Sᵢ₁.comp (((K₀ + δK).comp (ContinuousLinearMap.id 𝕜 Y - P22.comp K₀)).comp inv₀) := by
    rw [h₁.pushThrough, comp_assoc, h₀.2, comp_id]
  have h2 : K₀.comp inv₀ =
      Sᵢ₁.comp (((ContinuousLinearMap.id 𝕜 U - (K₀ + δK).comp P22).comp K₀).comp inv₀) := by
    rw [← comp_assoc, ← comp_assoc, h₁.inputLoop.1, id_comp]
  have hmid : (K₀ + δK).comp inv₁ - K₀.comp inv₀ = Sᵢ₁.comp (δK.comp inv₀) := by
    rw [h1, h2]; ext y
    simp only [sub_apply, comp_apply, add_apply, id_apply]
    rw [← map_sub Sᵢ₁]; congr 1; simp only [map_sub]; abel
  ext w
  have hm := DFunLike.congr_fun hmid (P21 w)
  simp only [sub_apply, lowerLFT_apply, add_sub_add_left_eq_sub, comp_apply] at hm ⊢
  rw [← map_sub P12, hm]

/-- Candidate Fréchet derivative of `K ↦ lowerLFTMap P11 P12 P21 P22 K` at `K₀`. -/
def lowerLFTFDeriv (P12 : U →L[𝕜] Z) (P21 : W →L[𝕜] Y) (P22 : U →L[𝕜] Y)
    (K₀ : Y →L[𝕜] U) (inv₀ : Y →L[𝕜] Y) : (Y →L[𝕜] U) →L[𝕜] (W →L[𝕜] Z) :=
  ((compL 𝕜 W Y Z).flip (inv₀.comp P21)).comp
    (compL 𝕜 Y U Z (P12.comp (ContinuousLinearMap.id 𝕜 U + K₀.comp (inv₀.comp P22))))

@[simp, grind =]
theorem lowerLFTFDeriv_apply (P12 : U →L[𝕜] Z) (P21 : W →L[𝕜] Y) (P22 : U →L[𝕜] Y)
    (K₀ : Y →L[𝕜] U) (inv₀ : Y →L[𝕜] Y) (δK : Y →L[𝕜] U) :
    lowerLFTFDeriv P12 P21 P22 K₀ inv₀ δK =
      P12.comp ((ContinuousLinearMap.id 𝕜 U + K₀.comp (inv₀.comp P22)).comp
        (δK.comp (inv₀.comp P21))) := by ext w; simp [lowerLFTFDeriv]

/-- Fréchet differentiability of `K ↦ ℱ_ℓ(P, K)` at any well-posed controller `K₀`. -/
theorem hasFDerivAt_lowerLFT [HasSummableGeomSeries (Y →L[𝕜] Y)]
    (P11 : W →L[𝕜] Z) (P12 : U →L[𝕜] Z) (P21 : W →L[𝕜] Y)
    {P22 : U →L[𝕜] Y} {K₀ : Y →L[𝕜] U} {inv₀ : Y →L[𝕜] Y}
    (h₀ : IsWellPosedLFT P22 K₀ inv₀) :
    HasFDerivAt (lowerLFTMap P11 P12 P21 P22) (lowerLFTFDeriv P12 P21 P22 K₀ inv₀) K₀ := by
  let u : (Y →L[𝕜] Y)ˣ := ⟨1 - P22.comp K₀, inv₀, h₀.2, h₀.1⟩
  have hu : (↑u⁻¹ : Y →L[𝕜] Y) = inv₀ := rfl
  have hret : HasFDerivAt (fun K : Y →L[𝕜] U ↦ (1 : Y →L[𝕜] Y) - P22.comp K)
      (-(compL 𝕜 Y U Y P22)) K₀ := by
    simpa only [zero_sub, ContinuousLinearMap.compL_apply] using
      (hasFDerivAt_const (1 : Y →L[𝕜] Y) K₀).fun_sub (compL 𝕜 Y U Y P22).hasFDerivAt
  have hinv : HasFDerivAt (fun K : Y →L[𝕜] U ↦ Ring.inverse ((1 : Y →L[𝕜] Y) - P22.comp K))
      ((-mulLeftRight 𝕜 (Y →L[𝕜] Y) ↑u⁻¹ ↑u⁻¹).comp (-(compL 𝕜 Y U Y P22))) K₀ := by
    simpa only [Function.comp_def] using (hasFDerivAt_ringInverse (𝕜 := 𝕜) u).comp K₀ hret
  let wrap : (Y →L[𝕜] U) →L[𝕜] (W →L[𝕜] Z) := ((compL 𝕜 W Y Z).flip P21).comp (compL 𝕜 Y U Z P12)
  have htot := (hasFDerivAt_const P11 K₀).fun_add
    (wrap.hasFDerivAt.comp K₀ ((hasFDerivAt_id K₀).clm_comp hinv))
  have hfun : (fun K : Y →L[𝕜] U ↦ P11 + wrap ((id K).comp (Ring.inverse (1 - P22.comp K)))) =
      lowerLFTMap P11 P12 P21 P22 := by
    funext K; ext w; simp [lowerLFTMap, lowerLFT, wrap]
  have hder : 0 + wrap.comp (((compL 𝕜 Y Y U) (id K₀)).comp
      ((-mulLeftRight 𝕜 (Y →L[𝕜] Y) ↑u⁻¹ ↑u⁻¹).comp (-(compL 𝕜 Y U Y P22))) +
      ((compL 𝕜 Y Y U).flip (Ring.inverse (1 - P22.comp K₀))).comp
        (ContinuousLinearMap.id 𝕜 (Y →L[𝕜] U))) = lowerLFTFDeriv P12 P21 P22 K₀ inv₀ := by
    ext δK w
    simp only [lowerLFTFDeriv_apply, add_apply, comp_apply, zero_add, wrap,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, id_apply, neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, mul_def, map_neg, neg_neg, map_add,
      h₀.ringInverse_eq, id_eq, hu]
    exact add_comm _ _
  simpa only [Function.comp_def, hfun, hder] using htot

end LowerLFTAndGangOfFour

/-! ## Section 3: Exponential Stability of Strongly Continuous Semigroups -/

section ExponentialStability

open TauCeti.Semigroups (StronglyContinuousSemigroup)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exponential stability of a C₀-semigroup `S`: `∃ ω < 0, ∃ M, S.HasGrowthBound ω M`. -/
def IsExpStable (S : StronglyContinuousSemigroup X) : Prop :=
  ∃ ω < 0, ∃ M : ℝ, S.HasGrowthBound ω M

@[simp, grind =]
theorem isExpStable_iff (S : StronglyContinuousSemigroup X) :
    IsExpStable S ↔ ∃ ω < 0, ∃ M : ℝ, S.HasGrowthBound ω M := Iff.rfl

/-- An exponentially stable semigroup satisfies `‖S.realOperator t‖ ≤ M * exp (ω * t)` for
`0 ≤ t`. -/
theorem IsExpStable.exists_norm_bound {S : StronglyContinuousSemigroup X} (h : IsExpStable S) :
    ∃ ω < 0, ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (ω * t) := by
  obtain ⟨ω, hω, M, hb⟩ := h; exact ⟨ω, hω, M, hb.one_le, fun t ht ↦ hb.bound t ht⟩

/-- Native `ℝ≥0` operator-norm decay bound for an exponentially stable semigroup. -/
theorem IsExpStable.exists_norm_bound_nnreal {S : StronglyContinuousSemigroup X}
    (h : IsExpStable S) :
    ∃ ω < 0, ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ≥0, ‖S t‖ ≤ M * Real.exp (ω * (t : ℝ)) := by
  obtain ⟨ω, hω, M, hM, hbound⟩ := h.exists_norm_bound
  exact ⟨ω, hω, M, hM, fun t ↦ by
    simpa only [StronglyContinuousSemigroup.realOperator_coe] using hbound t t.2⟩

/-- Real-time operator norm `‖S.realOperator t‖` tends to `0` as `t → +∞`. -/
theorem IsExpStable.tendsto_norm_realOperator_atTop {S : StronglyContinuousSemigroup X}
    (h : IsExpStable S) :
    Filter.Tendsto (fun t : ℝ ↦ ‖S.realOperator t‖) Filter.atTop (𝓝 0) := by
  obtain ⟨ω, hω, M, _, hbound⟩ := h.exists_norm_bound
  have hexp : Filter.Tendsto (fun t : ℝ ↦ M * Real.exp (ω * t)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg hω Filter.tendsto_id))
        |>.const_mul M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hbound t ht⟩)

/-- Operator norm `‖S t‖` of an exponentially stable semigroup tends to `0` as `t → +∞`. -/
theorem IsExpStable.tendsto_norm_atTop {S : StronglyContinuousSemigroup X} (h : IsExpStable S) :
    Filter.Tendsto (fun t : ℝ≥0 ↦ ‖S t‖) Filter.atTop (𝓝 0) := by
  have hcoe : Filter.Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr
      ⟨b.toNNReal, fun _ ht ↦ Real.toNNReal_le_iff_le_coe.mp ht⟩
  simpa only [Function.comp_def, StronglyContinuousSemigroup.realOperator_coe] using
    h.tendsto_norm_realOperator_atTop.comp hcoe

/-- Shifting a semigroup with growth bound `(ω, M)` by `lam > ω` yields exponential stability. -/
theorem isExpStable_expShift_of_lt {S : StronglyContinuousSemigroup X} {ω M lam : ℝ}
    (hb : S.HasGrowthBound ω M) (hlam : ω < lam) : IsExpStable (S.expShift lam) :=
  ⟨ω - lam, sub_neg.mpr hlam, M, hb.expShift⟩

/-- Positive exponential shift of the identity semigroup is exponentially stable. -/
theorem isExpStable_id_expShift {lam : ℝ} (hlam : 0 < lam) :
    IsExpStable ((StronglyContinuousSemigroup.id X).expShift lam) :=
  isExpStable_expShift_of_lt StronglyContinuousSemigroup.id_hasGrowthBound hlam

/-- On any nontrivial normed space, the identity semigroup is not exponentially stable. -/
theorem not_isExpStable_id [Nontrivial X] :
    ¬ IsExpStable (StronglyContinuousSemigroup.id X) := fun h ↦ by
  have ht1 : Filter.Tendsto (fun t : ℝ≥0 ↦ ‖StronglyContinuousSemigroup.id X t‖)
      Filter.atTop (𝓝 (1 : ℝ)) := by
    simpa only [StronglyContinuousSemigroup.id_apply, ContinuousLinearMap.norm_id] using
      tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique ht1 h.tendsto_norm_atTop)

end ExponentialStability

/-! ## Section 4: Salamon–Curtain–Zwart Boundary Control Lifting -/

/-- Salamon–Curtain–Zwart boundary control lifting: interior operator `𝒜 : X →ₗ.[ℂ] X`, boundary
trace `ℬ : D(𝒜) →ₗ[ℂ] U`, bounded lifting `B : U →L[ℂ] X` into `D(𝒜)` with `ℬ(Bu) = u`, and
bounded observation `C : X →L[ℂ] Y`. -/
@[ext]
structure BoundaryLifting (X U Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup Y] [NormedSpace ℂ Y] where
  /-- Unbounded interior operator `𝒜 : X →ₗ.[ℂ] X`. -/
  𝒜 : X →ₗ.[ℂ] X
  /-- Boundary trace linear map `ℬ : D(𝒜) →ₗ[ℂ] U`. -/
  ℬ : 𝒜.domain →ₗ[ℂ] U
  /-- Bounded boundary lifting operator `B : U →L[ℂ] X`. -/
  B : U →L[ℂ] X
  /-- Bounded observation operator `C : X →L[ℂ] Y`. -/
  C : X →L[ℂ] Y
  /-- Every lifted vector `B u` lies in the domain of `𝒜`. -/
  lift_mem_domain : ∀ u : U, B u ∈ 𝒜.domain
  /-- Right-inverse lifting identity `ℬ(B u) = u`. -/
  boundary_lift : ∀ u : U, ℬ ⟨B u, lift_mem_domain u⟩ = u

namespace BoundaryLifting

open LinearPMap (resolvent_mem_domain smul_sub_apply_resolvent resolvent_smul_sub_apply)

variable {X U Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (L : BoundaryLifting X U Y)

/-- Homogenized operator `A₀ = 𝒜|_{ker ℬ}`. -/
def homOp : X →ₗ.[ℂ] X := L.𝒜.domRestrict ((LinearMap.ker L.ℬ).map L.𝒜.domain.subtype)

theorem homOp_le : L.homOp ≤ L.𝒜 := LinearPMap.domRestrict_le

/-- Membership in `L.homOp.domain` characterizes `x ∈ D(𝒜)` with `ℬ x = 0`. -/
theorem mem_homOp_domain_iff {x : X} :
    x ∈ L.homOp.domain ↔ ∃ hx : x ∈ L.𝒜.domain, L.ℬ ⟨x, hx⟩ = 0 := by
  simp only [homOp, LinearPMap.domRestrict_domain, Submodule.mem_inf, Submodule.mem_map,
    LinearMap.mem_ker, Submodule.coe_subtype]
  exact ⟨fun ⟨⟨⟨_, hy⟩, hker, heq⟩, _⟩ ↦ heq ▸ ⟨hy, hker⟩,
    fun ⟨hx, hker⟩ ↦ ⟨⟨⟨x, hx⟩, hker, rfl⟩, hx⟩⟩

/-- Action of `A₀` agrees with `𝒜` on `D(A₀)`. -/
theorem homOp_apply (x : L.homOp.domain) : L.homOp x = L.𝒜 ⟨x.1, L.homOp_le.1 x.2⟩ :=
  LinearPMap.domRestrict_apply rfl

/-- Every vector in `D(A₀)` has vanishing boundary trace. -/
theorem boundary_eq_zero_of_mem_homOp_domain {x : X} (hx : x ∈ L.homOp.domain) :
    L.ℬ ⟨x, L.homOp_le.1 hx⟩ = 0 := (L.mem_homOp_domain_iff.mp hx).2

/-- For `x ∈ D(𝒜)`, `x - B u ∈ D(A₀)` iff `ℬ x = u`. -/
theorem sub_lift_mem_homOp_domain_iff {x : X} (hx : x ∈ L.𝒜.domain) (u : U) :
    x - L.B u ∈ L.homOp.domain ↔ L.ℬ ⟨x, hx⟩ = u := by
  have hsub := L.𝒜.domain.sub_mem hx (L.lift_mem_domain u)
  rw [L.mem_homOp_domain_iff]
  refine ⟨fun ⟨hx', hker⟩ ↦ ?_, fun hbc ↦ ⟨hsub, ?_⟩⟩
  · change L.ℬ (⟨x, hx⟩ - ⟨L.B u, L.lift_mem_domain u⟩) = 0 at hker
    rwa [map_sub, L.boundary_lift u, sub_eq_zero] at hker
  · change L.ℬ (⟨x, hx⟩ - ⟨L.B u, L.lift_mem_domain u⟩) = 0
    rw [map_sub, L.boundary_lift u, hbc, sub_self]

/-- Algebraic homogenization identity: `A₀ (x - B u) + 𝒜 (B u) = 𝒜 x` whenever `ℬ x = u`. -/
theorem homOp_sub_lift {x : X} (hx : x ∈ L.𝒜.domain) {u : U} (hbc : L.ℬ ⟨x, hx⟩ = u) :
    L.homOp ⟨x - L.B u, (L.sub_lift_mem_homOp_domain_iff hx u).mpr hbc⟩ +
        L.𝒜 ⟨L.B u, L.lift_mem_domain u⟩ = L.𝒜 ⟨x, hx⟩ := by
  rw [L.homOp_apply]
  change L.𝒜 (⟨x, hx⟩ - ⟨L.B u, L.lift_mem_domain u⟩) + L.𝒜 ⟨L.B u, L.lift_mem_domain u⟩ = _
  rw [L.𝒜.map_sub, sub_add_cancel]

/-- Time-domain homogenization ODE: if `x'(t) = 𝒜 x(t)` and `ℬ x(t) = u(t)`, then
`x̃(t) = x(t) - B u(t) ∈ D(A₀)` satisfies `x̃'(t) = A₀ x̃(t) + 𝒜(B u(t)) - B u'(t)`. -/
theorem hasDerivAt_sub_lift {x : ℝ → X} {u : ℝ → U} {t : ℝ} {x' : X} {u' : U}
    (hx_dom : x t ∈ L.𝒜.domain) (hbc : L.ℬ ⟨x t, hx_dom⟩ = u t)
    (hx_deriv : HasDerivAt x x' t) (hu_deriv : HasDerivAt u u' t)
    (hevol : x' = L.𝒜 ⟨x t, hx_dom⟩) :
    HasDerivAt (fun τ ↦ x τ - L.B (u τ))
      (L.homOp ⟨x t - L.B (u t), (L.sub_lift_mem_homOp_domain_iff hx_dom (u t)).mpr hbc⟩ +
        L.𝒜 ⟨L.B (u t), L.lift_mem_domain (u t)⟩ - L.B u') t := by
  have hdiff := hx_deriv.fun_sub ((L.B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hu_deriv)
  rwa [hevol, ← L.homOp_sub_lift hx_dom hbc] at hdiff

/-- Laplace elliptic BVP state operator `u ↦ R(s, A₀) (𝒜(B u) - s • B u) + B u`. -/
def ellipticState (s : ℂ) : U →ₗ[ℂ] X where
  toFun u := L.homOp.resolvent s (L.𝒜 ⟨L.B u, L.lift_mem_domain u⟩ - s • L.B u) + L.B u
  map_add' u₁ u₂ := by
    have hsub : (⟨L.B (u₁ + u₂), L.lift_mem_domain (u₁ + u₂)⟩ : L.𝒜.domain) =
        ⟨L.B u₁, L.lift_mem_domain u₁⟩ + ⟨L.B u₂, L.lift_mem_domain u₂⟩ :=
      Subtype.ext (map_add L.B u₁ u₂)
    rw [hsub, L.𝒜.map_add, map_add, smul_add]
    have harg : L.𝒜 ⟨L.B u₁, L.lift_mem_domain u₁⟩ + L.𝒜 ⟨L.B u₂, L.lift_mem_domain u₂⟩ -
        (s • L.B u₁ + s • L.B u₂) =
        (L.𝒜 ⟨L.B u₁, L.lift_mem_domain u₁⟩ - s • L.B u₁) +
          (L.𝒜 ⟨L.B u₂, L.lift_mem_domain u₂⟩ - s • L.B u₂) := by abel
    rw [harg, map_add]; abel
  map_smul' c u := by
    have hsub : (⟨L.B (c • u), L.lift_mem_domain (c • u)⟩ : L.𝒜.domain) =
        c • ⟨L.B u, L.lift_mem_domain u⟩ := Subtype.ext (map_smul L.B c u)
    rw [hsub, L.𝒜.map_smul, map_smul, smul_comm s c, ← smul_sub, map_smul, RingHom.id_apply,
      smul_add]

@[simp, grind =]
theorem ellipticState_apply (s : ℂ) (u : U) :
    L.ellipticState s u =
      L.homOp.resolvent s (L.𝒜 ⟨L.B u, L.lift_mem_domain u⟩ - s • L.B u) + L.B u := rfl

/-- Boundary-control transfer operator `G(s) u = C (ellipticState s u)`. -/
def transferFun (s : ℂ) : U →ₗ[ℂ] Y := L.C.toLinearMap.comp (L.ellipticState s)

theorem transferFun_def (s : ℂ) : L.transferFun s = L.C.toLinearMap.comp (L.ellipticState s) := rfl

@[simp, grind =]
theorem transferFun_apply (s : ℂ) (u : U) : L.transferFun s u = L.C (L.ellipticState s u) := rfl

/-- At `s ∈ ρ(A₀)`, `L.ellipticState s u ∈ D(𝒜)`. -/
theorem ellipticState_mem_domain {s : ℂ} (hs : s ∈ L.homOp.resolventSet) (u : U) :
    L.ellipticState s u ∈ L.𝒜.domain :=
  L.𝒜.domain.add_mem (L.homOp_le.1 (resolvent_mem_domain hs _)) (L.lift_mem_domain u)

/-- At `s ∈ ρ(A₀)`, `L.ellipticState s u` satisfies `s • x - 𝒜 x = 0`. -/
theorem smul_sub_apply_ellipticState {s : ℂ} (hs : s ∈ L.homOp.resolventSet) (u : U) :
    s • L.ellipticState s u - L.𝒜 ⟨L.ellipticState s u, L.ellipticState_mem_domain hs u⟩ = 0 := by
  set y := L.𝒜 ⟨L.B u, L.lift_mem_domain u⟩ - s • L.B u
  set x₀ := L.homOp.resolvent s y
  have hx₀ := resolvent_mem_domain hs y
  change s • (x₀ + L.B u) - L.𝒜 (⟨x₀, L.homOp_le.1 hx₀⟩ + ⟨L.B u, L.lift_mem_domain u⟩) = 0
  rw [L.𝒜.map_add, ← L.homOp_apply ⟨x₀, hx₀⟩, smul_add]
  calc s • x₀ + s • L.B u - (L.homOp ⟨x₀, hx₀⟩ + L.𝒜 ⟨L.B u, L.lift_mem_domain u⟩)
      = (s • x₀ - L.homOp ⟨x₀, hx₀⟩) + (s • L.B u - L.𝒜 ⟨L.B u, L.lift_mem_domain u⟩) := by abel
    _ = 0 := by rw [smul_sub_apply_resolvent hs y]; dsimp only [y]; abel

/-- At `s ∈ ρ(A₀)`, `L.ellipticState s u` satisfies `ℬ x = u`. -/
theorem boundary_ellipticState {s : ℂ} (hs : s ∈ L.homOp.resolventSet) (u : U) :
    L.ℬ ⟨L.ellipticState s u, L.ellipticState_mem_domain hs u⟩ = u := by
  set y := L.𝒜 ⟨L.B u, L.lift_mem_domain u⟩ - s • L.B u
  have hx₀ := resolvent_mem_domain hs y
  change L.ℬ (⟨L.homOp.resolvent s y, L.homOp_le.1 hx₀⟩ + ⟨L.B u, L.lift_mem_domain u⟩) = u
  rw [map_add, L.boundary_eq_zero_of_mem_homOp_domain hx₀, L.boundary_lift u, zero_add]

/-- Existence and uniqueness for the Laplace elliptic BVP `(sI - 𝒜) x = 0`, `ℬ x = u`. -/
theorem ellipticBVP_iff {s : ℂ} (hs : s ∈ L.homOp.resolventSet) {x : X} (hx : x ∈ L.𝒜.domain)
    (u : U) : (s • x - L.𝒜 ⟨x, hx⟩ = 0 ∧ L.ℬ ⟨x, hx⟩ = u) ↔ x = L.ellipticState s u := by
  constructor
  · rintro ⟨hint, hbc⟩
    have hmem := (L.sub_lift_mem_homOp_domain_iff hx u).mpr hbc
    have heq : s • (x - L.B u) - L.homOp ⟨x - L.B u, hmem⟩ =
        L.𝒜 ⟨L.B u, L.lift_mem_domain u⟩ - s • L.B u := by
      rw [eq_sub_of_add_eq (L.homOp_sub_lift hx hbc), smul_sub]
      calc s • x - s • L.B u - (L.𝒜 ⟨x, hx⟩ - L.𝒜 ⟨L.B u, L.lift_mem_domain u⟩)
          = (s • x - L.𝒜 ⟨x, hx⟩) + (L.𝒜 ⟨L.B u, L.lift_mem_domain u⟩ - s • L.B u) := by abel
        _ = L.𝒜 ⟨L.B u, L.lift_mem_domain u⟩ - s • L.B u := by rw [hint, zero_add]
    have hsol : x - L.B u = L.homOp.resolvent s (L.𝒜 ⟨L.B u, L.lift_mem_domain u⟩ - s • L.B u) := by
      rw [← heq, resolvent_smul_sub_apply hs ⟨x - L.B u, hmem⟩]
    rw [ellipticState_apply, ← hsol, sub_add_cancel]
  · intro h
    have hsub : (⟨x, hx⟩ : L.𝒜.domain) =
        ⟨L.ellipticState s u, L.ellipticState_mem_domain hs u⟩ := Subtype.ext h
    exact ⟨by rw [hsub]; simpa only [h] using L.smul_sub_apply_ellipticState hs u,
      by rw [hsub]; exact L.boundary_ellipticState hs u⟩

/-- Output of the Laplace elliptic BVP equals `L.transferFun s u`. -/
theorem transferFun_eq_output_of_ellipticBVP {s : ℂ} (hs : s ∈ L.homOp.resolventSet) {x : X}
    (hx : x ∈ L.𝒜.domain) {u : U} (hint : s • x - L.𝒜 ⟨x, hx⟩ = 0) (hbc : L.ℬ ⟨x, hx⟩ = u) :
    L.C x = L.transferFun s u := by
  rw [(L.ellipticBVP_iff hs hx u).mp ⟨hint, hbc⟩, transferFun_apply]

/-- Derivative of the elliptic BVP state: `∂_s x(s₀) = R(s₀, A₀) (-x(s₀))`. -/
theorem hasDerivAt_ellipticState [HasSummableGeomSeries (X →L[ℂ] X)] {s₀ : ℂ}
    (hs₀ : s₀ ∈ L.homOp.resolventSet) (u : U) :
    HasDerivAt (fun s ↦ L.ellipticState s u) (L.homOp.resolvent s₀ (-L.ellipticState s₀ u)) s₀ := by
  set y : ℂ → X := fun s ↦ L.𝒜 ⟨L.B u, L.lift_mem_domain u⟩ - s • L.B u
  have hy : HasDerivAt y (-L.B u) s₀ := by
    simpa only [zero_sub, one_smul] using
      (hasDerivAt_const s₀ _).fun_sub ((hasDerivAt_id' s₀).smul_const (L.B u))
  have hadd : HasDerivAt (fun s ↦ L.homOp.resolvent s (y s) + L.B u)
      ((-(L.homOp.resolvent s₀ ∘L L.homOp.resolvent s₀)) (y s₀) +
        L.homOp.resolvent s₀ (-L.B u)) s₀ := by
    simpa only [add_zero] using
      ((hasDerivAt_resolvent hs₀).clm_apply hy).fun_add (hasDerivAt_const s₀ (L.B u))
  refine hadd.congr_deriv ?_
  simp only [neg_apply, ContinuousLinearMap.comp_apply, map_neg, ellipticState_apply, y]
  rw [← neg_add, ← map_add]

/-- Derivative of `s ↦ L.transferFun s u` at `s₀ ∈ ρ(A₀)`. -/
theorem hasDerivAt_transferFun [HasSummableGeomSeries (X →L[ℂ] X)] {s₀ : ℂ}
    (hs₀ : s₀ ∈ L.homOp.resolventSet) (u : U) :
    HasDerivAt (fun s ↦ L.transferFun s u)
      (L.C (L.homOp.resolvent s₀ (-L.ellipticState s₀ u))) s₀ :=
  L.C.hasFDerivAt.comp_hasDerivAt s₀ (L.hasDerivAt_ellipticState hs₀ u)

/-- Differentiated elliptic BVP for `G'(s)`: if `x : ℂ → X` solves `(sI - 𝒜) x(s) = 0` and
`ℬ x(s) = u` on a neighborhood of `s₀ ∈ ρ(A₀)`, then `x` is automatically differentiable at `s₀`
with derivative `x' = R(s₀, A₀) (-x s₀) ∈ D(A₀)` solving `s₀ • x' - A₀ x' = -x(s₀)`, and
`HasDerivAt (fun s ↦ C (x s)) (C x') s₀`. -/
theorem diff_ellipticBVP_of_eventually_sol [HasSummableGeomSeries (X →L[ℂ] X)] {s₀ : ℂ}
    (hs₀ : s₀ ∈ L.homOp.resolventSet) {x : ℂ → X} {u : U}
    (hsol : ∀ᶠ s in 𝓝 s₀, ∃ hx : x s ∈ L.𝒜.domain,
      s • x s - L.𝒜 ⟨x s, hx⟩ = 0 ∧ L.ℬ ⟨x s, hx⟩ = u) :
    HasDerivAt x (L.homOp.resolvent s₀ (-x s₀)) s₀ ∧
      (∃ hx'_dom : L.homOp.resolvent s₀ (-x s₀) ∈ L.homOp.domain,
        s₀ • L.homOp.resolvent s₀ (-x s₀) -
          L.homOp ⟨L.homOp.resolvent s₀ (-x s₀), hx'_dom⟩ = -x s₀) ∧
      HasDerivAt (fun s ↦ L.C (x s)) (L.C (L.homOp.resolvent s₀ (-x s₀))) s₀ := by
  have heq : x =ᶠ[𝓝 s₀] fun s ↦ L.ellipticState s u := by
    filter_upwards [(LinearPMap.isOpen_resolventSet L.homOp).mem_nhds hs₀, hsol]
      with s hs ⟨hx, hint, hbc⟩
    exact (L.ellipticBVP_iff hs hx u).mp ⟨hint, hbc⟩
  have hd : HasDerivAt x (L.homOp.resolvent s₀ (-x s₀)) s₀ := by
    have h0 := (L.hasDerivAt_ellipticState hs₀ u).congr_of_eventuallyEq heq
    rwa [heq.self_of_nhds]
  exact ⟨hd, ⟨resolvent_mem_domain hs₀ (-x s₀), smul_sub_apply_resolvent hs₀ (-x s₀)⟩,
    L.C.hasFDerivAt.comp_hasDerivAt s₀ hd⟩

end BoundaryLifting

/-! ## Section 5: Concrete `[Nontrivial]` Witnesses -/

section Witnesses

open BoundedContinuousFunction

/-- Concrete nontrivial `StateSpaceLTI` on `ℂ`: first-order scalar lag `ẋ = -x + u`, `y = x`. -/
def scalarLagLTI : StateSpaceLTI ℂ ℂ ℂ :=
  ⟨(-ContinuousLinearMap.id ℂ ℂ).toLinearMap.toPMap ⊤, ContinuousLinearMap.id ℂ ℂ,
    ContinuousLinearMap.id ℂ ℂ, 0⟩

/-- For `s ≠ -1`, `s ∈ scalarLagLTI.A.resolventSet` and
`scalarLagLTI.transferFun s u = (s + 1)⁻¹ * u`. -/
theorem scalarLagLTI_transferFun {s : ℂ} (hs : s ≠ -1) (u : ℂ) :
    s ∈ scalarLagLTI.A.resolventSet ∧ scalarLagLTI.transferFun s u = (s + 1)⁻¹ * u := by
  have hne : s + 1 ≠ 0 := fun h ↦ hs (eq_neg_of_add_eq_zero_left h)
  let R : ℂ →L[ℂ] ℂ := (s + 1)⁻¹ • ContinuousLinearMap.id ℂ ℂ
  have hR : LinearPMap.IsResolventAt scalarLagLTI.A s R :=
    { mem_domain := fun _ ↦ Submodule.mem_top
      smul_sub_apply := fun y ↦ by
        change s * ((s + 1)⁻¹ * y) - -((s + 1)⁻¹ * y) = y; field_simp; ring
      apply_smul_sub := fun x ↦ by
        change (s + 1)⁻¹ * (s * (x : ℂ) - -(x : ℂ)) = (x : ℂ); field_simp; ring }
  refine ⟨hR.mem_resolventSet, ?_⟩
  rw [StateSpaceLTI.transferFun_apply, LinearPMap.resolvent_eq_of_isResolventAt hR]
  simp [scalarLagLTI, R]

/-- Concrete infinite-dimensional `[Nontrivial]` `BoundaryLifting` on `ℕ →ᵇ ℂ` with left-shift
interior dynamics and index-`0` boundary trace/lifting. -/
def shiftBoundaryLifting : BoundaryLifting (ℕ →ᵇ ℂ) ℂ ℂ :=
  let mkBcf (f : ℕ → ℂ) (C : ℝ) (hf : ∀ n, ‖f n‖ ≤ C) : ℕ →ᵇ ℂ :=
    mkOfBound ⟨f, continuous_of_discreteTopology⟩ (2 * C) fun n m ↦ by
      change dist (f n) (f m) ≤ 2 * C; rw [dist_eq_norm]
      linarith [norm_sub_le (f n) (f m), hf n, hf m]
  let evalZero : (ℕ →ᵇ ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun f ↦ by rw [one_mul]; exact f.norm_coe_le_norm 0
  let leftShift : (ℕ →ᵇ ℂ) →L[ℂ] (ℕ →ᵇ ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ mkBcf (fun n ↦ f (n + 1)) ‖f‖ fun n ↦ f.norm_coe_le_norm (n + 1)
        map_add' := fun _ _ ↦ by ext n; rfl
        map_smul' := fun _ _ ↦ by ext n; rfl } 1 fun f ↦ by
      rw [one_mul]; exact (norm_le (norm_nonneg f)).mpr fun n ↦ f.norm_coe_le_norm (n + 1)
  let zeroLift : ℂ →L[ℂ] (ℕ →ᵇ ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ mkBcf (fun n ↦ match n with | 0 => u | _ + 1 => 0) ‖u‖
          (fun n ↦ by cases n <;> simp [norm_nonneg])
        map_add' := fun _ _ ↦ by ext n; cases n <;> simp [mkBcf]
        map_smul' := fun _ _ ↦ by ext n; cases n <;> simp [mkBcf] } 1 fun u ↦ by
      rw [one_mul]; exact (norm_le (norm_nonneg u)).mpr fun n ↦ by cases n <;> simp [mkBcf]
  { 𝒜 := leftShift.toLinearMap.toPMap ⊤
    ℬ := evalZero.toLinearMap.comp (⊤ : Submodule ℂ (ℕ →ᵇ ℂ)).subtype
    B := zeroLift, C := evalZero, lift_mem_domain := fun _ ↦ Submodule.mem_top
    boundary_lift := fun _ ↦ rfl }

/-- The shift boundary lifting has `0 ∈ homOp.resolventSet` and transfer value `G(0) u = u`. -/
theorem shiftBoundaryLifting_zero_resolvent (u : ℂ) :
    (0 : ℂ) ∈ shiftBoundaryLifting.homOp.resolventSet ∧
      shiftBoundaryLifting.transferFun 0 u = u := by
  let shiftFun (f : ℕ →ᵇ ℂ) : ℕ → ℂ | 0 => 0 | n + 1 => -f n
  have hsb : ∀ (f : ℕ →ᵇ ℂ) (n : ℕ), ‖shiftFun f n‖ ≤ ‖f‖ := fun f n ↦ by
    cases n with
    | zero => simp [shiftFun, norm_nonneg]
    | succ n => simpa only [shiftFun, norm_neg] using f.norm_coe_le_norm n
  let R : (ℕ →ᵇ ℂ) →L[ℂ] (ℕ →ᵇ ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ mkOfBound ⟨shiftFun f, continuous_of_discreteTopology⟩ (2 * ‖f‖)
          fun n m ↦ by
            change dist (shiftFun f n) (shiftFun f m) ≤ 2 * ‖f‖; rw [dist_eq_norm]
            linarith [norm_sub_le (shiftFun f n) (shiftFun f m), hsb f n, hsb f m]
        map_add' := fun f g ↦ by ext n; cases n <;> simp [shiftFun]; ring
        map_smul' := fun c f ↦ by ext n; cases n <;> simp [shiftFun] } 1 fun f ↦ by
      rw [one_mul]; exact (norm_le (norm_nonneg f)).mpr (hsb f)
  have hR : LinearPMap.IsResolventAt shiftBoundaryLifting.homOp 0 R :=
    { mem_domain := fun _ ↦ shiftBoundaryLifting.mem_homOp_domain_iff.mpr ⟨Submodule.mem_top, rfl⟩
      smul_sub_apply := fun y ↦ by
        rw [zero_smul, zero_sub, shiftBoundaryLifting.homOp_apply]; ext n
        simp [shiftBoundaryLifting, R, shiftFun]
      apply_smul_sub := fun x ↦ by
        have h0 : x.1 0 = 0 := shiftBoundaryLifting.boundary_eq_zero_of_mem_homOp_domain x.2
        rw [zero_smul, zero_sub, shiftBoundaryLifting.homOp_apply]; ext n
        cases n with
        | zero => simp [R, shiftFun, h0]
        | succ n => simp [shiftBoundaryLifting, R, shiftFun] }
  refine ⟨hR.mem_resolventSet, ?_⟩
  rw [BoundaryLifting.transferFun_apply, BoundaryLifting.ellipticState_apply,
    LinearPMap.resolvent_eq_of_isResolventAt hR]
  have hzero : shiftBoundaryLifting.𝒜 ⟨shiftBoundaryLifting.B u,
      shiftBoundaryLifting.lift_mem_domain u⟩ - (0 : ℂ) • shiftBoundaryLifting.B u = 0 := by
    rw [zero_smul, sub_zero]; ext n; rfl
  rw [hzero, map_zero, zero_add]; rfl

/-- Zero feedthrough `P₂₂ = 0` gives a well-posed feedback loop with inverse `id` for any `K`. -/
theorem isWellPosedLFT_zero {𝕜 U Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (K : Y →L[𝕜] U) :
    IsWellPosedLFT (0 : U →L[𝕜] Y) K (ContinuousLinearMap.id 𝕜 Y) := by simp

/-- Positive unit feedback `I - I ∘ I = 0` is never well-posed on a nontrivial space. -/
theorem not_isWellPosedLFT_id_id {𝕜 Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [Nontrivial Y] (inv : Y →L[𝕜] Y) :
    ¬ IsWellPosedLFT (ContinuousLinearMap.id 𝕜 Y) (ContinuousLinearMap.id 𝕜 Y) inv := fun h ↦ by
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  have h1 := DFunLike.congr_fun h.1 y; simp at h1; exact hy h1.symm

end Witnesses

end RobustControl

end
