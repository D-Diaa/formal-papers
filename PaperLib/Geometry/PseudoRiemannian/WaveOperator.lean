/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Lorentzian.WickMetric
public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Trace
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Pseudo-Riemannian Wave Operator, Green's Identities, and Cubic Wave Operator

This module builds on the canonical pseudo-Riemannian gradient `TauCeti.Manifold.lorentzGrad`
(from `PaperLib.Geometry.Lorentzian.WickMetric`) and the canonical d'Alembertian
`TauCeti.Manifold.ContMDiffNondegenerateMetric.dalembertian` (from
`PaperLib.Geometry.PseudoRiemannian.Soliton`) to establish:

- algebraic, Leibniz, compact-support, and finite-order `C^n` regularity lemmas for
  `lorentzGrad` and `g.dalembertian`,
- the local coordinate divergence formula `ρ □_g u = ∑_k ∂_k (ρ (grad_g u)^k)`,
- the gradient product rule `div_g (v • grad_g u) = g(grad_g v, grad_g u) + v * □_g u`,
  Green's first identity, and formal self-adjointness of `□_g` with respect to `g.volume`,
- the semilinear cubic wave operator `PseudoRiemannian.cubicWaveOp g u x = g.dalembertian u x +
  (u x) ^ 3`, and
- explicit positive, negative, travelling-wave, and nonlinear witnesses on 2D Minkowski space.

All results are proved for smooth nondegenerate metrics of arbitrary signature without assuming
positive definiteness (`[RiemannianBundle]`), using only standard Lean axioms.

## Main declarations

- `PseudoRiemannian.lorentzGrad_eq_zero_iff`, `lorentzGrad_zero`, `lorentzGrad_add`,
  `lorentzGrad_smul`, `lorentzGrad_neg`, `lorentzGrad_sub`, `lorentzGrad_mul`,
  `lorentzGrad_eq_zero_of_notMem_tsupport`, `hasCompactSupport_lorentzGrad`,
  `contMDiff_lorentzGrad_of_le`, `mdifferentiable_lorentzGrad`:
  additional algebraic, Leibniz, support, and `C^n` regularity API for `lorentzGrad`.
- `PseudoRiemannian.dalembertian_zero`, `dalembertian_add`, `dalembertian_smul`,
  `dalembertian_neg`, `dalembertian_sub`, `dalembertian_eq_zero_of_notMem_tsupport`,
  `hasCompactSupport_dalembertian`, `contMDiff_dalembertian`,
  `chartVolumeDensity_mul_dalembertian`:
  linearity, support preservation, `C^n` regularity, and coordinate divergence formula for
  `g.dalembertian`.
- `PseudoRiemannian.divVec_smul_lorentzGrad`, `integral_dalembertian_eq_zero`,
  `integral_mul_dalembertian_eq_neg_integral_lorentzGrad`, `integral_mul_dalembertian_symm`:
  the gradient Leibniz divergence identity, vanishing integral of `□_g u`, Green's first identity,
  and formal self-adjointness of `□_g` with respect to `g.volume`.
- `PseudoRiemannian.cubicWaveOp`, `cubicWaveOp_def`, `cubicWaveOp_apply`,
  `cubicWaveOp_zero`, `cubicWaveOp_neg`, `cubicWaveOp_eq_zero_of_notMem_tsupport`,
  `hasCompactSupport_cubicWaveOp`, `contMDiff_cubicWaveOp`:
  the semilinear cubic wave operator `□_g u + u³`.
- `PseudoRiemannian.lorentzGrad_minkowskiMetric2`, `dalembertian_minkowskiMetric2`,
  `lorentzGrad_minkowskiMetric2_fst_sq`, `dalembertian_minkowskiMetric2_fst_sq`,
  `lorentzGrad_minkowskiMetric2_snd_sq`, `dalembertian_minkowskiMetric2_snd_sq`,
  `dalembertian_minkowskiMetric2_sub_sq`, `cubicWaveOp_minkowskiMetric2_sub_sq`:
  explicit positive, negative, travelling-wave, and nonlinear witnesses on 2D Minkowski space.
-/

public section

noncomputable section

namespace PseudoRiemannian

open Bundle FiberBundle MeasureTheory Riemannian.Tensor Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

/-! ### 1. Algebraic, support, and finite-order regularity properties of `lorentzGrad` -/

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The gradient vanishes at `x` if and only if the differential vanishes at `x`. -/
theorem lorentzGrad_eq_zero_iff (u : M → ℝ) (x : M) :
    lorentzGrad g u x = 0 ↔ mvfderiv I u x = 0 := by
  rw [lorentzGrad_def]
  constructor
  · intro h
    have h0 := (LinearEquiv.map_eq_zero_iff (g.sharp x)).mp h
    ext v
    simpa using congrArg (fun φ : Module.Dual ℝ (TangentSpace I x) ↦ φ v) h0
  · intro h
    rw [h]
    exact map_zero (g.sharp x)

/-- The gradient of the zero function vanishes everywhere. -/
theorem lorentzGrad_zero (x : M) :
    lorentzGrad g 0 x = 0 :=
  congrFun (lorentzGrad_const g 0) x

/-- Additivity of the pseudo-Riemannian gradient at a point of differentiability. -/
theorem lorentzGrad_add {u v : M → ℝ} {x : M} (hu : MDiffAt u x) (hv : MDiffAt v x) :
    lorentzGrad g (u + v) x = lorentzGrad g u x + lorentzGrad g v x := by
  rw [lorentzGrad_def, lorentzGrad_def, lorentzGrad_def, mvfderiv_add hu hv]
  exact map_add (g.sharp x) (mvfderiv I u x).toLinearMap (mvfderiv I v x).toLinearMap

/-- Scalar homogeneity of the pseudo-Riemannian gradient. -/
theorem lorentzGrad_smul (c : ℝ) (u : M → ℝ) (x : M) :
    lorentzGrad g (c • u) x = c • lorentzGrad g u x := by
  rw [lorentzGrad_def, lorentzGrad_def, TauCeti.mvfderiv_const_smul_field]
  exact map_smul (g.sharp x) c (mvfderiv I u x).toLinearMap

/-- Negation law for the pseudo-Riemannian gradient. -/
theorem lorentzGrad_neg (u : M → ℝ) (x : M) :
    lorentzGrad g (-u) x = -lorentzGrad g u x := by
  rw [lorentzGrad_def, lorentzGrad_def, mvfderiv_neg]
  exact map_neg (g.sharp x) (mvfderiv I u x).toLinearMap

/-- Subtraction law for the pseudo-Riemannian gradient at a point of differentiability. -/
theorem lorentzGrad_sub {u v : M → ℝ} {x : M} (hu : MDiffAt u x) (hv : MDiffAt v x) :
    lorentzGrad g (u - v) x = lorentzGrad g u x - lorentzGrad g v x := by
  rw [sub_eq_add_neg, lorentzGrad_add g hu hv.neg, lorentzGrad_neg, sub_eq_add_neg]

/-- **Leibniz rule** for the pseudo-Riemannian gradient of a product of differentiable functions:
`grad_g (u * v)(x) = u(x) • grad_g v(x) + v(x) • grad_g u(x)`. -/
theorem lorentzGrad_mul {u v : M → ℝ} {x : M} (hu : MDiffAt u x) (hv : MDiffAt v x) :
    lorentzGrad g (u * v) x = u x • lorentzGrad g v x + v x • lorentzGrad g u x := by
  symm
  rw [eq_lorentzGrad_iff]
  intro w
  rw [map_add, add_apply, map_smul, map_smul, smul_apply, smul_apply,
    apply_lorentzGrad_apply, apply_lorentzGrad_apply, mvfderiv_mul hu hv]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- The gradient vanishes outside the topological support of `u`. -/
theorem lorentzGrad_eq_zero_of_notMem_tsupport {u : M → ℝ} {x : M} (hx : x ∉ tsupport u) :
    lorentzGrad g u x = 0 := by
  have hev : u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [lorentzGrad_def, hev.mvfderiv_eq, mvfderiv_zero]
  exact map_zero (g.sharp x)

/-- The gradient of a compactly supported function is compactly supported. -/
theorem hasCompactSupport_lorentzGrad {u : M → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (β := E) (lorentzGrad g u) :=
  hu.of_isClosed_subset (isClosed_tsupport _) <|
    closure_minimal (fun _ hx ↦ by
      by_contra hnot
      exact hx (lorentzGrad_eq_zero_of_notMem_tsupport g hnot)) (isClosed_tsupport u)

/-- **Regularity of the gradient.** For `n ≤ ∞`, the pseudo-Riemannian gradient of a `C^(n + 1)`
function is a `C^n` tangent vector field. -/
theorem contMDiff_lorentzGrad_of_le {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω)) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) (n + 1) u) :
    ContMDiff I I.tangent n (T% (lorentzGrad g u)) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  simpa only [lorentzGrad_def] using g.contMDiff_sharp hn hu.contMDiff_totalSpaceMk_mvfderiv

/-- The pseudo-Riemannian gradient of a `C²` function is differentiable everywhere as a section
of the tangent bundle. -/
theorem mdifferentiable_lorentzGrad {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    MDifferentiable I I.tangent (T% (lorentzGrad g u)) := by
  have hgrad : ContMDiff I I.tangent 1 (T% (lorentzGrad g u)) :=
    contMDiff_lorentzGrad_of_le g (n := 1) (by simp) (by simpa only [one_add_one_eq_two] using hu)
  exact hgrad.mdifferentiable one_ne_zero

end Gradient

/-! ### 2. Linearity, regularity, and coordinate divergence formula for `g.dalembertian` -/

section Dalembertian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

private theorem divVec_add {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    divVec g.leviCivitaConnection (X + Y) x =
      divVec g.leviCivitaConnection X x + divVec g.leviCivitaConnection Y x := by
  rw [divVec_def, divVec_def, divVec_def,
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.add hX hY,
    ContinuousLinearMap.toLinearMap_add, map_add]

private theorem divVec_smul_const (c : ℝ) {X : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) :
    divVec g.leviCivitaConnection (c • X) x = c * divVec g.leviCivitaConnection X x := by
  rw [divVec_def, divVec_def,
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.smul_const c hX,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

private theorem divVec_smul_apply {v : M → ℝ} {X : Π x : M, TangentSpace I x} {x : M}
    (hv : MDiffAt v x) (hX : MDiffAt (T% X) x) :
    divVec g.leviCivitaConnection (fun y ↦ v y • X y) x =
      mvfderiv I v x (X x) + v x * divVec g.leviCivitaConnection X x := by
  have hleib := g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hX hv
  change divVec g.leviCivitaConnection (v • X) x = _
  rw [divVec_def, divVec_def, hleib, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, smul_eq_mul, add_comm]
  congr 1
  have hrank :
      ((mvfderiv I v x).smulRight (X x)).toLinearMap =
        (mvfderiv I v x).toLinearMap.smulRight (X x) := by
    ext w
    simp only [ContinuousLinearMap.smulRight_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.coe_coe]
  rw [hrank, LinearMap.trace_smulRight]
  rfl

/-- The d'Alembertian of the zero function vanishes everywhere. -/
theorem dalembertian_zero (x : M) :
    g.dalembertian 0 x = 0 :=
  g.dalembertian_const 0 x

/-- Additivity of the wave operator on `C²` functions. -/
theorem dalembertian_add {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hv : ContMDiff I 𝓘(ℝ) 2 v)
    (x : M) :
    g.dalembertian (u + v) x = g.dalembertian u x + g.dalembertian v x := by
  have hgu : MDifferentiable I I.tangent (T% (lorentzGrad g u)) := mdifferentiable_lorentzGrad g hu
  have hgv : MDifferentiable I I.tangent (T% (lorentzGrad g v)) := mdifferentiable_lorentzGrad g hv
  have hsum : lorentzGrad g (u + v) = lorentzGrad g u + lorentzGrad g v :=
    funext fun y ↦ lorentzGrad_add g ((hu y).mdifferentiableAt (by simp))
      ((hv y).mdifferentiableAt (by simp))
  rw [g.dalembertian_def, hsum, divVec_add g (hgu x) (hgv x), g.dalembertian_def,
    g.dalembertian_def]

/-- Scalar homogeneity of the wave operator on `C²` functions. -/
theorem dalembertian_smul (c : ℝ) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (x : M) :
    g.dalembertian (c • u) x = c * g.dalembertian u x := by
  have hsmul : lorentzGrad g (c • u) = c • lorentzGrad g u :=
    funext fun y ↦ lorentzGrad_smul g c u y
  rw [g.dalembertian_def, hsmul, divVec_smul_const g c (mdifferentiable_lorentzGrad g hu x),
    g.dalembertian_def]

/-- Negation law for the wave operator on `C²` functions. -/
theorem dalembertian_neg {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (x : M) :
    g.dalembertian (-u) x = -g.dalembertian u x := by
  have hneg : (-u : M → ℝ) = (-1 : ℝ) • u := by ext y; simp
  rw [hneg, dalembertian_smul g (-1) hu x]
  ring

/-- Subtraction law for the wave operator on `C²` functions. -/
theorem dalembertian_sub {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hv : ContMDiff I 𝓘(ℝ) 2 v)
    (x : M) :
    g.dalembertian (u - v) x = g.dalembertian u x - g.dalembertian v x := by
  have hnv : ContMDiff I 𝓘(ℝ) 2 (-v) := hv.neg
  rw [sub_eq_add_neg, dalembertian_add g hu hnv x, dalembertian_neg g hv x, sub_eq_add_neg]

/-- The d'Alembertian vanishes outside the topological support of `u`. -/
theorem dalembertian_eq_zero_of_notMem_tsupport {u : M → ℝ} {x : M} (hx : x ∉ tsupport u) :
    g.dalembertian u x = 0 := by
  rw [g.dalembertian_def]
  refine g.divVec_eq_zero_of_notMem_tsupport fun hmem ↦ hx ?_
  exact closure_minimal (fun y hy ↦ by
    by_contra hnot
    exact hy (lorentzGrad_eq_zero_of_notMem_tsupport g hnot)) (isClosed_tsupport u) hmem

/-- The d'Alembertian of a compactly supported function is compactly supported. -/
theorem hasCompactSupport_dalembertian {u : M → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (g.dalembertian u) :=
  g.hasCompactSupport_divVec (hasCompactSupport_lorentzGrad g hu)

/-- **Regularity of the wave operator.** For `n ≤ ∞`, the d'Alembertian of a `C^(n + 2)`
function is `C^n`. -/
theorem contMDiff_dalembertian {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω)) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) (n + 2) u) :
    ContMDiff I 𝓘(ℝ) n (g.dalembertian u) := by
  have hn1 : n + 1 ≤ (∞ : ℕ∞ω) := by
    have : (∞ : ℕ∞ω) + 1 = ∞ := by simp
    rw [← this]
    gcongr
  have hgrad : ContMDiff I I.tangent (n + 1) (T% (lorentzGrad g u)) :=
    contMDiff_lorentzGrad_of_le g hn1 (by simpa only [add_assoc, one_add_one_eq_two] using hu)
  have hfun : g.dalembertian u = fun x ↦ divVec g.leviCivitaConnection (lorentzGrad g u) x :=
    funext fun x ↦ g.dalembertian_def u x
  rw [hfun]
  exact g.contMDiff_divVec hn hgrad

/-- **Local coordinate divergence formula for the wave operator**: in the preferred chart at `α`,
`ρ □_g u = ∑_k ∂_k (ρ (grad_g u)^k)` at every point `y` of the chart domain where `grad_g u` is
differentiable. -/
theorem chartVolumeDensity_mul_dalembertian (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet) {u : M → ℝ}
    (hgrad : MDiffAt (T% (lorentzGrad g u)) y) :
    g.chartVolumeDensity α y * g.dalembertian u y =
      ∑ k, mvfderiv I (fun z ↦ g.chartVolumeDensity α z *
        (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k z
          (lorentzGrad g u z)) y (chartLocalFrame (I := I) α k y) :=
  g.chartVolumeDensity_mul_divVec α hy hgrad

/-! ### 3. Product rule, Green's first identity, and formal self-adjointness -/

/-- **Leibniz divergence identity for gradients**:
`div_g (v • grad_g u) = g(grad_g v, grad_g u) + v * □_g u`. -/
theorem divVec_smul_lorentzGrad {v u : M → ℝ} {x : M}
    (hv : MDiffAt v x) (hgrad : MDiffAt (T% (lorentzGrad g u)) x) :
    divVec g.leviCivitaConnection (fun y ↦ v y • lorentzGrad g u y) x =
      g x (lorentzGrad g v x) (lorentzGrad g u x) + v x * g.dalembertian u x := by
  rw [divVec_smul_apply g hv hgrad, apply_lorentzGrad_apply, g.dalembertian_def]

section GreenIdentities

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The integral of `□_g u` against `g.volume` vanishes for every compactly supported `C²`
function `u` on a boundaryless manifold. -/
theorem integral_dalembertian_eq_zero {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (huc : HasCompactSupport u) :
    ∫ x, g.dalembertian u x ∂g.volume = 0 := by
  have hgrad : ContMDiff I I.tangent 1 (T% (lorentzGrad g u)) :=
    contMDiff_lorentzGrad_of_le g (n := 1) (by simp) (by simpa only [one_add_one_eq_two] using hu)
  simpa only [g.dalembertian_def] using
    g.integral_divVec_eq_zero hgrad (hasCompactSupport_lorentzGrad g huc)

/-- **Green's first identity** on a boundaryless pseudo-Riemannian manifold: if `v` is `C¹`,
`u` is `C²`, and at least one of `v` or `u` has compact support, then
`∫ v □_g u dV_g = -∫ g(grad_g v, grad_g u) dV_g`. -/
theorem integral_mul_dalembertian_eq_neg_integral_lorentzGrad {v u : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) 1 v) (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hsupp : HasCompactSupport v ∨ HasCompactSupport u) :
    ∫ x, v x * g.dalembertian u x ∂g.volume =
      -∫ x, g x (lorentzGrad g v x) (lorentzGrad g u x) ∂g.volume := by
  have hgrad : ContMDiff I I.tangent 1 (T% (lorentzGrad g u)) :=
    contMDiff_lorentzGrad_of_le g (n := 1) (by simp) (by simpa only [one_add_one_eq_two] using hu)
  have hvgrad : ContMDiff I I.tangent 1 (T% (fun x ↦ v x • lorentzGrad g u x)) :=
    hv.smul_section hgrad
  have hbox_cont : Continuous (g.dalembertian u) :=
    (contMDiff_dalembertian g (n := 0) (by simp) (by simpa using hu)).continuous
  have hvgrad_supp : HasCompactSupport (β := E) (fun x ↦ v x • lorentzGrad g u x) := by
    rcases hsupp with hvc | huc
    · exact hvc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)
    · exact (hasCompactSupport_lorentzGrad g huc).of_isClosed_subset (isClosed_tsupport _)
        (tsupport_smul_subset_right _ _)
  have hint_mul : Integrable (fun x ↦ v x * g.dalembertian u x) g.volume := by
    refine (hv.continuous.mul hbox_cont).integrable_of_hasCompactSupport ?_
    rcases hsupp with hvc | huc
    · exact hvc.mul_right
    · exact (hasCompactSupport_dalembertian g huc).mul_left
  have hpt (x : M) :
      divVec g.leviCivitaConnection (fun y ↦ v y • lorentzGrad g u y) x =
        g x (lorentzGrad g v x) (lorentzGrad g u x) + v x * g.dalembertian u x :=
    divVec_smul_lorentzGrad g ((hv x).mdifferentiableAt one_ne_zero)
      ((hgrad x).mdifferentiableAt one_ne_zero)
  have hint_grad : Integrable (fun x ↦ g x (lorentzGrad g v x) (lorentzGrad g u x)) g.volume :=
    ((g.integrable_divVec hvgrad hvgrad_supp).sub hint_mul).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, hpt]; ring)
  have hzero := g.integral_divVec_eq_zero hvgrad hvgrad_supp
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add hint_grad hint_mul] at hzero
  linarith

/-- **Formal self-adjointness (Green's second identity)** of the wave operator `□_g`:
if `v` and `u` are `C²` and at least one has compact support, then
`∫ v □_g u dV_g = ∫ u □_g v dV_g`. -/
theorem integral_mul_dalembertian_symm {v u : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) 2 v) (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hsupp : HasCompactSupport v ∨ HasCompactSupport u) :
    ∫ x, v x * g.dalembertian u x ∂g.volume =
      ∫ x, u x * g.dalembertian v x ∂g.volume := by
  rw [integral_mul_dalembertian_eq_neg_integral_lorentzGrad g (hv.of_le one_le_two) hu hsupp,
    integral_mul_dalembertian_eq_neg_integral_lorentzGrad g (hu.of_le one_le_two) hv hsupp.symm]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    g.apply_comm x (lorentzGrad g v x) (lorentzGrad g u x))

end GreenIdentities

/-! ### 4. Semilinear cubic wave operator -/

/-- The **semilinear cubic wave operator** `□_g u + u³`. -/
def cubicWaveOp (u : M → ℝ) (x : M) : ℝ :=
  g.dalembertian u x + (u x) ^ 3

/-- Unapplied definitional unfolding of `cubicWaveOp`. -/
theorem cubicWaveOp_def (u : M → ℝ) :
    cubicWaveOp g u = fun x ↦ g.dalembertian u x + (u x) ^ 3 := by
  rfl

/-- Pointwise evaluation of `cubicWaveOp`. -/
@[simp, grind =]
theorem cubicWaveOp_apply (u : M → ℝ) (x : M) :
    cubicWaveOp g u x = g.dalembertian u x + (u x) ^ 3 := by
  rfl

/-- The cubic wave operator maps the zero function to zero. -/
theorem cubicWaveOp_zero (x : M) :
    cubicWaveOp g 0 x = 0 := by
  rw [cubicWaveOp_apply, dalembertian_zero]
  simp

/-- The cubic wave operator is odd on `C²` functions. -/
theorem cubicWaveOp_neg {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (x : M) :
    cubicWaveOp g (-u) x = -cubicWaveOp g u x := by
  rw [cubicWaveOp_apply, cubicWaveOp_apply, dalembertian_neg g hu x, Pi.neg_apply]
  ring

/-- The cubic wave operator vanishes outside the topological support of `u`. -/
theorem cubicWaveOp_eq_zero_of_notMem_tsupport {u : M → ℝ} {x : M} (hx : x ∉ tsupport u) :
    cubicWaveOp g u x = 0 := by
  rw [cubicWaveOp_apply, dalembertian_eq_zero_of_notMem_tsupport g hx,
    image_eq_zero_of_notMem_tsupport hx]
  norm_num

/-- The cubic wave operator preserves compact support. -/
theorem hasCompactSupport_cubicWaveOp {u : M → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (cubicWaveOp g u) :=
  hu.of_isClosed_subset (isClosed_tsupport _) <|
    closure_minimal (fun _ hx ↦ by
      by_contra hnot
      exact hx (cubicWaveOp_eq_zero_of_notMem_tsupport g hnot)) (isClosed_tsupport u)

/-- Regularity of the cubic wave operator: for `n ≤ ∞`, `□_g u + u³` is `C^n` whenever `u` is
`C^(n + 2)`. -/
theorem contMDiff_cubicWaveOp {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω)) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) (n + 2) u) :
    ContMDiff I 𝓘(ℝ) n (cubicWaveOp g u) := by
  rw [cubicWaveOp_def]
  exact (contMDiff_dalembertian g hn hu).add ((hu.of_le (le_self_add)).pow 3)

end Dalembertian

/-! ### 5. Concrete witnesses on 2D Minkowski space -/

section MinkowskiWitnesses

private def stdBasis2 : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  Module.Basis.ofEquivFun
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }

private theorem stdBasis2_zero : stdBasis2 0 = ((1 : ℝ), (0 : ℝ)) := by
  apply Prod.ext <;> simp [stdBasis2]

private theorem stdBasis2_one : stdBasis2 1 = ((0 : ℝ), (1 : ℝ)) := by
  apply Prod.ext <;> simp [stdBasis2]

private theorem trace_prod_real (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    LinearMap.trace ℝ (ℝ × ℝ) L = (L (1, 0)).1 + (L (0, 1)).2 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ stdBasis2 L, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, stdBasis2_zero, stdBasis2_one]
  rfl

private theorem chartLocalFrame_model_space (α z : ℝ × ℝ)
    (k : Fin (Module.finrank ℝ (ℝ × ℝ))) :
    (chartLocalFrame (I := 𝓘(ℝ, ℝ × ℝ)) α k z : ℝ × ℝ) = Module.finBasis ℝ (ℝ × ℝ) k := by
  rw [chartLocalFrame_def, ← symmL_basis_eq_localFrame (Module.finBasis ℝ (ℝ × ℝ)) (by simp),
    TangentBundle.symmL_model_space]
  rfl

/-- Explicit formula for the gradient on 2D Minkowski space `(ℝ × ℝ, dx² - dt²)`:
`grad u (x, t) = (∂_x u(x, t), -∂_t u(x, t))`. -/
theorem lorentzGrad_minkowskiMetric2 {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} :
    (lorentzGrad minkowskiMetric2 u p : ℝ × ℝ) = (fderiv ℝ u p (1, 0), -fderiv ℝ u p (0, 1)) := by
  let v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := (fderiv ℝ u p (1, 0), -fderiv ℝ u p (0, 1))
  have hv : v = lorentzGrad minkowskiMetric2 u p := by
    rw [eq_lorentzGrad_iff]
    intro w
    rw [minkowskiMetric2_apply, mvfderiv_eq_fderiv]
    have hw : (w : ℝ × ℝ) = (w : ℝ × ℝ).1 • ((1 : ℝ), (0 : ℝ)) +
        (w : ℝ × ℝ).2 • ((0 : ℝ), (1 : ℝ)) := by
      apply Prod.ext <;> simp
    have hfw : fderiv ℝ u p (w : ℝ × ℝ) =
        (w : ℝ × ℝ).1 * fderiv ℝ u p (1, 0) + (w : ℝ × ℝ).2 * fderiv ℝ u p (0, 1) := by
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change fderiv ℝ u p (1, 0) * (w : ℝ × ℝ).1 - (-fderiv ℝ u p (0, 1)) * (w : ℝ × ℝ).2 =
      fderiv ℝ u p (w : ℝ × ℝ)
    rw [hfw]
    ring
  exact hv.symm

private theorem chartVolumeDensity_minkowskiMetric2_const (α y : ℝ × ℝ) :
    minkowskiMetric2.chartVolumeDensity α y = minkowskiMetric2.chartVolumeDensity α α := by
  have hgram : minkowskiMetric2.chartGramMatrix α y = minkowskiMetric2.chartGramMatrix α α := by
    ext i j
    rw [ContMDiffNondegenerateMetric.chartGramMatrix_apply,
      ContMDiffNondegenerateMetric.chartGramMatrix_apply,
      minkowskiMetric2_apply, minkowskiMetric2_apply]
    simp only [chartLocalFrame_model_space]
  simp only [ContMDiffNondegenerateMetric.chartVolumeDensity_def, hgram]

/-- Explicit formula for the d'Alembertian on 2D Minkowski space `(ℝ × ℝ, dx² - dt²)`:
for any `C²` function `u : ℝ × ℝ → ℝ`,
`□ u (x, t) = ∂_x (grad u)_1 (x, t) + ∂_t (grad u)_2 (x, t)`. -/
theorem dalembertian_minkowskiMetric2 {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (p : ℝ × ℝ) :
    minkowskiMetric2.dalembertian u p =
      (fderiv ℝ (fun q : ℝ × ℝ ↦ (lorentzGrad minkowskiMetric2 u q : ℝ × ℝ)) p (1, 0)).1 +
        (fderiv ℝ (fun q : ℝ × ℝ ↦ (lorentzGrad minkowskiMetric2 u q : ℝ × ℝ)) p (0, 1)).2 := by
  have hu' : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 2 u := contMDiff_iff_contDiff.mpr hu
  have hgrad_mdiff := mdifferentiable_lorentzGrad minkowskiMetric2 hu' p
  have hgrad_diff :
      DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (lorentzGrad minkowskiMetric2 u q : ℝ × ℝ)) p :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hgrad_mdiff
  have hcoord := chartVolumeDensity_mul_dalembertian minkowskiMetric2 p
    (by simp : p ∈ (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p).baseSet) hgrad_mdiff
  have hρ_pos : 0 < minkowskiMetric2.chartVolumeDensity p p :=
    minkowskiMetric2.chartVolumeDensity_pos p (by simp)
  let b := Module.finBasis ℝ (ℝ × ℝ)
  have hcoeff (k : Fin (Module.finrank ℝ (ℝ × ℝ))) (z : ℝ × ℝ) :
      (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p).localFrameCoeff
        𝓘(ℝ, ℝ × ℝ) b k z (lorentzGrad minkowskiMetric2 u z) =
        b.repr (lorentzGrad minkowskiMetric2 u z : ℝ × ℝ) k := by
    rw [(trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p).localFrameCoeff_eq_coeff
      (I := 𝓘(ℝ, ℝ × ℝ)) (b := b) (by simp)]
    simp [trivializationAt_model_space_apply]
  have hsum :
      minkowskiMetric2.chartVolumeDensity p p * minkowskiMetric2.dalembertian u p =
        minkowskiMetric2.chartVolumeDensity p p *
          ∑ k, b.repr
            (fderiv ℝ (fun q : ℝ × ℝ ↦ (lorentzGrad minkowskiMetric2 u q : ℝ × ℝ)) p (b k)) k := by
    rw [hcoord, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfun : (fun z ↦ minkowskiMetric2.chartVolumeDensity p z *
        (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p).localFrameCoeff
          𝓘(ℝ, ℝ × ℝ) b k z (lorentzGrad minkowskiMetric2 u z)) =
        fun z ↦ minkowskiMetric2.chartVolumeDensity p p *
          b.coord k (lorentzGrad minkowskiMetric2 u z : ℝ × ℝ) := by
      funext z
      rw [chartVolumeDensity_minkowskiMetric2_const p z, hcoeff k z]
      rfl
    rw [hfun, mvfderiv_eq_fderiv]
    have hframe : (chartLocalFrame (I := 𝓘(ℝ, ℝ × ℝ)) p k p : ℝ × ℝ) = b k :=
      chartLocalFrame_model_space p p k
    change fderiv ℝ (fun z ↦ minkowskiMetric2.chartVolumeDensity p p *
        b.coord k (lorentzGrad minkowskiMetric2 u z : ℝ × ℝ)) p
      (chartLocalFrame (I := 𝓘(ℝ, ℝ × ℝ)) p k p : ℝ × ℝ) = _
    rw [hframe]
    have hL : DifferentiableAt ℝ
        (fun z ↦ b.coord k (lorentzGrad minkowskiMetric2 u z : ℝ × ℝ)) p :=
      (LinearMap.toContinuousLinearMap (b.coord k)).differentiableAt.comp p hgrad_diff
    rw [fderiv_const_mul hL, smul_apply, smul_eq_mul]
    congr 1
    have hcomp : HasFDerivAt (fun z ↦ b.coord k (lorentzGrad minkowskiMetric2 u z : ℝ × ℝ))
        ((LinearMap.toContinuousLinearMap (b.coord k)).comp
          (fderiv ℝ (fun q : ℝ × ℝ ↦ (lorentzGrad minkowskiMetric2 u q : ℝ × ℝ)) p)) p :=
      (LinearMap.toContinuousLinearMap (b.coord k)).hasFDerivAt.comp p hgrad_diff.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  have htrace :
      ∑ k, b.repr
          (fderiv ℝ (fun q : ℝ × ℝ ↦ (lorentzGrad minkowskiMetric2 u q : ℝ × ℝ)) p (b k)) k =
        LinearMap.trace ℝ (ℝ × ℝ)
          (fderiv ℝ (fun q : ℝ × ℝ ↦ (lorentzGrad minkowskiMetric2 u q : ℝ × ℝ)) p).toLinearMap :=
    by
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    simp [Matrix.trace, LinearMap.toMatrix_apply]
  rw [htrace, trace_prod_real] at hsum
  exact mul_left_cancel₀ hρ_pos.ne' hsum

/-- Gradient witness on 2D Minkowski space for `u (x, t) = x²`. -/
theorem lorentzGrad_minkowskiMetric2_fst_sq (p : ℝ × ℝ) :
    (lorentzGrad minkowskiMetric2 (fun q : ℝ × ℝ ↦ q.1 ^ 2) p : ℝ × ℝ) = (2 * p.1, 0) := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2
  rw [lorentzGrad_minkowskiMetric2, hd.fderiv]
  apply Prod.ext <;> simp

/-- **Positive witness** on 2D Minkowski space: `□ (x²) = 2`. -/
theorem dalembertian_minkowskiMetric2_fst_sq (p : ℝ × ℝ) :
    minkowskiMetric2.dalembertian (fun q : ℝ × ℝ ↦ q.1 ^ 2) p = 2 := by
  have hu : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ q.1 ^ 2) := contDiff_fst.pow 2
  rw [dalembertian_minkowskiMetric2 hu p]
  have hfun : (fun q : ℝ × ℝ ↦
        (lorentzGrad minkowskiMetric2 (fun r : ℝ × ℝ ↦ r.1 ^ 2) q : ℝ × ℝ)) =
      fun q : ℝ × ℝ ↦ (2 * q.1, (0 : ℝ)) := funext lorentzGrad_minkowskiMetric2_fst_sq
  have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ (2 * q.1, (0 : ℝ)))
      (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) p :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul 2).prodMk
      (hasFDerivAt_const (0 : ℝ) p)
  rw [hfun, hd.fderiv]
  norm_num

/-- Gradient witness on 2D Minkowski space for `u (x, t) = t²`. -/
theorem lorentzGrad_minkowskiMetric2_snd_sq (p : ℝ × ℝ) :
    (lorentzGrad minkowskiMetric2 (fun q : ℝ × ℝ ↦ q.2 ^ 2) p : ℝ × ℝ) = (0, -2 * p.2) := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2)
      ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2
  rw [lorentzGrad_minkowskiMetric2, hd.fderiv]
  apply Prod.ext <;> simp [neg_mul]

/-- **Negative witness** on 2D Minkowski space: `□ (t²) = -2`, exhibiting the Lorentzian sign. -/
theorem dalembertian_minkowskiMetric2_snd_sq (p : ℝ × ℝ) :
    minkowskiMetric2.dalembertian (fun q : ℝ × ℝ ↦ q.2 ^ 2) p = -2 := by
  have hu : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ q.2 ^ 2) := contDiff_snd.pow 2
  rw [dalembertian_minkowskiMetric2 hu p]
  have hfun : (fun q : ℝ × ℝ ↦
        (lorentzGrad minkowskiMetric2 (fun r : ℝ × ℝ ↦ r.2 ^ 2) q : ℝ × ℝ)) =
      fun q : ℝ × ℝ ↦ ((0 : ℝ), -2 * q.2) := funext lorentzGrad_minkowskiMetric2_snd_sq
  have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ ((0 : ℝ), -2 * q.2))
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod ((-2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hasFDerivAt_const (0 : ℝ) p).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul (-2))
  rw [hfun, hd.fderiv]
  norm_num

/-- **Travelling-wave (null) witness** on 2D Minkowski space: `□ ((x - t)²) = 0`. -/
theorem dalembertian_minkowskiMetric2_sub_sq (p : ℝ × ℝ) :
    minkowskiMetric2.dalembertian (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ 2) p = 0 := by
  have hu : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ 2) := (contDiff_fst.sub contDiff_snd).pow 2
  have hgrad (q : ℝ × ℝ) :
      (lorentzGrad minkowskiMetric2 (fun r : ℝ × ℝ ↦ (r.1 - r.2) ^ 2) q : ℝ × ℝ) =
        (2 * (q.1 - q.2), 2 * (q.1 - q.2)) := by
    have hd : HasFDerivAt (fun r : ℝ × ℝ ↦ (r.1 - r.2) ^ 2)
        ((2 * (q.1 - q.2)) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
      simpa using ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).sub
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))).pow 2
    rw [lorentzGrad_minkowskiMetric2, hd.fderiv]
    apply Prod.ext <;> simp
  rw [dalembertian_minkowskiMetric2 hu p]
  have hfun : (fun q : ℝ × ℝ ↦
        (lorentzGrad minkowskiMetric2 (fun r : ℝ × ℝ ↦ (r.1 - r.2) ^ 2) q : ℝ × ℝ)) =
      fun q : ℝ × ℝ ↦ (2 * (q.1 - q.2), 2 * (q.1 - q.2)) := funext hgrad
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ 2 * (q.1 - q.2))
      ((2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sub
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))).const_mul 2
  rw [hfun, (h1.prodMk h1).fderiv]
  norm_num

/-- **Cubic wave operator witness** on 2D Minkowski space: on the travelling wave `(x - t)²`,
the linear part cancels and `(□ + u³)((x - t)²) = (x - t)⁶`. -/
theorem cubicWaveOp_minkowskiMetric2_sub_sq (p : ℝ × ℝ) :
    cubicWaveOp minkowskiMetric2 (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ 2) p = (p.1 - p.2) ^ 6 := by
  rw [cubicWaveOp_apply, dalembertian_minkowskiMetric2_sub_sq, zero_add]
  ring

end MinkowskiWitnesses

end PseudoRiemannian

end
