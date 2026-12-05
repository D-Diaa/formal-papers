/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BarrierLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Second-Order Elliptic Operators on Riemannian Manifolds

Intrinsic second-order differential operators `P u = -\mathrm{tr}(A \circ \nabla^2 u) + du(b)`
on a Riemannian manifold `(M, g)` modeled on `E` via `I : ModelWithCorners ℝ E H`.

## Main declarations
* `Manifold.SecondOrderEllipticOp`, `mk_diffusion`, `mk_drift`: operator `(A, b)`.
* `SecondOrderEllipticOp.apply`, `apply_def`, `apply_const`, `apply_zero`, `apply_add`,
  `apply_sub`, `apply_smul_fun`, `apply_neg`, `apply_congr_of_eventuallyEq`: pointwise action.
* `SecondOrderEllipticOp.diffusionInner`, `diffusionInner_def`, `apply_comp`, `apply_mul`,
  `apply_sqrt`, `apply_log`: diffusion pairing and nonlinear/chain formulas.
* `Manifold.negLaplacian`, `smulFun`, `doobTransform`, `skewProd`: standard operators.
* `Manifold.IsEllipticOp`, `chartTrivDiffusion`, `chartTrivDrift`,
  `IsLocallyHolderEllipticOp`, `IsSymmetricOp`: ellipticity, Hölder regularity, and symmetry.
* `Manifold.chartDiffusionMatrix`, `chartOperatorDrift`, `posDef_chartDiffusionMatrix`,
  `continuousOn_chartDiffusionMatrix_entry`, `continuousOn_chartOperatorDrift`,
  `apply_eq_neg_nondivergence_coordFromEuc`: coordinate non-divergence form.
* `Manifold.invDiffusionMetric`, `negLaplacian_rescale_finrank_two`: `g_A` and 2D scaling.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Metric Module
  Riemannian.Tensor Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace Topology

namespace Manifold

/-! ### 1. Second-order elliptic operators and pointwise application -/

section Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- A second-order differential operator on `M`, given by diffusion `A(x) : T_x M →L[ℝ] T_x M`
and drift `b(x) ∈ T_x M`. -/
@[ext] structure SecondOrderEllipticOp where
  /-- The diffusion endomorphism field `A(x) : T_x M →L[ℝ] T_x M`. -/
  diffusion : (x : M) → (TangentSpace I x →L[ℝ] TangentSpace I x)
  /-- The drift vector field `b(x) ∈ T_x M`. -/
  drift : (x : M) → TangentSpace I x

variable {I M}

@[simp] theorem SecondOrderEllipticOp.mk_diffusion
    (A : (x : M) → (TangentSpace I x →L[ℝ] TangentSpace I x)) (b : (x : M) → TangentSpace I x) :
    (SecondOrderEllipticOp.mk (I := I) (M := M) A b).diffusion = A := rfl

@[simp] theorem SecondOrderEllipticOp.mk_drift
    (A : (x : M) → (TangentSpace I x →L[ℝ] TangentSpace I x)) (b : (x : M) → TangentSpace I x) :
    (SecondOrderEllipticOp.mk (I := I) (M := M) A b).drift = b := rfl

end Core

private theorem eventually_mdifferentiableAt_of_c2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) u y := by
  filter_upwards [(TauCeti.isOpen_setOfPred_contMDiffAt (I := I) (I' := 𝓘(ℝ)) (n := 2)
    (f := u) (by simp)).mem_nhds hu] with y hy
  exact hy.mdifferentiableAt two_ne_zero

private theorem mdifferentiableAt_mgradient_of_c2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) : MDiffAt (T% (mgradient I u)) x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  exact (contMDiffAt_mgradient (I := I) (n := 1)
    (by simpa only [one_add_one_eq_two] using hu)).mdifferentiableAt one_ne_zero

section Apply

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section DiffusionInner

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The diffusion bilinear pairing `⟪P.diffusion x v, w⟫` on `T_x M`. -/
def SecondOrderEllipticOp.diffusionInner (P : SecondOrderEllipticOp I M) (x : M)
    (v w : TangentSpace I x) : ℝ := inner ℝ (P.diffusion x v) w

/-- Unfolding identity for `SecondOrderEllipticOp.diffusionInner`. -/
theorem SecondOrderEllipticOp.diffusionInner_def (P : SecondOrderEllipticOp I M) (x : M)
    (v w : TangentSpace I x) : P.diffusionInner I x v w = inner ℝ (P.diffusion x v) w := by
  rw [diffusionInner]

/-- Symmetry of `diffusionInner` when `P.diffusion x` is self-adjoint. -/
theorem SecondOrderEllipticOp.diffusionInner_symm_of_isSelfAdjoint [FiniteDimensional ℝ E]
    (P : SecondOrderEllipticOp I M) {x : M} (hsa : IsSelfAdjoint (P.diffusion x))
    (v w : TangentSpace I x) : P.diffusionInner I x v w = P.diffusionInner I x w v := by
  rw [diffusionInner_def, diffusionInner_def, real_inner_comm,
    ← ContinuousLinearMap.adjoint_inner_right, hsa.adjoint_eq]

end DiffusionInner

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- Pointwise action `(P u)(x) = -\mathrm{tr}(A_x \circ \nabla(\nabla u)_x) + du_x(b_x)`. -/
def SecondOrderEllipticOp.apply (P : SecondOrderEllipticOp I M) (u : M → ℝ) (x : M) : ℝ :=
  -LinearMap.trace ℝ (TangentSpace I x)
    ((P.diffusion x).comp (leviCivitaConnection I M (mgradient I u) x)).toLinearMap +
    mvfderiv I u x (P.drift x)

/-- Unfolding identity for `SecondOrderEllipticOp.apply`. -/
theorem SecondOrderEllipticOp.apply_def (P : SecondOrderEllipticOp I M) (u : M → ℝ) (x : M) :
    P.apply I u x = -LinearMap.trace ℝ (TangentSpace I x)
      ((P.diffusion x).comp (leviCivitaConnection I M (mgradient I u) x)).toLinearMap +
      mvfderiv I u x (P.drift x) := by rw [apply]

private theorem trace_clm_comp_smulRight {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V →L[ℝ] V) (φ : V →L[ℝ] ℝ) (w : V) :
    LinearMap.trace ℝ V (A.comp (φ.smulRight w)).toLinearMap = φ (A w) := by
  rw [show (A.comp (φ.smulRight w)).toLinearMap = φ.toLinearMap.smulRight (A w) by ext v; simp,
    LinearMap.trace_smulRight]; rfl

/-- A second-order differential operator annihilates constant functions. -/
@[simp] theorem SecondOrderEllipticOp.apply_const (P : SecondOrderEllipticOp I M) (c : ℝ)
    (x : M) : P.apply I (fun _ : M ↦ c) x = 0 := by
  rw [apply_def, mgradient_const, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero]
  simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.toLinearMap_zero, map_zero,
    neg_zero, mvfderiv_const, zero_apply, add_zero]

@[simp] theorem SecondOrderEllipticOp.apply_zero (P : SecondOrderEllipticOp I M) (x : M) :
    P.apply I (0 : M → ℝ) x = 0 := P.apply_const 0 x

/-- `P.apply` depends only on the germ of `u` at `x` when `u` is `C²` at `x`. -/
theorem SecondOrderEllipticOp.apply_congr_of_eventuallyEq (P : SecondOrderEllipticOp I M)
    {u v : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) (huv : u =ᶠ[𝓝 x] v) :
    P.apply I u x = P.apply I v x := by
  have hgrad_ev : mgradient I u =ᶠ[𝓝 x] mgradient I v := by
    filter_upwards [huv.eventuallyEq_nhds] with y hy
    rw [mgradient_def, mgradient_def, hy.mvfderiv_eq]
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (mdifferentiableAt_mgradient_of_c2 hu)
    (mdifferentiableAt_mgradient_of_c2 (hu.congr_of_eventuallyEq huv.symm))
    Filter.univ_mem hgrad_ev
  rw [apply_def, apply_def, hcov, huv.mvfderiv_eq]

/-- Additivity of `P.apply` on `C²` functions at `x`. -/
theorem SecondOrderEllipticOp.apply_add (P : SecondOrderEllipticOp I M)
    {u v : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) (hv : ContMDiffAt I 𝓘(ℝ) 2 v x) :
    P.apply I (u + v) x = P.apply I u x + P.apply I v x := by
  have hgu := mdifferentiableAt_mgradient_of_c2 hu
  have hgv := mdifferentiableAt_mgradient_of_c2 hv
  have hgrad_ev : mgradient I (u + v) =ᶠ[𝓝 x] mgradient I u + mgradient I v := by
    filter_upwards [eventually_mdifferentiableAt_of_c2 hu,
      eventually_mdifferentiableAt_of_c2 hv] with y huy hvy
    rw [mgradient_def, Pi.add_apply, mgradient_def, mgradient_def, mvfderiv_add huy hvy, map_add]
  have hcov : leviCivitaConnection I M (mgradient I (u + v)) x =
      leviCivitaConnection I M (mgradient I u) x +
        leviCivitaConnection I M (mgradient I v) x := by
    rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (mdifferentiableAt_mgradient_of_c2 (hu.add hv))
      (mdifferentiableAt_add_section hgu hgv) Filter.univ_mem hgrad_ev]
    exact (leviCivitaConnection I M).isCovariantDerivativeOnUniv.add hgu hgv
  rw [apply_def, apply_def, apply_def, hcov, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.toLinearMap_add, map_add,
    mvfderiv_add (hu.mdifferentiableAt two_ne_zero) (hv.mdifferentiableAt two_ne_zero),
    add_apply]; ring

/-- Scalar homogeneity of `P.apply` on a `C²` function at `x`. -/
theorem SecondOrderEllipticOp.apply_smul_fun (P : SecondOrderEllipticOp I M) (c : ℝ)
    {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    P.apply I (c • u) x = c * P.apply I u x := by
  have hcov : leviCivitaConnection I M (mgradient I (c • u)) x =
      c • leviCivitaConnection I M (mgradient I u) x := by
    rw [mgradient_smul]
    exact (leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const c
      (mdifferentiableAt_mgradient_of_c2 hu)
  rw [apply_def, apply_def, hcov, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, mvfderiv_const_smul_field,
    smul_apply, smul_eq_mul]; ring

/-- Negation rule for `P.apply` on a `C²` function at `x`. -/
theorem SecondOrderEllipticOp.apply_neg (P : SecondOrderEllipticOp I M)
    {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    P.apply I (-u) x = -P.apply I u x := by
  rw [← neg_one_smul ℝ u, P.apply_smul_fun (-1) hu, neg_one_mul]

/-- Difference rule for `P.apply` on `C²` functions at `x`. -/
theorem SecondOrderEllipticOp.apply_sub (P : SecondOrderEllipticOp I M)
    {u v : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) (hv : ContMDiffAt I 𝓘(ℝ) 2 v x) :
    P.apply I (u - v) x = P.apply I u x - P.apply I v x := by
  have hv' : ContMDiffAt I 𝓘(ℝ) 2 (-v) x := hv.neg
  rw [sub_eq_add_neg, P.apply_add hu hv', P.apply_neg hv, sub_eq_add_neg]

/-- **Chain rule for `SecondOrderEllipticOp.apply`.** -/
theorem SecondOrderEllipticOp.apply_comp (P : SecondOrderEllipticOp I M)
    {h : ℝ → ℝ} {f : M → ℝ} {x : M}
    (hh : ContDiffAt ℝ 2 h (f x)) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    P.apply I (h ∘ f) x =
      deriv h (f x) * P.apply I f x -
        deriv (deriv h) (f x) * P.diffusionInner I x (mgradient I f x) (mgradient I f x) := by
  have hf_diff := hf.mdifferentiableAt two_ne_zero
  have hh_ev : ∀ᶠ t in 𝓝 (f x), DifferentiableAt ℝ h t :=
    (hh.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt two_ne_zero
  have hgrad_ev : mgradient I (h ∘ f) =ᶠ[𝓝 x] (deriv h ∘ f) • mgradient I f := by
    filter_upwards [hf.continuousAt.eventually hh_ev,
      eventually_mdifferentiableAt_of_c2 hf] with y hhy hfy
    exact mgradient_comp_deriv hhy hfy
  have hdh_diff : DifferentiableAt ℝ (deriv h) (f x) :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  have hgf := mdifferentiableAt_mgradient_of_c2 hf
  have hdg_md : MDifferentiableAt I 𝓘(ℝ) (deriv h ∘ f) x :=
    hdh_diff.mdifferentiableAt.comp x hf_diff
  have hcov : leviCivitaConnection I M (mgradient I (h ∘ f)) x =
      deriv h (f x) • leviCivitaConnection I M (mgradient I f) x +
        (mvfderiv I (deriv h ∘ f) x).smulRight (mgradient I f x) := by
    rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (mdifferentiableAt_mgradient_of_c2 (hh.contMDiffAt.comp x hf))
      (MDifferentiableAt.smul_section hdg_md hgf) Filter.univ_mem hgrad_ev]
    exact (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz hgf hdg_md
  rw [apply_def, hcov, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add, map_smul,
    smul_eq_mul, trace_clm_comp_smulRight,
    mvfderiv_comp_apply_of_differentiableAt hdh_diff hf_diff, fderiv_eq_smul_deriv, smul_eq_mul,
    ← inner_mgradient_right, diffusionInner_def, mul_comm _ (deriv (deriv h) (f x)),
    mvfderiv_comp_apply_of_differentiableAt (hh.differentiableAt two_ne_zero) hf_diff,
    fderiv_eq_smul_deriv, smul_eq_mul, mul_comm _ (deriv h (f x)), apply_def]; ring

/-- **Product rule for `SecondOrderEllipticOp.apply`.** -/
theorem SecondOrderEllipticOp.apply_mul (P : SecondOrderEllipticOp I M)
    {f g : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    P.apply I (f * g) x =
      f x * P.apply I g x + g x * P.apply I f x -
        (P.diffusionInner I x (mgradient I f x) (mgradient I g x) +
          P.diffusionInner I x (mgradient I g x) (mgradient I f x)) := by
  have hfx := hf.mdifferentiableAt two_ne_zero; have hgx := hg.mdifferentiableAt two_ne_zero
  have hgf := mdifferentiableAt_mgradient_of_c2 hf; have hgg := mdifferentiableAt_mgradient_of_c2 hg
  have hgrad_ev : mgradient I (f * g) =ᶠ[𝓝 x] f • mgradient I g + g • mgradient I f := by
    filter_upwards [eventually_mdifferentiableAt_of_c2 hf,
      eventually_mdifferentiableAt_of_c2 hg] with y hfy hgy
    apply @ext_inner_right ℝ (TangentSpace I y); intro v
    rw [inner_mgradient, mvfderiv_mul hfy hgy]
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply', inner_add_left,
      real_inner_smul_left, inner_mgradient]
  have hcov : leviCivitaConnection I M (mgradient I (f * g)) x =
      (f x • leviCivitaConnection I M (mgradient I g) x +
        (mvfderiv I f x).smulRight (mgradient I g x)) +
      (g x • leviCivitaConnection I M (mgradient I f) x +
        (mvfderiv I g x).smulRight (mgradient I f x)) := by
    rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (mdifferentiableAt_mgradient_of_c2 (hf.mul hg))
      (mdifferentiableAt_add_section (MDifferentiableAt.smul_section hfx hgg)
        (MDifferentiableAt.smul_section hgx hgf))
      Filter.univ_mem hgrad_ev,
      (leviCivitaConnection I M).isCovariantDerivativeOnUniv.add
        (MDifferentiableAt.smul_section hfx hgg) (MDifferentiableAt.smul_section hgx hgf),
      (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz hgg hfx,
      (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz hgf hgx]
  rw [apply_def, hcov, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_add, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, trace_clm_comp_smulRight, trace_clm_comp_smulRight,
    ← inner_mgradient_right, ← inner_mgradient_right, ← diffusionInner_def, ← diffusionInner_def,
    mvfderiv_mul hfx hgx, apply_def, apply_def]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- Action of `SecondOrderEllipticOp` on `√f` at a point where `f > 0`. -/
theorem SecondOrderEllipticOp.apply_sqrt (P : SecondOrderEllipticOp I M)
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hf_pos : 0 < f x) :
    P.apply I (fun y ↦ Real.sqrt (f y)) x =
      P.apply I f x / (2 * Real.sqrt (f x)) +
        P.diffusionInner I x (mgradient I f x) (mgradient I f x) / (4 * f x * Real.sqrt (f x)) := by
  have hderiv_ev : deriv Real.sqrt =ᶠ[𝓝 (f x)] fun t ↦ (2 * Real.sqrt t)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds hf_pos] with t ht
    simpa only [one_div] using (Real.hasDerivAt_sqrt (ne_of_gt ht)).deriv
  have h2_ne : 2 * Real.sqrt (f x) ≠ 0 := (mul_pos two_pos (Real.sqrt_pos.mpr hf_pos)).ne'
  have hd_inv : HasDerivAt (fun t ↦ (2 * Real.sqrt t)⁻¹)
      (-(2 * (2 * Real.sqrt (f x))⁻¹) / (2 * Real.sqrt (f x)) ^ 2) (f x) := by
    convert ((Real.hasDerivAt_sqrt hf_pos.ne').const_mul 2).inv h2_ne using 1; simp only [one_div]
  have hderiv₂ : deriv (deriv Real.sqrt) (f x) = -(4 * f x * Real.sqrt (f x))⁻¹ := by
    rw [hderiv_ev.deriv_eq, hd_inv.deriv]
    have hsq : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hf_pos.le
    field_simp [h2_ne]; nlinarith [hsq]
  rw [show (fun y ↦ Real.sqrt (f y)) = Real.sqrt ∘ f from rfl,
    P.apply_comp (Real.contDiffAt_sqrt hf_pos.ne') hf, (Real.hasDerivAt_sqrt hf_pos.ne').deriv,
    hderiv₂]; ring

/-- Action of `SecondOrderEllipticOp` on `log ∘ f` at a point where `0 < f x`. -/
theorem SecondOrderEllipticOp.apply_log (P : SecondOrderEllipticOp I M)
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hf_pos : 0 < f x) :
    P.apply I (fun y ↦ Real.log (f y)) x =
      P.apply I f x / f x + P.diffusionInner I x (mgradient I f x) (mgradient I f x) / f x ^ 2 := by
  have hderiv₂ : deriv (deriv Real.log) (f x) = -(f x ^ 2)⁻¹ := by rw [Real.deriv_log', deriv_inv]
  rw [show (fun y ↦ Real.log (f y)) = Real.log ∘ f from rfl,
    P.apply_comp (Real.contDiffOn_log.contDiffAt (isOpen_compl_singleton.mem_nhds hf_pos.ne')) hf,
    Real.deriv_log, hderiv₂]; ring

end Apply

/-! ### 2. Constructors and operator transformations -/

section Constructors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The negative Laplace–Beltrami operator `-\Delta` on `(M, g)`. -/
def negLaplacian : SecondOrderEllipticOp I M where
  diffusion _ := .id ℝ _
  drift _ := 0

@[simp] theorem negLaplacian_diffusion (x : M) :
    (negLaplacian I M).diffusion x = .id ℝ (TangentSpace I x) := by rw [negLaplacian]

@[simp] theorem negLaplacian_drift (x : M) : (negLaplacian I M).drift x = 0 := by rw [negLaplacian]

/-- Pointwise action of `negLaplacian` equals `-laplaceBeltrami`. -/
@[simp] theorem negLaplacian_apply [FiniteDimensional ℝ E] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (u : M → ℝ) (x : M) : (negLaplacian I M).apply I u x = -laplaceBeltrami I u x := by
  rw [SecondOrderEllipticOp.apply_def, negLaplacian_diffusion, negLaplacian_drift,
    ContinuousLinearMap.id_comp, map_zero, add_zero, laplaceBeltrami_def, divergence_def]

variable {I M}

/-- Multiply a second-order operator by a scalar function `ρ : M → ℝ`. -/
def SecondOrderEllipticOp.smulFun (P : SecondOrderEllipticOp I M) (ρ : M → ℝ) :
    SecondOrderEllipticOp I M where
  diffusion x := ρ x • P.diffusion x
  drift x := ρ x • P.drift x

@[simp] theorem SecondOrderEllipticOp.smulFun_diffusion (P : SecondOrderEllipticOp I M) (ρ : M → ℝ)
    (x : M) : (P.smulFun ρ).diffusion x = ρ x • P.diffusion x := by rw [smulFun]

@[simp] theorem SecondOrderEllipticOp.smulFun_drift (P : SecondOrderEllipticOp I M) (ρ : M → ℝ)
    (x : M) : (P.smulFun ρ).drift x = ρ x • P.drift x := by rw [smulFun]

/-- Pointwise action of `P.smulFun ρ` scales `P.apply` by `ρ`. -/
@[simp] theorem SecondOrderEllipticOp.smulFun_apply [FiniteDimensional ℝ E] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (P : SecondOrderEllipticOp I M) (ρ u : M → ℝ) (x : M) :
    (P.smulFun ρ).apply I u x = ρ x * P.apply I u x := by
  rw [apply_def, apply_def, smulFun_diffusion, smulFun_drift, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, map_smul, smul_eq_mul]; ring

variable (I) in
/-- Doob `h`-transform of `P` (zero-shift `2 / 0 = 0` on `{h = 0}`), keeping `P.diffusion` and
shifting `P.drift` by `-(2 / h) • A(\nabla h)`. -/
def SecondOrderEllipticOp.doobTransform [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (P : SecondOrderEllipticOp I M) (h : M → ℝ) : SecondOrderEllipticOp I M where
  diffusion := P.diffusion
  drift x := P.drift x - (2 / h x) • P.diffusion x (mgradient I h x)

@[simp] theorem SecondOrderEllipticOp.doobTransform_diffusion [FiniteDimensional ℝ E]
    [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (P : SecondOrderEllipticOp I M) (h : M → ℝ) (x : M) :
    (P.doobTransform I h).diffusion x = P.diffusion x := by rw [doobTransform]

@[simp] theorem SecondOrderEllipticOp.doobTransform_drift [FiniteDimensional ℝ E]
    [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (P : SecondOrderEllipticOp I M) (h : M → ℝ) (x : M) :
    (P.doobTransform I h).drift x =
      P.drift x - (2 / h x) • P.diffusion x (mgradient I h x) := by rw [doobTransform]

/-- **Doob `h`-transform product identity.** -/
theorem SecondOrderEllipticOp.doobTransform_apply_mul [FiniteDimensional ℝ E] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (P : SecondOrderEllipticOp I M) {h u : M → ℝ} {x : M}
    (hsa : IsSelfAdjoint (P.diffusion x)) (hx : h x ≠ 0)
    (hh : ContMDiffAt I 𝓘(ℝ) 2 h x) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    P.apply I (h * u) x = h x * (P.doobTransform I h).apply I u x + u x * P.apply I h x := by
  have hdoob : (P.doobTransform I h).apply I u x =
      P.apply I u x - (2 / h x) * P.diffusionInner I x (mgradient I h x) (mgradient I u x) := by
    rw [apply_def, apply_def, doobTransform_diffusion, doobTransform_drift, map_sub, map_smul,
      smul_eq_mul, ← inner_mgradient_right (P.diffusion x (mgradient I h x)), diffusionInner_def]
    ring
  rw [P.apply_mul hh hu, P.diffusionInner_symm_of_isSelfAdjoint hsa (mgradient I u x),
    hdoob, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hx]; ring

end Constructors

section SkewProd

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- The skew-product second-order operator `P₁ ⊕ P₂` on `M₁ × M₂`. -/
def SecondOrderEllipticOp.skewProd (P₁ : SecondOrderEllipticOp I₁ M₁)
    (P₂ : SecondOrderEllipticOp I₂ M₂) : SecondOrderEllipticOp (I₁.prod I₂) (M₁ × M₂) where
  diffusion p := (tangentSpaceProdEquiv p).symm.toContinuousLinearMap.comp
    (((P₁.diffusion p.1).prodMap (P₂.diffusion p.2)).comp
      (tangentSpaceProdEquiv p).toContinuousLinearMap)
  drift p := (tangentSpaceProdEquiv p).symm (P₁.drift p.1, P₂.drift p.2)

theorem SecondOrderEllipticOp.skewProd_diffusion_apply (P₁ : SecondOrderEllipticOp I₁ M₁)
    (P₂ : SecondOrderEllipticOp I₂ M₂) (p : M₁ × M₂) (v : TangentSpace (I₁.prod I₂) p) :
    tangentSpaceProdEquiv p ((P₁.skewProd P₂).diffusion p v) =
      (P₁.diffusion p.1 (tangentSpaceProdEquiv p v).1,
        P₂.diffusion p.2 (tangentSpaceProdEquiv p v).2) := by
  rw [SecondOrderEllipticOp.skewProd]; exact (tangentSpaceProdEquiv p).apply_symm_apply _

/-- The drift of `P₁.skewProd P₂` splits as `(P₁.drift p.1, P₂.drift p.2)`. -/
theorem SecondOrderEllipticOp.skewProd_drift (P₁ : SecondOrderEllipticOp I₁ M₁)
    (P₂ : SecondOrderEllipticOp I₂ M₂) (p : M₁ × M₂) :
    tangentSpaceProdEquiv p ((P₁.skewProd P₂).drift p) = (P₁.drift p.1, P₂.drift p.2) := by
  rw [SecondOrderEllipticOp.skewProd]; exact (tangentSpaceProdEquiv p).apply_symm_apply _

section SkewProdApply

open scoped TauCeti

variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
  [IsManifold I₁ 2 M₁] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

omit [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)] in
private theorem mgradient_comp_fst_add_comp_snd {u₁ : M₁ → ℝ} {u₂ : M₂ → ℝ} {p : M₁ × M₂}
    (hu₁ : MDifferentiableAt I₁ 𝓘(ℝ) u₁ p.1) (hu₂ : MDifferentiableAt I₂ 𝓘(ℝ) u₂ p.2) :
    mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ u₁ q.1 + u₂ q.2) p =
      prodVectorField (mgradient I₁ u₁) (mgradient I₂ u₂) p := by
  rw [eq_comm, eq_mgradient_iff (I := I₁.prod I₂)]; intro v
  rw [inner_tangentSpace_prod, tangentSpaceProdEquiv_prodVectorField, inner_mgradient,
    inner_mgradient]
  have hf : (fun q : M₁ × M₂ ↦ u₁ q.1 + u₂ q.2) = u₁ ∘ Prod.fst + u₂ ∘ Prod.snd := rfl
  rw [hf, mvfderiv_add (hu₁.comp p mdifferentiableAt_fst) (hu₂.comp p mdifferentiableAt_snd),
    add_apply, TauCeti.mvfderiv_comp_fst_apply, TauCeti.mvfderiv_comp_snd_apply]
  simp only [tangentSpaceProdEquiv_apply]

/-- Additive splitting of `P₁.skewProd P₂` on separated sums `u₁(x₁) + u₂(x₂)`. -/
theorem SecondOrderEllipticOp.skewProd_apply_add (P₁ : SecondOrderEllipticOp I₁ M₁)
    (P₂ : SecondOrderEllipticOp I₂ M₂) {u₁ : M₁ → ℝ} {u₂ : M₂ → ℝ} {p : M₁ × M₂}
    (hu₁ : ContMDiffAt I₁ 𝓘(ℝ) 2 u₁ p.1) (hu₂ : ContMDiffAt I₂ 𝓘(ℝ) 2 u₂ p.2) :
    (P₁.skewProd P₂).apply (I₁.prod I₂) (fun q ↦ u₁ q.1 + u₂ q.2) p =
      P₁.apply I₁ u₁ p.1 + P₂.apply I₂ u₂ p.2 := by
  have hgrad_ev : mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ u₁ q.1 + u₂ q.2) =ᶠ[𝓝 p]
      prodVectorField (mgradient I₁ u₁) (mgradient I₂ u₂) := by
    filter_upwards [continuousAt_fst.eventually (eventually_mdifferentiableAt_of_c2 hu₁),
      continuousAt_snd.eventually (eventually_mdifferentiableAt_of_c2 hu₂)] with q hq₁ hq₂
    exact mgradient_comp_fst_add_comp_snd hq₁ hq₂
  have hgu₁ := mdifferentiableAt_mgradient_of_c2 hu₁
  have hgu₂ := mdifferentiableAt_mgradient_of_c2 hu₂
  have hcov_eq := (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)).isCovariantDerivativeOnUniv
    |>.congr_of_eventuallyEq
    (mdifferentiableAt_mgradient_of_c2
      ((hu₁.comp p contMDiffAt_fst).add (hu₂.comp p contMDiffAt_snd)))
    (mdifferentiableAt_prodVectorField hgu₁ hgu₂) Filter.univ_mem hgrad_ev
  change leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)
      (mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ u₁ q.1 + u₂ q.2)) p =
    leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)
      (prodVectorField (mgradient I₁ u₁) (mgradient I₂ u₂)) p at hcov_eq
  let e := tangentSpaceProdEquiv (I := I₁) (J := I₂) p
  let A₁ := ((P₁.diffusion p.1).comp (leviCivitaConnection I₁ M₁ (mgradient I₁ u₁) p.1)).toLinearMap
  let A₂ := ((P₂.diffusion p.2).comp (leviCivitaConnection I₂ M₂ (mgradient I₂ u₂) p.2)).toLinearMap
  have hconj : (((P₁.skewProd P₂).diffusion p).comp (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂)
        (prodVectorField (mgradient I₁ u₁) (mgradient I₂ u₂)) p)).toLinearMap =
      e.toLinearEquiv.symm.conj (A₁.prodMap A₂) := by
    ext v; apply e.injective
    have hsplit := tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hgu₁ hgu₂ v
    simp only [e, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      skewProd_diffusion_apply, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
      ContinuousLinearEquiv.coe_toLinearEquiv, LinearMap.prodMap_apply, A₁, A₂]
    change _ = e.toLinearEquiv (e.toLinearEquiv.symm _); rw [LinearEquiv.apply_symm_apply]
    exact Prod.ext (congrArg (P₁.diffusion p.1) (congrArg Prod.fst hsplit))
      (congrArg (P₂.diffusion p.2) (congrArg Prod.snd hsplit))
  have hdrift_eq : (P₁.skewProd P₂).drift p =
      (tangentSpaceProdEquiv p).symm (P₁.drift p.1, P₂.drift p.2) := by
    rw [← skewProd_drift, ContinuousLinearEquiv.symm_apply_apply]
  have hdrift : mvfderiv (I₁.prod I₂) (fun q : M₁ × M₂ ↦ u₁ q.1 + u₂ q.2) p
      ((P₁.skewProd P₂).drift p) =
      mvfderiv I₁ u₁ p.1 (P₁.drift p.1) + mvfderiv I₂ u₂ p.2 (P₂.drift p.2) := by
    rw [show (fun q : M₁ × M₂ ↦ u₁ q.1 + u₂ q.2) = u₁ ∘ Prod.fst + u₂ ∘ Prod.snd from rfl,
      mvfderiv_add ((hu₁.mdifferentiableAt two_ne_zero).comp p mdifferentiableAt_fst)
        ((hu₂.mdifferentiableAt two_ne_zero).comp p mdifferentiableAt_snd),
      add_apply, TauCeti.mvfderiv_comp_fst_apply, TauCeti.mvfderiv_comp_snd_apply,
      hdrift_eq, tangentSpaceProdEquiv_symm_apply]
  rw [apply_def, hcov_eq, hconj, LinearMap.trace_conj', LinearMap.trace_prodMap', hdrift,
    apply_def, apply_def]; ring

/-- Multiplicative splitting of `P₁.skewProd P₂` on separated products `u₁(x₁) * u₂(x₂)`. -/
theorem SecondOrderEllipticOp.skewProd_apply_mul (P₁ : SecondOrderEllipticOp I₁ M₁)
    (P₂ : SecondOrderEllipticOp I₂ M₂) {u₁ : M₁ → ℝ} {u₂ : M₂ → ℝ} {p : M₁ × M₂}
    (hu₁ : ContMDiffAt I₁ 𝓘(ℝ) 2 u₁ p.1) (hu₂ : ContMDiffAt I₂ 𝓘(ℝ) 2 u₂ p.2) :
    (P₁.skewProd P₂).apply (I₁.prod I₂) (fun q ↦ u₁ q.1 * u₂ q.2) p =
      u₁ p.1 * P₂.apply I₂ u₂ p.2 + u₂ p.2 * P₁.apply I₁ u₁ p.1 := by
  have h1_eq : (u₁ ∘ Prod.fst : M₁ × M₂ → ℝ) = fun q ↦ u₁ q.1 + 0 := by ext; simp
  have h2_eq : (u₂ ∘ Prod.snd : M₁ × M₂ → ℝ) = fun q ↦ 0 + u₂ q.2 := by ext; simp
  have h1 : (P₁.skewProd P₂).apply (I₁.prod I₂) (u₁ ∘ Prod.fst) p = P₁.apply I₁ u₁ p.1 := by
    rw [h1_eq]; simpa only [apply_const, add_zero] using
      P₁.skewProd_apply_add P₂ (u₁ := u₁) (u₂ := fun _ ↦ 0) hu₁ contMDiffAt_const
  have h2 : (P₁.skewProd P₂).apply (I₁.prod I₂) (u₂ ∘ Prod.snd) p = P₂.apply I₂ u₂ p.2 := by
    rw [h2_eq]; simpa only [apply_const, zero_add] using
      P₁.skewProd_apply_add P₂ (u₁ := fun _ ↦ 0) (u₂ := u₂) contMDiffAt_const hu₂
  have hg1 : mgradient (I₁.prod I₂) (u₁ ∘ Prod.fst) p =
      (tangentSpaceProdEquiv p).symm (mgradient I₁ u₁ p.1, 0) := by
    apply (tangentSpaceProdEquiv p).injective
    rw [h1_eq, mgradient_comp_fst_add_comp_snd (I₁ := I₁) (I₂ := I₂) (u₁ := u₁)
        (u₂ := fun _ : M₂ ↦ (0 : ℝ)) (hu₁.mdifferentiableAt two_ne_zero) mdifferentiableAt_const,
      tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply]
    simp [mgradient_const]
  have hg2 : mgradient (I₁.prod I₂) (u₂ ∘ Prod.snd) p =
      (tangentSpaceProdEquiv p).symm (0, mgradient I₂ u₂ p.2) := by
    apply (tangentSpaceProdEquiv p).injective
    rw [h2_eq, mgradient_comp_fst_add_comp_snd (I₁ := I₁) (I₂ := I₂)
        (u₁ := fun _ : M₁ ↦ (0 : ℝ)) (u₂ := u₂)
        mdifferentiableAt_const (hu₂.mdifferentiableAt two_ne_zero),
      tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply]
    simp [mgradient_const]
  rw [show (fun q : M₁ × M₂ ↦ u₁ q.1 * u₂ q.2) = (u₁ ∘ Prod.fst) * (u₂ ∘ Prod.snd) from rfl,
    (P₁.skewProd P₂).apply_mul (hu₁.comp p contMDiffAt_fst) (hu₂.comp p contMDiffAt_snd), h1, h2,
    SecondOrderEllipticOp.diffusionInner_def, SecondOrderEllipticOp.diffusionInner_def, hg1, hg2,
    inner_tangentSpace_prod, inner_tangentSpace_prod,
    SecondOrderEllipticOp.skewProd_diffusion_apply,
    SecondOrderEllipticOp.skewProd_diffusion_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]; simp

end SkewProdApply

end SkewProd

/-! ### 3. Ellipticity, local Hölder continuity in charts, and symmetry -/

section Ellipticity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A second-order operator `P` is elliptic if `P.diffusion x` is everywhere self-adjoint and
strictly positive definite with respect to the Riemannian metric. -/
def IsEllipticOp (P : SecondOrderEllipticOp I M) : Prop :=
  ∀ x, IsSelfAdjoint (P.diffusion x) ∧
    ∀ v : TangentSpace I x, v ≠ 0 → 0 < P.diffusionInner I x v v

variable {I}

theorem isEllipticOp_def (P : SecondOrderEllipticOp I M) :
    IsEllipticOp I P ↔ ∀ x, IsSelfAdjoint (P.diffusion x) ∧
      ∀ v : TangentSpace I x, v ≠ 0 → 0 < P.diffusionInner I x v v := Iff.rfl

theorem isEllipticOp_iff (P : SecondOrderEllipticOp I M) :
    IsEllipticOp I P ↔ ∀ x, IsSelfAdjoint (P.diffusion x) ∧
      ∀ v : TangentSpace I x, v ≠ 0 → 0 < P.diffusionInner I x v v := Iff.rfl

/-- Fiberwise self-adjointness of an elliptic operator. -/
theorem IsEllipticOp.isSelfAdjoint {P : SecondOrderEllipticOp I M} (hP : IsEllipticOp I P)
    (x : M) : IsSelfAdjoint (P.diffusion x) := (hP x).1

/-- Strict positivity of `diffusionInner` on nonzero tangent vectors. -/
theorem IsEllipticOp.diffusionInner_pos {P : SecondOrderEllipticOp I M} (hP : IsEllipticOp I P)
    {x : M} {v : TangentSpace I x} (hv : v ≠ 0) : 0 < P.diffusionInner I x v v := (hP x).2 v hv

/-- Nonnegativity of `diffusionInner` on arbitrary tangent vectors. -/
theorem IsEllipticOp.diffusionInner_nonneg {P : SecondOrderEllipticOp I M} (hP : IsEllipticOp I P)
    (x : M) (v : TangentSpace I x) : 0 ≤ P.diffusionInner I x v v := by
  by_cases hv : v = 0
  · subst hv; simp [SecondOrderEllipticOp.diffusionInner_def]
  · exact (hP.diffusionInner_pos hv).le

/-- The negative Laplace–Beltrami operator is elliptic. -/
theorem isEllipticOp_negLaplacian : IsEllipticOp I (negLaplacian I M) := fun _ ↦
  ⟨by rw [negLaplacian_diffusion, ContinuousLinearMap.isSelfAdjoint_iff']
      exact ContinuousLinearMap.adjoint_id,
    fun v hv ↦ by simp [SecondOrderEllipticOp.diffusionInner_def, hv]⟩

/-- Positive scalar multiplication preserves `IsEllipticOp`. -/
theorem IsEllipticOp.smulFun {P : SecondOrderEllipticOp I M} (hP : IsEllipticOp I P)
    {ρ : M → ℝ} (hρ : ∀ x, 0 < ρ x) : IsEllipticOp I (P.smulFun ρ) := fun x ↦
  ⟨by rw [SecondOrderEllipticOp.smulFun_diffusion]; exact (IsSelfAdjoint.all (ρ x)).smul (hP x).1,
    fun v hv ↦ by
      simp only [SecondOrderEllipticOp.diffusionInner_def, SecondOrderEllipticOp.smulFun_diffusion,
        smul_apply, real_inner_smul_left]; exact mul_pos (hρ x) ((hP x).2 v hv)⟩

/-- The Doob `h`-transform preserves `IsEllipticOp` for any `h : M → ℝ` (keeping `P.diffusion`
unchanged, with the drift shift extended across `{h = 0}` via `2 / 0 = 0`). -/
theorem IsEllipticOp.doobTransform [IsManifold I 1 M] {P : SecondOrderEllipticOp I M}
    (hP : IsEllipticOp I P) (h : M → ℝ) : IsEllipticOp I (P.doobTransform I h) :=
  fun x ↦ ⟨(hP x).1, fun v hv ↦ (hP x).2 v hv⟩

section SkewProdElliptic

open scoped TauCeti

/-- The skew product of two elliptic operators is elliptic. -/
theorem IsEllipticOp.skewProd
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    {P₁ : SecondOrderEllipticOp I₁ M₁} {P₂ : SecondOrderEllipticOp I₂ M₂}
    (hP₁ : IsEllipticOp I₁ P₁) (hP₂ : IsEllipticOp I₂ P₂) :
    IsEllipticOp (I₁.prod I₂) (P₁.skewProd P₂) := fun p ↦ ⟨by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro v w; simp only [inner_tangentSpace_prod, SecondOrderEllipticOp.skewProd_diffusion_apply]
  exact congrArg₂ (· + ·) ((hP₁.isSelfAdjoint p.1).isSymmetric _ _)
    ((hP₂.isSelfAdjoint p.2).isSymmetric _ _), fun v hv ↦ by
  rw [SecondOrderEllipticOp.diffusionInner_def, inner_tangentSpace_prod,
    SecondOrderEllipticOp.skewProd_diffusion_apply]
  set v₁ := (tangentSpaceProdEquiv p v).1; set v₂ := (tangentSpaceProdEquiv p v).2
  have hne : v₁ ≠ 0 ∨ v₂ ≠ 0 := by_contra fun h0 ↦ by
    push Not at h0
    exact hv ((tangentSpaceProdEquiv p).injective (by rw [map_zero]; exact Prod.ext h0.1 h0.2))
  rcases hne with hv₁ | hv₂
  · exact add_pos_of_pos_of_nonneg (hP₁.diffusionInner_pos hv₁) (hP₂.diffusionInner_nonneg p.2 v₂)
  · exact add_pos_of_nonneg_of_pos (hP₁.diffusionInner_nonneg p.1 v₁) (hP₂.diffusionInner_pos hv₂)⟩

end SkewProdElliptic

end Ellipticity

section ChartTrivAndHolder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Diffusion endomorphism of `P` read in the chart and tangent trivialization at `α`. -/
def chartTrivDiffusion (P : SecondOrderEllipticOp I M) (α : M) (z : E) : E →L[ℝ] E :=
  let e := trivializationAt E (TangentSpace I) α; let x := (extChartAt I α).symm z
  (e.continuousLinearMapAt ℝ x).comp ((P.diffusion x).comp (e.symmL ℝ x))

/-- Drift vector of `P` read in the chart and tangent trivialization at `α`. -/
def chartTrivDrift (P : SecondOrderEllipticOp I M) (α : M) (z : E) : E :=
  let e := trivializationAt E (TangentSpace I) α; let x := (extChartAt I α).symm z
  e.continuousLinearMapAt ℝ x (P.drift x)

variable {I}

theorem chartTrivDiffusion_def (P : SecondOrderEllipticOp I M) (α : M) (z : E) :
    chartTrivDiffusion I P α z = ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
      ((extChartAt I α).symm z)).comp ((P.diffusion ((extChartAt I α).symm z)).comp
      ((trivializationAt E (TangentSpace I) α).symmL ℝ ((extChartAt I α).symm z))) := by
  rw [chartTrivDiffusion]

theorem chartTrivDrift_def (P : SecondOrderEllipticOp I M) (α : M) (z : E) :
    chartTrivDrift I P α z = (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
      ((extChartAt I α).symm z) (P.drift ((extChartAt I α).symm z)) := by rw [chartTrivDrift]

variable (I) in
/-- An operator `P` is locally Hölder elliptic if it is elliptic and its trivialized chart
coefficients are locally Hölder continuous with positive exponent `αexp ∈ (0, 1]`. -/
def IsLocallyHolderEllipticOp [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (P : SecondOrderEllipticOp I M) : Prop :=
  IsEllipticOp I P ∧ ∀ α : M, ∀ z₀ ∈ (extChartAt I α).target,
    ∃ r > 0, closedBall z₀ r ⊆ (extChartAt I α).target ∧
      ∃ H αexp : ℝ≥0, 0 < αexp ∧ αexp ≤ 1 ∧
        HolderOnWith H αexp (chartTrivDiffusion I P α) (closedBall z₀ r) ∧
        HolderOnWith H αexp (chartTrivDrift I P α) (closedBall z₀ r)

theorem isLocallyHolderEllipticOp_def [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (P : SecondOrderEllipticOp I M) :
    IsLocallyHolderEllipticOp I P ↔ IsEllipticOp I P ∧ ∀ α : M, ∀ z₀ ∈ (extChartAt I α).target,
      ∃ r > 0, closedBall z₀ r ⊆ (extChartAt I α).target ∧
        ∃ H αexp : ℝ≥0, 0 < αexp ∧ αexp ≤ 1 ∧
          HolderOnWith H αexp (chartTrivDiffusion I P α) (closedBall z₀ r) ∧
          HolderOnWith H αexp (chartTrivDrift I P α) (closedBall z₀ r) := Iff.rfl

theorem isLocallyHolderEllipticOp_iff [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (P : SecondOrderEllipticOp I M) :
    IsLocallyHolderEllipticOp I P ↔ IsEllipticOp I P ∧ ∀ α : M, ∀ z₀ ∈ (extChartAt I α).target,
      ∃ r > 0, closedBall z₀ r ⊆ (extChartAt I α).target ∧
        ∃ H αexp : ℝ≥0, 0 < αexp ∧ αexp ≤ 1 ∧
          HolderOnWith H αexp (chartTrivDiffusion I P α) (closedBall z₀ r) ∧
          HolderOnWith H αexp (chartTrivDrift I P α) (closedBall z₀ r) := Iff.rfl

/-- Trivialized chart diffusion of a locally Hölder elliptic operator is continuous. -/
theorem IsLocallyHolderEllipticOp.continuousOn_chartTrivDiffusion [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {P : SecondOrderEllipticOp I M} (hP : IsLocallyHolderEllipticOp I P) (α : M) :
    ContinuousOn (chartTrivDiffusion I P α) (extChartAt I α).target := fun z₀ hz₀ ↦ by
  obtain ⟨r, hr, _, _, αexp, hα_pos, _, hdiff, _⟩ := hP.2 α z₀ hz₀
  exact ((HolderOnWith.continuousOn hdiff hα_pos).continuousAt
    (closedBall_mem_nhds z₀ hr)).continuousWithinAt

/-- Trivialized chart drift of a locally Hölder elliptic operator is continuous. -/
theorem IsLocallyHolderEllipticOp.continuousOn_chartTrivDrift [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {P : SecondOrderEllipticOp I M} (hP : IsLocallyHolderEllipticOp I P) (α : M) :
    ContinuousOn (chartTrivDrift I P α) (extChartAt I α).target := fun z₀ hz₀ ↦ by
  obtain ⟨r, hr, _, _, αexp, hα_pos, _, _, hdrift⟩ := hP.2 α z₀ hz₀
  exact ((HolderOnWith.continuousOn hdrift hα_pos).continuousAt
    (closedBall_mem_nhds z₀ hr)).continuousWithinAt

private theorem holderOnWith_congr {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {C r : ℝ≥0} {f g : X → Y} {s : Set X} (hf : HolderOnWith C r f s)
    (hfg : ∀ x ∈ s, f x = g x) : HolderOnWith C r g s := fun x hx y hy ↦ by
  rw [← hfg x hx, ← hfg y hy]; exact hf x hx y hy

private theorem holderOnWith_closedBall_lower {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {C a b : ℝ≥0} {g : X → Y} {c : X} {r : ℝ} (hr : 0 ≤ r)
    (hg : HolderOnWith C a g (closedBall c r)) (hba : b ≤ a) :
    ∃ C' : ℝ≥0, HolderOnWith C' b g (closedBall c r) := by
  refine ⟨C * (2 * r.toNNReal) ^ (a - b : ℝ),
    hg.of_le (D := 2 * r.toNNReal) (fun x hx y hy ↦ ?_) hba⟩
  rw [edist_dist, two_mul]
  calc ENNReal.ofReal (dist x y) ≤ ENNReal.ofReal (r + r) := ENNReal.ofReal_le_ofReal
        ((dist_triangle x c y).trans (add_le_add (mem_closedBall.mp hx)
          (by rw [dist_comm]; exact mem_closedBall.mp hy)))
    _ = ((r.toNNReal + r.toNNReal : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_add, ENNReal.ofNNReal_toNNReal, ENNReal.ofReal_add hr hr]

private theorem exists_closedBall_holderOnWith_of_contDiffOn [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E}
    (hU : IsOpen U) {z₀ : E} (hz₀ : z₀ ∈ U) (hf : ContDiffOn ℝ 1 f U) {r₁ : ℝ}
    (hr₁ : 0 < r₁) (αexp : ℝ≥0) (hα : αexp ≤ 1) :
    ∃ r > 0, closedBall z₀ r ⊆ closedBall z₀ r₁ ∧
      ∃ C : ℝ≥0, HolderOnWith C αexp f (closedBall z₀ r) ∧
        ∀ z ∈ closedBall z₀ r, ‖f z‖ ≤ C := by
  obtain ⟨L, t, ht, hLip⟩ := (hf.contDiffAt (hU.mem_nhds hz₀)).exists_lipschitzOnWith
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp ht
  set r : ℝ := min r₁ (δ / 2); have hr_pos : 0 < r := lt_min hr₁ (half_pos hδ_pos)
  have hLip' : LipschitzOnWith L f (closedBall z₀ r) :=
    hLip.mono ((closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _)
      (half_lt_self hδ_pos))).trans hδ_sub)
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hLip'.continuousOn
  have hM' : ∀ z ∈ closedBall z₀ r, ‖f z‖ ≤ M.toNNReal := fun z hz ↦
    (hM z hz).trans (Real.le_coe_toNNReal M)
  exact ⟨r, hr_pos, closedBall_subset_closedBall (min_le_left _ _),
    max (L + 2 * M.toNNReal) M.toNNReal,
    (hLip'.holderOnWith_of_norm_le hM' hα).mono_const (le_max_left _ _),
    fun z hz ↦ (hM' z hz).trans (by exact_mod_cast le_max_right _ _)⟩

private theorem holderOnWith_norm_bound_on_closedBall [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] {C αexp : ℝ≥0} (hα : 0 < αexp)
    {f : E → F} {z₀ : E} {r : ℝ} (hf : HolderOnWith C αexp f (closedBall z₀ r)) :
    ∃ M : ℝ≥0, ∀ z ∈ closedBall z₀ r, ‖f z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn (hf.continuousOn hα)
  exact ⟨M.toNNReal, fun z hz ↦ (hM z hz).trans (Real.le_coe_toNNReal M)⟩

/-- On a boundaryless manifold, `negLaplacian` is locally Hölder elliptic. -/
theorem isLocallyHolderEllipticOp_negLaplacian [I.Boundaryless] [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    IsLocallyHolderEllipticOp I (negLaplacian I M) := by
  refine ⟨isEllipticOp_negLaplacian, fun α z₀ hz₀ ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := I) α) z₀ hz₀
  refine ⟨r / 2, half_pos hr_pos, (closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub,
    0, 1, zero_lt_one, le_rfl, ?_, ?_⟩
  · refine holderOnWith_congr ((HolderWith.const (y := ContinuousLinearMap.id ℝ E)).holderOnWith _)
      fun z hz ↦ ContinuousLinearMap.ext fun v ↦ ?_
    have hx := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet
      (((closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub) hz)
    simp only [chartTrivDiffusion_def, negLaplacian_diffusion, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    exact ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt_symmL hx v).symm
  · refine holderOnWith_congr ((HolderWith.const (y := (0 : E))).holderOnWith _) fun z _ ↦ ?_
    dsimp only [Function.const_apply]; rw [chartTrivDrift_def, negLaplacian_drift, map_zero]

/-- Positive `C¹` scalar scaling preserves `IsLocallyHolderEllipticOp`. -/
theorem IsLocallyHolderEllipticOp.smulFun [I.Boundaryless] [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {P : SecondOrderEllipticOp I M} (hP : IsLocallyHolderEllipticOp I P)
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) 1 ρ) (hρ_pos : ∀ x, 0 < ρ x) :
    IsLocallyHolderEllipticOp I (P.smulFun ρ) := by
  refine ⟨hP.1.smulFun hρ_pos, fun α z₀ hz₀ ↦ ?_⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub, H₁, αexp, hα_pos, hα_le, hdiff₁, hdrift₁⟩ := hP.2 α z₀ hz₀
  have hρ_cd : ContDiffOn ℝ 1 (ρ ∘ (extChartAt I α).symm) (extChartAt I α).target :=
    contMDiffOn_iff_contDiffOn.mp
      ((hρ.contMDiffOn (s := Set.univ)).comp (contMDiffOn_extChartAt_symm α) (mapsTo_univ _ _))
  obtain ⟨r, hr_pos, hr_sub, Cρ, hρ_hol, hρ_bd⟩ :=
    exists_closedBall_holderOnWith_of_contDiffOn (isOpen_extChartAt_target (I := I) α) hz₀
      hρ_cd hr₁_pos αexp hα_le
  have hdiff_r := hdiff₁.mono hr_sub; have hdrift_r := hdrift₁.mono hr_sub
  obtain ⟨Mdiff, hMdiff⟩ := holderOnWith_norm_bound_on_closedBall hα_pos hdiff_r
  obtain ⟨Mdrift, hMdrift⟩ := holderOnWith_norm_bound_on_closedBall hα_pos hdrift_r
  set B₁ : ℝ →L[ℝ] (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := ContinuousLinearMap.lsmul ℝ ℝ
  set B₂ : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨r, hr_pos, hr_sub.trans hr₁_sub,
    max (‖B₁‖₊ * (Cρ * H₁ + Mdiff * Cρ)) (‖B₂‖₊ * (Cρ * H₁ + Mdrift * Cρ)), αexp, hα_pos, hα_le,
    (holderOnWith_congr (B₁.holderOnWith_comp₂ hρ_hol hdiff_r hρ_bd hMdiff) fun z _ ↦
      ContinuousLinearMap.ext fun v ↦ by
        dsimp only [B₁, Function.comp_apply]
        rw [ContinuousLinearMap.lsmul_apply, smul_apply, chartTrivDiffusion_def,
          chartTrivDiffusion_def, SecondOrderEllipticOp.smulFun_diffusion]
        simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul]).mono_const
      (le_max_left _ _),
    (holderOnWith_congr (B₂.holderOnWith_comp₂ hρ_hol hdrift_r hρ_bd hMdrift) fun z _ ↦ by
      dsimp only [B₂, Function.comp_apply]
      rw [ContinuousLinearMap.lsmul_apply, chartTrivDrift_def, chartTrivDrift_def,
        SecondOrderEllipticOp.smulFun_drift, map_smul]).mono_const (le_max_right _ _)⟩

end ChartTrivAndHolder

/-- Positive `C²` Doob `h`-transform preserves `IsLocallyHolderEllipticOp`. -/
theorem IsLocallyHolderEllipticOp.doobTransform
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {P : SecondOrderEllipticOp I M} (hP : IsLocallyHolderEllipticOp I P)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 2 h) (hh_pos : ∀ x, 0 < h x) :
    IsLocallyHolderEllipticOp I (P.doobTransform I h) := by
  refine ⟨hP.1.doobTransform h, fun α z₀ hz₀ ↦ ?_⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub, H₁, αexp, hα_pos, hα_le, hdiff₁, hdrift₁⟩ := hP.2 α z₀ hz₀
  let e := trivializationAt E (TangentSpace I) α
  have hh_cd : ContDiffOn ℝ 1 (h ∘ (extChartAt I α).symm) (extChartAt I α).target :=
    contMDiffOn_iff_contDiffOn.mp (((hh.of_le one_le_two).contMDiffOn (s := Set.univ)).comp
      (contMDiffOn_extChartAt_symm α) (mapsTo_univ _ _))
  have hgrad_cd : ContDiffOn ℝ 1
      (fun z ↦ (e ⟨(extChartAt I α).symm z, mgradient I h ((extChartAt I α).symm z)⟩).2)
      (extChartAt I α).target := by
    let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
      simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
    have hcd := contDiffOn_trivializationAt_extChartAt_symm (I := I) (n := 1) (mgradient I h) α
      (V := univ) (contMDiff_mgradient (I := I) (n := 1)
        (by simpa only [one_add_one_eq_two] using hh)).contMDiffOn
    rwa [preimage_univ, inter_univ] at hcd
  obtain ⟨r₂, hr₂_pos, hr₂_sub, Cc, hc_hol, hc_bd⟩ :=
    exists_closedBall_holderOnWith_of_contDiffOn (isOpen_extChartAt_target (I := I) α) hz₀
      ((contDiffOn_const (c := (2 : ℝ))).div hh_cd fun z _ ↦ (hh_pos _).ne')
      hr₁_pos αexp hα_le
  obtain ⟨r, hr_pos, hr_sub, Cg, hg_hol, hg_bd⟩ :=
    exists_closedBall_holderOnWith_of_contDiffOn (isOpen_extChartAt_target (I := I) α) hz₀
      hgrad_cd hr₂_pos αexp hα_le
  have hr_sub₁ := hr_sub.trans hr₂_sub; have hdiff_r := hdiff₁.mono hr_sub₁
  obtain ⟨Mdiff, hMdiff⟩ := holderOnWith_norm_bound_on_closedBall hα_pos hdiff_r
  set B_app : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E := (ContinuousLinearMap.apply ℝ E).flip
  have hAg_hol := B_app.holderOnWith_comp₂ hdiff_r hg_hol hMdiff hg_bd
  obtain ⟨MAg, hMAg⟩ := holderOnWith_norm_bound_on_closedBall hα_pos hAg_hol
  set B_smul : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨r, hr_pos, hr_sub₁.trans hr₁_sub,
    max H₁ (H₁ + ‖B_smul‖₊ * (Cc * (‖B_app‖₊ * (Mdiff * Cg + Cg * H₁)) + MAg * Cc)),
    αexp, hα_pos, hα_le, (holderOnWith_congr hdiff_r fun _ _ ↦ rfl).mono_const (le_max_left _ _),
    (holderOnWith_congr ((hdrift₁.mono hr_sub₁).sub (B_smul.holderOnWith_comp₂
      (hc_hol.mono hr_sub) hAg_hol (fun z hz ↦ hc_bd z (hr_sub hz)) hMAg)) fun z hz ↦ by
      have hx_base := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet
        (hr₁_sub (hr_sub₁ hz))
      dsimp only [e]; simp only [Pi.sub_apply, chartTrivDrift_def,
        SecondOrderEllipticOp.doobTransform_drift, map_sub, map_smul, B_smul, B_app,
        ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.apply_apply, chartTrivDiffusion_def, ContinuousLinearMap.comp_apply]
      congr 2; rw [← (trivializationAt E (TangentSpace I) α).continuousLinearMapAt_apply_of_mem
        ℝ hx_base, (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt
        hx_base]).mono_const (le_max_right _ _)⟩

private theorem holderOnWith_prod_combine
    {E₁ E₂ Y₁ Y₂ Z : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    [SeminormedAddCommGroup Y₁] [SeminormedAddCommGroup Y₂] [SeminormedAddCommGroup Z]
    {z₀ : E₁ × E₂} {r r₁ r₂ : ℝ} (hr : 0 ≤ r) (hr₁ : closedBall z₀.1 r ⊆ closedBall z₀.1 r₁)
    (hr₂ : closedBall z₀.2 r ⊆ closedBall z₀.2 r₂)
    {H₁ H₂ α₁ α₂ : ℝ≥0} {f₁ : E₁ → Y₁} {f₂ : E₂ → Y₂}
    (hf₁ : HolderOnWith H₁ α₁ f₁ (closedBall z₀.1 r₁))
    (hf₂ : HolderOnWith H₂ α₂ f₂ (closedBall z₀.2 r₂)) (G : E₁ × E₂ → Z)
    (hG : ∀ z w, z ∈ closedBall z₀ r → w ∈ closedBall z₀ r →
      dist (G z) (G w) ≤ max (dist (f₁ z.1) (f₁ w.1)) (dist (f₂ z.2) (f₂ w.2))) :
    ∃ C : ℝ≥0, HolderOnWith C (min α₁ α₂) G (closedBall z₀ r) := by
  obtain ⟨C₁, hC₁⟩ := holderOnWith_closedBall_lower hr (hf₁.mono hr₁) (min_le_left _ _)
  obtain ⟨C₂, hC₂⟩ := holderOnWith_closedBall_lower hr (hf₂.mono hr₂) (min_le_right _ _)
  refine ⟨max C₁ C₂, HolderOnWith.of_dist_le fun z hz w hw ↦ (hG z w hz hw).trans ?_⟩
  have h1 := (hC₁.dist_le (max_le_iff.mp (mem_closedBall.mp hz)).1
    (max_le_iff.mp (mem_closedBall.mp hw)).1).trans (mul_le_mul
    (by exact_mod_cast le_max_left C₁ C₂) (Real.rpow_le_rpow dist_nonneg
      (le_max_left (dist z.1 w.1) (dist z.2 w.2)) (min α₁ α₂).coe_nonneg)
    (Real.rpow_nonneg dist_nonneg _) (NNReal.coe_nonneg _))
  have h2 := (hC₂.dist_le (max_le_iff.mp (mem_closedBall.mp hz)).2
    (max_le_iff.mp (mem_closedBall.mp hw)).2).trans (mul_le_mul
    (by exact_mod_cast le_max_right C₁ C₂) (Real.rpow_le_rpow dist_nonneg
      (le_max_right (dist z.1 w.1) (dist z.2 w.2)) (min α₁ α₂).coe_nonneg)
    (Real.rpow_nonneg dist_nonneg _) (NNReal.coe_nonneg _))
  exact max_le h1 h2

private theorem chartTriv_skewProd_eq
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
    (P₁ : SecondOrderEllipticOp I₁ M₁) (P₂ : SecondOrderEllipticOp I₂ M₂)
    (α : M₁ × M₂) {z : E₁ × E₂} (hz : z ∈ (extChartAt (I₁.prod I₂) α).target) :
    chartTrivDiffusion (I₁.prod I₂) (P₁.skewProd P₂) α z =
        (chartTrivDiffusion I₁ P₁ α.1 z.1).prodMap (chartTrivDiffusion I₂ P₂ α.2 z.2) ∧
      chartTrivDrift (I₁.prod I₂) (P₁.skewProd P₂) α z =
        (chartTrivDrift I₁ P₁ α.1 z.1, chartTrivDrift I₂ P₂ α.2 z.2) := by
  have hz' : z.1 ∈ (extChartAt I₁ α.1).target ∧ z.2 ∈ (extChartAt I₂ α.2).target := by
    rw [extChartAt_prod] at hz; exact hz
  have hp_src : (extChartAt (I₁.prod I₂) α).symm z ∈ (chartAt (ModelProd H₁ H₂) α).source := by
    rw [← extChartAt_source (I := I₁.prod I₂)]; exact (extChartAt (I₁.prod I₂) α).map_target hz
  have hp_base : (extChartAt (I₁.prod I₂) α).symm z ∈
      (trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂)) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hp_src
  let e := trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂)) α
  let e₁ := trivializationAt E₁ (TangentSpace I₁) α.1
  let e₂ := trivializationAt E₂ (TangentSpace I₂) α.2
  have hclm (w : TangentSpace (I₁.prod I₂) ((extChartAt (I₁.prod I₂) α).symm z)) :
      e.continuousLinearMapAt ℝ ((extChartAt (I₁.prod I₂) α).symm z) w =
        (e₁.continuousLinearMapAt ℝ ((extChartAt I₁ α.1).symm z.1) (tangentSpaceProdEquiv _ w).1,
         e₂.continuousLinearMapAt ℝ ((extChartAt I₂ α.2).symm z.2)
           (tangentSpaceProdEquiv _ w).2) := by
    set u := e.continuousLinearMapAt ℝ ((extChartAt (I₁.prod I₂) α).symm z) w
    have hsplit := tangentSpaceProdEquiv_symmL_trivializationAt (I := I₁) (J := I₂) hp_src u
    rw [e.symmL_continuousLinearMapAt hp_base w] at hsplit; rw [hsplit]
    exact Prod.ext
      (e₁.continuousLinearMapAt_symmL
        (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet (I := I₁) hz'.1) u.1).symm
      (e₂.continuousLinearMapAt_symmL
        (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet (I := I₂) hz'.2) u.2).symm
  refine ⟨ContinuousLinearMap.ext fun v ↦ ?_, ?_⟩
  · rw [chartTrivDiffusion_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hclm, SecondOrderEllipticOp.skewProd_diffusion_apply,
      tangentSpaceProdEquiv_symmL_trivializationAt (I := I₁) (J := I₂) hp_src v]; rfl
  · rw [chartTrivDrift_def, hclm, SecondOrderEllipticOp.skewProd_drift]; rfl

section SkewProdHolder

open scoped TauCeti

/-- The skew product of two locally Hölder elliptic operators is locally Hölder elliptic. -/
theorem IsLocallyHolderEllipticOp.skewProd
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    {P₁ : SecondOrderEllipticOp I₁ M₁} {P₂ : SecondOrderEllipticOp I₂ M₂}
    (hP₁ : IsLocallyHolderEllipticOp I₁ P₁) (hP₂ : IsLocallyHolderEllipticOp I₂ P₂) :
    IsLocallyHolderEllipticOp (I₁.prod I₂) (P₁.skewProd P₂) := by
  refine ⟨hP₁.1.skewProd hP₂.1, fun α z₀ hz₀ ↦ ?_⟩
  have hz₀' : z₀.1 ∈ (extChartAt I₁ α.1).target ∧ z₀.2 ∈ (extChartAt I₂ α.2).target := by
    rw [extChartAt_prod] at hz₀; exact hz₀
  obtain ⟨r₁, hr₁_pos, hr₁_sub, H₁, α₁, hα₁_pos, hα₁_le, hdiff₁, hdrift₁⟩ := hP₁.2 α.1 z₀.1 hz₀'.1
  obtain ⟨r₂, hr₂_pos, hr₂_sub, H₂, α₂, hα₂_pos, hα₂_le, hdiff₂, hdrift₂⟩ := hP₂.2 α.2 z₀.2 hz₀'.2
  set r : ℝ := min r₁ r₂; have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hr_sub₁ := closedBall_subset_closedBall (x := z₀.1) (min_le_left r₁ r₂)
  have hr_sub₂ := closedBall_subset_closedBall (x := z₀.2) (min_le_right r₁ r₂)
  have hsub : closedBall z₀ r ⊆ (extChartAt (I₁.prod I₂) α).target := fun z hz ↦ by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hz; rw [extChartAt_prod]
    exact ⟨hr₁_sub (hr_sub₁ hz.1), hr₂_sub (hr_sub₂ hz.2)⟩
  obtain ⟨C, hC⟩ := holderOnWith_prod_combine hr_pos.le hr_sub₁ hr_sub₂ hdiff₁ hdiff₂
      (chartTrivDiffusion (I₁.prod I₂) (P₁.skewProd P₂) α) fun z w hz hw ↦ by
    rw [(chartTriv_skewProd_eq P₁ P₂ α (hsub hz)).1,
      (chartTriv_skewProd_eq P₁ P₂ α (hsub hw)).1, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show (chartTrivDiffusion I₁ P₁ α.1 z.1).prodMap (chartTrivDiffusion I₂ P₂ α.2 z.2) -
        (chartTrivDiffusion I₁ P₁ α.1 w.1).prodMap (chartTrivDiffusion I₂ P₂ α.2 w.2) =
        (chartTrivDiffusion I₁ P₁ α.1 z.1 - chartTrivDiffusion I₁ P₁ α.1 w.1).prodMap
          (chartTrivDiffusion I₂ P₂ α.2 z.2 - chartTrivDiffusion I₂ P₂ α.2 w.2) by ext v <;> simp]
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _)) fun v ↦ ?_
    change max ‖(chartTrivDiffusion I₁ P₁ α.1 z.1 - chartTrivDiffusion I₁ P₁ α.1 w.1) v.1‖
        ‖(chartTrivDiffusion I₂ P₂ α.2 z.2 - chartTrivDiffusion I₂ P₂ α.2 w.2) v.2‖ ≤
      max _ _ * max ‖v.1‖ ‖v.2‖
    exact max_le
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
        (norm_nonneg _) (le_max_of_le_left (norm_nonneg _))))
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (le_max_right _ _)
        (le_max_right _ _) (norm_nonneg _) (le_max_of_le_left (norm_nonneg _))))
  obtain ⟨D, hD⟩ := holderOnWith_prod_combine hr_pos.le hr_sub₁ hr_sub₂ hdrift₁ hdrift₂
      (chartTrivDrift (I₁.prod I₂) (P₁.skewProd P₂) α) fun z w hz hw ↦ by
    rw [(chartTriv_skewProd_eq P₁ P₂ α (hsub hz)).2,
      (chartTriv_skewProd_eq P₁ P₂ α (hsub hw)).2, Prod.dist_eq]
  exact ⟨r, hr_pos, hsub, max C D, min α₁ α₂, lt_min hα₁_pos hα₂_pos,
    (min_le_left _ _).trans hα₁_le, hC.mono_const (le_max_left _ _),
    hD.mono_const (le_max_right _ _)⟩

end SkewProdHolder

section Symmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A second-order operator `P` is symmetric with respect to `riemannianVolume` if
`∫ (P u) v dV = ∫ u (P v) dV` for all compactly supported `C²` functions `u, v`. -/
def IsSymmetricOp (P : SecondOrderEllipticOp I M) : Prop :=
  ∀ u v : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u → ContMDiff I 𝓘(ℝ) 2 v →
    HasCompactSupport u → HasCompactSupport v →
      ∫ x, P.apply I u x * v x ∂riemannianVolume I M =
        ∫ x, u x * P.apply I v x ∂riemannianVolume I M

variable {I}

theorem isSymmetricOp_def (P : SecondOrderEllipticOp I M) :
    IsSymmetricOp I P ↔ ∀ u v : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u → ContMDiff I 𝓘(ℝ) 2 v →
      HasCompactSupport u → HasCompactSupport v →
        ∫ x, P.apply I u x * v x ∂riemannianVolume I M =
          ∫ x, u x * P.apply I v x ∂riemannianVolume I M := Iff.rfl

theorem isSymmetricOp_iff (P : SecondOrderEllipticOp I M) :
    IsSymmetricOp I P ↔ ∀ u v : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u → ContMDiff I 𝓘(ℝ) 2 v →
      HasCompactSupport u → HasCompactSupport v →
        ∫ x, P.apply I u x * v x ∂riemannianVolume I M =
          ∫ x, u x * P.apply I v x ∂riemannianVolume I M := Iff.rfl

/-- The negative Laplace–Beltrami operator is symmetric on a boundaryless Hausdorff `σ`-compact
smooth Riemannian manifold. -/
theorem isSymmetricOp_negLaplacian [I.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [SigmaCompactSpace N] [MeasurableSpace N] [BorelSpace N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : N ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x)] :
    IsSymmetricOp I (negLaplacian I N) := fun u v hu hv huc _ ↦ by
  simp only [negLaplacian_apply, neg_mul, mul_neg, MeasureTheory.integral_neg]
  exact congrArg (-·) (integral_mul_laplaceBeltrami_right_eq_left hu huc hv).symm

end Symmetry

/-! ### 4. Coordinate non-divergence representation -/

section ChartDiffusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {n : ℕ}

/-- The principal coefficient matrix `(a^{ij})` of `P` in Euclidean chart coordinates at `α`. -/
def chartDiffusionMatrix (P : SecondOrderEllipticOp I M) (hdim : Module.finrank ℝ E = n + 1)
    (α : M) (z : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let y := coordFromEuc I hdim α z; let σ := (finCongr hdim).symm
  Matrix.of fun i j ↦ P.diffusionInner I y (chartDualFrame (I := I) α (σ j) y)
    (chartDualFrame (I := I) α (σ i) y)

variable {I}

theorem chartDiffusionMatrix_def (P : SecondOrderEllipticOp I M)
    (hdim : Module.finrank ℝ E = n + 1) (α : M) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    chartDiffusionMatrix I P hdim α z = Matrix.of fun i j ↦
      P.diffusionInner I (coordFromEuc I hdim α z)
        (chartDualFrame (I := I) α ((finCongr hdim).symm j) (coordFromEuc I hdim α z))
        (chartDualFrame (I := I) α ((finCongr hdim).symm i) (coordFromEuc I hdim α z)) := by
  rw [chartDiffusionMatrix]

/-- For an elliptic operator `P`, `chartDiffusionMatrix` is positive definite on `coordTarget`. -/
theorem posDef_chartDiffusionMatrix {P : SecondOrderEllipticOp I M}
    (hP : IsEllipticOp I P) (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ coordTarget I hdim α) :
    (chartDiffusionMatrix I P hdim α z).PosDef := by
  set y := coordFromEuc I hdim α z; set σ := (finCongr hdim).symm
  have hy : y ∈ (chartAt H α).source := coordFromEuc_mem_chart_source hdim hz
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, chartDiffusionMatrix_def, Matrix.of_apply]
    exact P.diffusionInner_symm_of_isSelfAdjoint (hP.isSelfAdjoint y) _ _, fun x hx ↦ ?_⟩
  set w : TangentSpace I y := ∑ i : Fin (n + 1), x i • chartDualFrame (I := I) α (σ i) y
  have hw : w ≠ 0 := fun hw0 ↦ hx <| funext fun k ↦ by
    have hk := congrArg (inner ℝ (chartLocalFrame (I := I) α (σ k) y)) hw0
    rw [inner_zero_right, inner_sum] at hk
    have horth : ∀ i : Fin (n + 1), inner ℝ (chartLocalFrame (I := I) α (σ k) y)
        (x i • chartDualFrame (I := I) α (σ i) y) = if i = k then x k else 0 := fun i ↦ by
      rw [real_inner_smul_right, real_inner_comm, inner_chartDualFrame α hy]
      by_cases hik : i = k <;> simp [hik]
    simpa [horth] using hk
  have hquad : star x ⬝ᵥ (chartDiffusionMatrix I P hdim α z *ᵥ x) = P.diffusionInner I y w w := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, chartDiffusionMatrix_def, Matrix.of_apply,
      w, P.diffusionInner_def, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij := P.diffusionInner_symm_of_isSelfAdjoint (hP.isSelfAdjoint y)
      (chartDualFrame (I := I) α (σ j) y) (chartDualFrame (I := I) α (σ i) y)
    rw [P.diffusionInner_def, P.diffusionInner_def] at hij; rw [hij]; ring
  rw [hquad]; exact hP.diffusionInner_pos hw

end ChartDiffusion

section ChartDrift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {n : ℕ}

/-- The non-divergence drift vector field of `P` in Euclidean chart coordinates at `α`. -/
def chartOperatorDrift (P : SecondOrderEllipticOp I M) (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  let y := coordFromEuc I hdim α z; let σ := (finCongr hdim).symm
  let A := chartDiffusionMatrix I P hdim α z
  coordModelEquiv hdim ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ y
    (-(P.drift y + ∑ i, ∑ j, A i j • leviCivitaConnection I M
      (chartLocalFrame (I := I) α (σ j)) y (chartLocalFrame (I := I) α (σ i) y))))

variable {I}

theorem chartOperatorDrift_def (P : SecondOrderEllipticOp I M) (hdim : Module.finrank ℝ E = n + 1)
    (α : M) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    chartOperatorDrift I P hdim α z =
      coordModelEquiv hdim ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
        (coordFromEuc I hdim α z) (-(P.drift (coordFromEuc I hdim α z) + ∑ i, ∑ j,
          chartDiffusionMatrix I P hdim α z i j • leviCivitaConnection I M
            (chartLocalFrame (I := I) α ((finCongr hdim).symm j)) (coordFromEuc I hdim α z)
            (chartLocalFrame (I := I) α ((finCongr hdim).symm i)
              (coordFromEuc I hdim α z))))) := by rw [chartOperatorDrift]

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private theorem localFrameCoeff_eq_inner_chartDualFrame
    (α : M) {y : M} (hy : y ∈ (chartAt H α).source) (k : Fin (Module.finrank ℝ E))
    (X : TangentSpace I y) :
    (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y X =
      inner ℝ (chartDualFrame (I := I) α k y) X := by
  have hy_base : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  conv_lhs => rw [← (sum_inner_chartDualFrame_smul (I := I) α hy X).1, map_sum]
  have hcoeff : ∀ j, (trivializationAt E (TangentSpace I) α).localFrameCoeff I
      (Module.finBasis ℝ E) k y (inner ℝ (chartDualFrame (I := I) α j y) X •
        chartLocalFrame (I := I) α j y) =
      if k = j then inner ℝ (chartDualFrame (I := I) α j y) X else 0 := fun j ↦ by
    rw [map_smul, chartLocalFrame_def, localFrameCoeff_localFrame (Module.finBasis ℝ E) hy_base]
    by_cases hkj : k = j <;> simp [hkj]
  simp only [hcoeff, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end ChartDrift

section ChartRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {n : ℕ}

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private theorem continuousOn_extChartAt_coordFromEuc
    (hdim : Module.finrank ℝ E = n + 1) (α : M) :
    ContinuousOn (fun z ↦ extChartAt I α (coordFromEuc I hdim α z)) (coordTarget I hdim α) ∧
      MapsTo (fun z ↦ extChartAt I α (coordFromEuc I hdim α z))
        (coordTarget I hdim α) (extChartAt I α).target := by
  have hw_src : MapsTo (coordFromEuc I hdim α) (coordTarget I hdim α) (extChartAt I α).source :=
    fun z hz ↦ by simpa only [extChartAt_source] using coordFromEuc_mem_chart_source hdim hz
  exact ⟨(continuousOn_extChartAt α).comp (contMDiffOn_coordFromEuc hdim α).continuousOn hw_src,
    fun z hz ↦ (extChartAt I α).map_source (hw_src hz)⟩

/-- Each entry `(i, j)` of `chartDiffusionMatrix` is continuous on `coordTarget I hdim α` when
`chartTrivDiffusion I P α` is continuous on `(extChartAt I α).target`. -/
theorem continuousOn_chartDiffusionMatrix_entry {P : SecondOrderEllipticOp I M}
    (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (hcont : ContinuousOn (chartTrivDiffusion I P α) (extChartAt I α).target)
    (i j : Fin (n + 1)) :
    ContinuousOn (fun z ↦ chartDiffusionMatrix I P hdim α z i j) (coordTarget I hdim α) := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let e := trivializationAt E (TangentSpace I) α
  let b := Module.finBasis ℝ E; let σ := (finCongr hdim).symm
  let w : EuclideanSpace ℝ (Fin (n + 1)) → E := fun z ↦ extChartAt I α (coordFromEuc I hdim α z)
  obtain ⟨hw_cont, hw_maps⟩ := continuousOn_extChartAt_coordFromEuc (I := I) hdim α
  let dualCoord : EuclideanSpace ℝ (Fin (n + 1)) → E := fun z ↦
    ∑ k, chartInvGramMatrix (I := I) α (coordFromEuc I hdim α z) (σ j) k • b k
  have hdual_cont : ContinuousOn dualCoord (coordTarget I hdim α) :=
    continuousOn_finsetSum _ fun k _ ↦
      (((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := 1) α (σ j) k).continuousOn.comp
        (contMDiffOn_coordFromEuc hdim α).continuousOn fun z hz ↦ by
          simpa only [TangentBundle.trivializationAt_baseSet] using
            coordFromEuc_mem_chart_source hdim hz).smul continuousOn_const)
  refine ((b.coord (σ i)).toContinuousLinearMap.continuous.comp_continuousOn
    ((hcont.comp hw_cont hw_maps).clm_apply hdual_cont)).congr fun z hz ↦ ?_
  set y := coordFromEuc I hdim α z
  have hy_src : y ∈ (chartAt H α).source := coordFromEuc_mem_chart_source hdim hz
  have hy_base : y ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using hy_src
  have hsymm_w : (extChartAt I α).symm (w z) = y :=
    (extChartAt I α).left_inv (by simpa only [extChartAt_source] using hy_src)
  have hdual_eq : dualCoord z =
      e.continuousLinearMapAt ℝ y (chartDualFrame (I := I) α (σ j) y) := by
    dsimp only [dualCoord]; rw [chartDualFrame_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, chartLocalFrame_def,
      continuousLinearMapAt_localFrame b hy_base]
  change chartDiffusionMatrix I P hdim α z i j = b.repr ((chartTrivDiffusion I P α (w z))
    (dualCoord z)) (σ i)
  rw [hdual_eq, chartTrivDiffusion_def, hsymm_w, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, e.symmL_continuousLinearMapAt hy_base,
    chartDiffusionMatrix_def, Matrix.of_apply, SecondOrderEllipticOp.diffusionInner_def,
    real_inner_comm, ← localFrameCoeff_eq_inner_chartDualFrame α hy_src (σ i)]
  set X : TangentSpace I y := P.diffusion y (chartDualFrame (I := I) α (σ j) y)
  change e.localFrameCoeff I b (σ i) y X = b.repr (e.continuousLinearMapAt ℝ y X) (σ i)
  conv_lhs => rw [b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hy_base X, map_sum]
  have hterm : ∀ k, e.localFrameCoeff I b (σ i) y
      (b.repr (e.continuousLinearMapAt ℝ y X) k • e.localFrame b k y) =
      if σ i = k then b.repr (e.continuousLinearMapAt ℝ y X) k else 0 := fun k ↦ by
    rw [map_smul, localFrameCoeff_localFrame b hy_base]; by_cases h : σ i = k <;> simp [h]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The coordinate drift `chartOperatorDrift` is continuous on `coordTarget I hdim α` when
`chartTrivDiffusion` and `chartTrivDrift` are continuous on `(extChartAt I α).target`. -/
theorem continuousOn_chartOperatorDrift {P : SecondOrderEllipticOp I M}
    (hdim : Module.finrank ℝ E = n + 1) (α : M)
    (hdiff : ContinuousOn (chartTrivDiffusion I P α) (extChartAt I α).target)
    (hdrift : ContinuousOn (chartTrivDrift I P α) (extChartAt I α).target) :
    ContinuousOn (chartOperatorDrift I P hdim α) (coordTarget I hdim α) := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let e := trivializationAt E (TangentSpace I) α; let σ := (finCongr hdim).symm
  let w : EuclideanSpace ℝ (Fin (n + 1)) → E := fun z ↦ extChartAt I α (coordFromEuc I hdim α z)
  obtain ⟨hw_cont, hw_maps⟩ := continuousOn_extChartAt_coordFromEuc (I := I) hdim α
  have hcov_cont (i j : Fin (n + 1)) : ContinuousOn
      (fun z ↦ e.continuousLinearMapAt ℝ (coordFromEuc I hdim α z)
        (leviCivitaConnection I M (chartLocalFrame (I := I) α (σ j)) (coordFromEuc I hdim α z)
          (chartLocalFrame (I := I) α (σ i) (coordFromEuc I hdim α z))))
      (coordTarget I hdim α) := by
    have hsec := (contMDiffOn_leviCivitaConnection (I := I) (n := 0) (m := ∞) (k := 1)
      (chartAt H α).open_source (by simp) le_rfl (by
        simpa only [zero_add, TangentBundle.trivializationAt_baseSet] using
          contMDiffOn_chartLocalFrame (I := I) (n := 1) α (σ j))).clm_bundle_apply (by
      simpa only [TangentBundle.trivializationAt_baseSet] using
        contMDiffOn_chartLocalFrame (I := I) (n := 0) α (σ i))
    have hcoord := ((e.contMDiffOn_iff (fun y hy ↦ by
      rw [e.mem_source]; simpa only [e, TangentBundle.trivializationAt_baseSet] using hy)).1 hsec).2
    refine (hcoord.continuousOn.comp (contMDiffOn_coordFromEuc hdim α).continuousOn
      fun z hz ↦ coordFromEuc_mem_chart_source hdim hz).congr fun z hz ↦
      e.continuousLinearMapAt_apply_of_mem ℝ (by
        simpa only [e, TangentBundle.trivializationAt_baseSet] using
          coordFromEuc_mem_chart_source hdim hz) _
  have hsum : ContinuousOn (fun z ↦ -(chartTrivDrift I P α (w z) + ∑ i, ∑ j,
      chartDiffusionMatrix I P hdim α z i j • e.continuousLinearMapAt ℝ
        (coordFromEuc I hdim α z) (leviCivitaConnection I M (chartLocalFrame (I := I) α (σ j))
          (coordFromEuc I hdim α z) (chartLocalFrame (I := I) α (σ i)
            (coordFromEuc I hdim α z))))) (coordTarget I hdim α) :=
    ((hdrift.comp hw_cont hw_maps).add (continuousOn_finsetSum _ fun i _ ↦
      continuousOn_finsetSum _ fun j _ ↦ (continuousOn_chartDiffusionMatrix_entry
        hdim α hdiff i j).smul (hcov_cont i j))).neg
  refine ((coordModelEquiv hdim).continuous.comp_continuousOn hsum).congr fun z hz ↦ ?_
  have hsymm_w : (extChartAt I α).symm (w z) = coordFromEuc I hdim α z := (extChartAt I α).left_inv
    (by simpa only [extChartAt_source] using coordFromEuc_mem_chart_source hdim hz)
  rw [chartOperatorDrift_def]; dsimp only [Function.comp_apply, e, σ]
  rw [chartTrivDrift_def, hsymm_w]; simp only [map_neg, map_add, map_sum, map_smul]

/-- **Coordinate non-divergence formula for `SecondOrderEllipticOp.apply`.** -/
theorem apply_eq_neg_nondivergence_coordFromEuc [I.Boundaryless] (P : SecondOrderEllipticOp I M)
    (hdim : Module.finrank ℝ E = n + 1) (α : M) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ coordTarget I hdim α)
    {u : M → ℝ} (hu : ContMDiffAt I 𝓘(ℝ) 2 u (coordFromEuc I hdim α z)) :
    P.apply I u (coordFromEuc I hdim α z) =
      -(∑ i, ∑ j, chartDiffusionMatrix I P hdim α z i j *
          fderiv ℝ (fderiv ℝ (u ∘ coordFromEuc I hdim α)) z
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (u ∘ coordFromEuc I hdim α) z (chartOperatorDrift I P hdim α z)) := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  set y := coordFromEuc I hdim α z; set σ := (finCongr hdim).symm
  set e := trivializationAt E (TangentSpace I) α
  have hy : y ∈ (chartAt H α).source := coordFromEuc_mem_chart_source hdim hz
  have hy_base : y ∈ e.baseSet := by simpa only [e, TangentBundle.trivializationAt_baseSet] using hy
  have hto : coordToEuc I hdim α y = z := coordToEuc_coordFromEuc hdim hz
  have hdu_diff : DifferentiableAt ℝ (fderiv ℝ (u ∘ coordFromEuc I hdim α)) z :=
    ((contDiffAt_comp_coordFromEuc hdim hz hu).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hmvf_coord (X : TangentSpace I y) : fderiv ℝ (u ∘ coordFromEuc I hdim α) z
      (coordModelEquiv hdim (e.continuousLinearMapAt ℝ y X)) = mvfderiv I u y X := by
    let b := Module.finBasis ℝ E
    have hX : X = ∑ k : Fin (n + 1),
        b.repr (e.continuousLinearMapAt ℝ y X) (σ k) • chartLocalFrame (I := I) α (σ k) y := by
      conv_lhs => rw [b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hy_base X, ← σ.sum_comp]
      dsimp only [e, b]; simp_rw [← chartLocalFrame_def]
    (conv_lhs => rw [hX]); (conv_rhs => rw [hX])
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (_ * ·) ?_
    rw [chartLocalFrame_def, continuousLinearMapAt_localFrame b hy_base, coordModelEquiv_finBasis,
      ← chartLocalFrame_def, mvfderiv_chartLocalFrame_coordFromEuc hdim α hy
      (hu.mdifferentiableAt two_ne_zero) k, hto]
  have htrace : LinearMap.trace ℝ (TangentSpace I y) ((P.diffusion y).comp
      (leviCivitaConnection I M (mgradient I u) y)).toLinearMap =
      ∑ i, ∑ j, chartDiffusionMatrix I P hdim α z i j * hessian I u y
        (chartLocalFrame (I := I) α (σ i) y) (chartLocalFrame (I := I) α (σ j) y) := by
    rw [trace_eq_sum_localFrameCoeff I (Module.finBasis ℝ E) hy_base, ← σ.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, ← chartLocalFrame_def,
      localFrameCoeff_eq_inner_chartDualFrame α hy]
    set B := leviCivitaConnection I M (mgradient I u) y (chartLocalFrame (I := I) α (σ i) y)
    have hB : B = ∑ j : Fin (n + 1), hessian I u y (chartLocalFrame (I := I) α (σ i) y)
        (chartLocalFrame (I := I) α (σ j) y) • chartDualFrame (I := I) α (σ j) y := by
      conv_lhs => rw [← (sum_inner_chartDualFrame_smul (I := I) α hy B).2, ← σ.sum_comp]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm, hessian_def]
    conv_lhs => rw [hB, map_sum, inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, real_inner_smul_right,
      real_inner_comm, chartDiffusionMatrix_def, Matrix.of_apply,
      SecondOrderEllipticOp.diffusionInner_def, mul_comm]
  have hhess (i j : Fin (n + 1)) : hessian I u y (chartLocalFrame (I := I) α (σ i) y)
        (chartLocalFrame (I := I) α (σ j) y) =
      fderiv ℝ (fderiv ℝ (u ∘ coordFromEuc I hdim α)) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) - mvfderiv I u y (leviCivitaConnection I M
        (chartLocalFrame (I := I) α (σ j)) y (chartLocalFrame (I := I) α (σ i) y)) := by
    have hFj : ContMDiffOn I (I.prod 𝓘(ℝ, E)) 1
        (fun w ↦ TotalSpace.mk' E w (chartLocalFrame (I := I) α (σ j) w)) (chartAt H α).source := by
      simpa only [TangentBundle.trivializationAt_baseSet] using
        contMDiffOn_chartLocalFrame (I := I) (n := 1) α (σ j)
    rw [hessian_apply_eq_mvfderiv_sub y hu _ _
      ((hFj.contMDiffAt ((chartAt H α).open_source.mem_nhds hy)).mdifferentiableAt one_ne_zero)]
    congr 1
    let φ_j : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun w' ↦
      fderiv ℝ (u ∘ coordFromEuc I hdim α) w' (EuclideanSpace.single j 1)
    have hφ_eq_ev : (fun w ↦ mvfderiv I u w (chartLocalFrame (I := I) α (σ j) w)) =ᶠ[𝓝 y]
        φ_j ∘ coordToEuc I hdim α := by
      filter_upwards [(TauCeti.isOpen_setOfPred_contMDiffAt (I := I) (I' := 𝓘(ℝ)) (n := 2)
        (f := u) (by simp)).mem_nhds hu, (chartAt H α).open_source.mem_nhds hy] with w hwu hwy
      exact mvfderiv_chartLocalFrame_coordFromEuc hdim α hwy (hwu.mdifferentiableAt two_ne_zero) j
    have hφ_comp_md : MDifferentiableAt I 𝓘(ℝ) (φ_j ∘ coordToEuc I hdim α) y :=
      (hdu_diff.clm_apply (differentiableAt_const _)).mdifferentiableAt.comp_of_eq y
        (((contMDiffOn_coordToEuc hdim α).contMDiffAt
          ((chartAt H α).open_source.mem_nhds hy)).mdifferentiableAt (by simp)) hto
    have hcomp_ev : (φ_j ∘ coordToEuc I hdim α) ∘ coordFromEuc I hdim α =ᶠ[𝓝 z] φ_j := by
      filter_upwards [(isOpen_coordTarget hdim α).mem_nhds hz] with w hw
      simp only [Function.comp_apply, coordToEuc_coordFromEuc hdim hw]
    rw [hφ_eq_ev.mvfderiv_eq, mvfderiv_chartLocalFrame_coordFromEuc hdim α hy hφ_comp_md i, hto,
      hcomp_ev.fderiv_eq, fderiv_clm_apply_const_apply hdu_diff]
  rw [P.apply_def, htrace]; simp_rw [hhess, mul_sub, Finset.sum_sub_distrib]
  rw [show fderiv ℝ (u ∘ coordFromEuc I hdim α) z (chartOperatorDrift I P hdim α z) =
      -(mvfderiv I u y (P.drift y) + ∑ i, ∑ j, chartDiffusionMatrix I P hdim α z i j *
        mvfderiv I u y (leviCivitaConnection I M (chartLocalFrame (I := I) α (σ j)) y
          (chartLocalFrame (I := I) α (σ i) y))) by
    rw [chartOperatorDrift_def]; dsimp only [y, σ] at hmvf_coord ⊢; rw [hmvf_coord]
    simp only [map_neg, map_add, map_sum, map_smul, smul_eq_mul]]; dsimp only [y, σ]; ring

end ChartRegularity

/-! ### 5. Geometric remarks: inverse-diffusion metric and 2D conformal invariance -/

section GeometricRemarks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- For an elliptic operator `P`, each fibre endomorphism `P.diffusion x` is invertible. -/
theorem IsEllipticOp.isInvertible_diffusion [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {P : SecondOrderEllipticOp I M} (hP : IsEllipticOp I P) (x : M) :
    (P.diffusion x).IsInvertible := by
  have hinj : Function.Injective (P.diffusion x).toLinearMap :=
    (injective_iff_map_eq_zero _).2 fun v hv ↦ by_contra fun hv0 ↦ by
      have hpos := hP.diffusionInner_pos hv0
      rw [SecondOrderEllipticOp.diffusionInner_def] at hpos
      rw [show P.diffusion x v = 0 from hv, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
  exact ⟨(LinearEquiv.ofBijective (P.diffusion x).toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, rfl⟩

/-- **Inverse-diffusion Riemannian metric** (`g_A(v, w) := ⟪A_x⁻¹ v, w⟫`) attached to a
`C^n`-smooth elliptic operator `P`. -/
def invDiffusionMetric {n : ℕ∞ω} [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (P : SecondOrderEllipticOp I M) (hP : IsEllipticOp I P)
    (hdiff : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (P.diffusion x))) :
    Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x) where
  inner x := (innerSL ℝ (E := TangentSpace I x)).comp (P.diffusion x).inverse
  symm x v w := by
    have hinv := hP.isInvertible_diffusion x
    set u := (P.diffusion x).inverse v; set z := (P.diffusion x).inverse w
    have hu : P.diffusion x u = v := hinv.self_apply_inverse v
    have hz : P.diffusion x z = w := hinv.self_apply_inverse w
    change inner ℝ u w = inner ℝ z v; rw [← hz, ← hu]
    exact (real_inner_comm _ _).trans ((hP.isSelfAdjoint x).isSymmetric z u)
  pos x v hv := by
    have hinv := hP.isInvertible_diffusion x; set u := (P.diffusion x).inverse v
    have hu : P.diffusion x u = v := hinv.self_apply_inverse v
    have hu0 : u ≠ 0 := fun h0 ↦ hv (by rw [← hu, h0, map_zero])
    change 0 < inner ℝ u v; rw [← hu, real_inner_comm]; exact hP.diffusionInner_pos hu0
  isVonNBounded x := by
    have hinv := hP.isInvertible_diffusion x
    let e := VectorBundle.continuousLinearEquivAt ℝ E (fun y : M ↦ TangentSpace I y) x
    let φ := e.symm.toContinuousLinearMap
    let b : E →L[ℝ] E →L[ℝ] ℝ :=
      ((innerSL ℝ (E := TangentSpace I x)).comp (P.diffusion x).inverse).bilinearComp φ φ
    refine ((b.isVonNBounded_setOf_lt_one_of_pos fun v hv ↦ by
      set u := (P.diffusion x).inverse (e.symm v)
      have hu : P.diffusion x u = e.symm v := hinv.self_apply_inverse _
      have hu0 : u ≠ 0 := fun h0 ↦ hv (e.symm.injective (by rw [← hu, h0, map_zero, map_zero]))
      change 0 < inner ℝ u (e.symm v); rw [← hu, real_inner_comm]
      exact hP.diffusionInner_pos hu0).image φ).subset ?_
    intro v hv; exact ⟨e v, by simpa [b, φ, mem_ofPred_eq] using hv, e.symm_apply_apply v⟩
  contMDiff := by
    obtain ⟨g₀, hg₀, hinner₀⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
      (IB := I) (n := n) (F := E) (E := fun x : M ↦ TangentSpace I x)
    refine (hg₀.clm_bundle_comp
      (hdiff.clm_bundle_inverse (hP.isInvertible_diffusion))).congr fun x ↦ ?_
    congr 1; ext v w; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact hinner₀ x ((P.diffusion x).inverse v) w

/-- Fiberwise inner product of `invDiffusionMetric` at `x`: `⟪A_x⁻¹ v, w⟫`. -/
@[simp] theorem invDiffusionMetric_inner {n : ℕ∞ω} [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (P : SecondOrderEllipticOp I M) (hP : IsEllipticOp I P)
    (hdiff : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (P.diffusion x)))
    (x : M) (v w : TangentSpace I x) :
    (invDiffusionMetric P hP hdiff).inner x v w = inner ℝ ((P.diffusion x).inverse v) w := by
  rw [invDiffusionMetric]; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]

private theorem laplaceBeltrami_comp_ofWithMetric [IsManifold I 2 M] {n : ℕ∞ω}
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    (let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le hn;
      laplaceBeltrami I (u ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g x)) =
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le hn; laplaceBeltrami I u x) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let eL : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (WithMetric.toWithMetric g x) :=
    { toFun := mfderiv I I (WithMetric.toWithMetric g) x
      invFun := mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x)
      left_inv := WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric x
      right_inv := WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric _
      map_add' := fun a b ↦ map_add _ a b, map_smul' := fun r a ↦ map_smul _ r a }
  have heL (v : TangentSpace I x) : eL v = mfderiv I I (WithMetric.toWithMetric g) x v := rfl
  let L : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I (WithMetric.toWithMetric g x) :=
    eL.isometryOfInner fun v w ↦ by
      change inner ℝ (eL v) (eL w) = inner ℝ v w; rw [heL v, heL w, WithMetric.inner_def,
        WithMetric.ofWithMetric_toWithMetric, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]; rfl
  rw [laplaceBeltrami_eq_sum_hessian I (u ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric g x) (b.map L), laplaceBeltrami_eq_sum_hessian I u x b]
  exact Finset.sum_congr rfl fun i _ ↦ WithMetric.hessian_comp_ofWithMetric hn hu (b i) (b i)

/-- **2D conformal invariance of `-Δ`**: when `Module.finrank ℝ E = 2`, rescaling the metric `g`
by `(ρ x)⁻¹` multiplies the negative Laplace–Beltrami operator by `ρ x`. -/
theorem negLaplacian_rescale_finrank_two [IsManifold I 2 M] (hdim : Module.finrank ℝ E = 2)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρ_pos : ∀ x, 0 < ρ x)
    {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    (negLaplacian I (WithMetric (g.rescale (fun y ↦ (ρ y)⁻¹)
      (hρ.inv₀ fun y ↦ (hρ_pos y).ne') (fun y ↦ inv_pos.mpr (hρ_pos y))))).apply I
        (u ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric _ x) =
      ρ x * (negLaplacian I (WithMetric g)).apply I (u ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric g x) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [negLaplacian_apply, negLaplacian_apply,
    laplaceBeltrami_comp_ofWithMetric (g.rescale (fun y ↦ (ρ y)⁻¹) _ _) (by simp) hu,
    laplaceBeltrami_comp_ofWithMetric g (by simp) hu]
  have hconf := g.laplaceBeltrami_rescale (n := ∞) (by simp)
    (hρ.inv₀ fun y ↦ (hρ_pos y).ne') (fun y ↦ inv_pos.mpr (hρ_pos y)) hu
  simp only [hdim, Nat.cast_ofNat, sub_self, zero_div, zero_mul, add_zero, inv_inv] at hconf
  rw [hconf]; ring
end GeometricRemarks
end Manifold
end
