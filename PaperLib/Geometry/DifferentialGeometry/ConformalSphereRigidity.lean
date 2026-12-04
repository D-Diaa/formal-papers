/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.DifferentialGeometry.BochnerKilling
public import PaperLib.Geometry.DifferentialGeometry.ConformalKillingCurvature
public import PaperLib.Geometry.Riemannian.ConformalPFunction
public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic

import PaperLib.Geometry.Riemannian.HeatCurvatureRigidity
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Integral
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Lichnerowicz and Yano–Nagano Conformal Sphere Rigidity

This module establishes the classical conformal rigidity theorems of Lichnerowicz (1964) and
Yano–Nagano (1959) on closed connected smooth Riemannian manifolds of dimension $n \ge 3$:

1. **Lichnerowicz's conformal integral identity**: if $(M, g)$ is a closed Riemannian manifold of
   dimension $n \ge 3$ with constant scalar curvature $R$ and constant Ricci norm squared
   $|\mathrm{Ric}|^2$, and $V$ is a conformal Killing vector field with conformal factor $\sigma$,
   then
   $$(n - 2)\int_M \left|\mathrm{Hess}\,\sigma - \frac{\Delta\sigma}{n} g\right|^2 \, dv_g
     + 2\int_M \sigma^2 |\mathring{\mathrm{Ric}}|^2 \, dv_g = 0.$$
2. **Einstein and Obata-equation rigidity**: if in addition $M$ is connected and $V$ is
   non-Killing, then $R > 0$, $(M, g)$ is Einstein ($\mathrm{Ric} = \frac{R}{n} g$), and the
   non-constant smooth function $\sigma$ satisfies Obata's equation
   $\mathrm{Hess}\,\sigma = -\frac{R}{n(n-1)}\sigma g$.

## Main declarations

- `RiemannianGeometry.lichnerowicz_conformal_integral_identity`: Lichnerowicz's 1964 integral
  identity for conformal Killing fields under constant $R$ and constant $|\mathrm{Ric}|^2$.
- `RiemannianGeometry.isEinstein_of_const_scalarCurvature_of_const_ricciNormSq_of_conformal`:
  Einstein, positive scalar curvature, and Obata Hessian equation rigidity from a non-Killing
  conformal field.

## References

- A. Lichnerowicz, *Sur les transformations conformes d'une variété riemannienne compacte*,
  C. R. Acad. Sci. Paris 259 (1964), 697–700.
- K. Yano and T. Nagano, *Einstein spaces admitting a one-parameter group of conformal
  transformations*, Ann. of Math. 69 (1959), 451–461.
- K. Yano, *Integral Formulas in Riemannian Geometry*, Marcel Dekker, 1970.
-/

public section

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold MeasureTheory
open PaperLib.Geometry.Riemannian TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace RiemannianGeometry

/-! ### 1. Pointwise Ricci derivative and conformal identities -/

section PointwiseLichnerowicz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Hilbert–Schmidt inner product of two bilinear forms computed via a chart frame and its metric
dual frame. -/
private theorem hilbertSchmidtInner_eq_sum_chartFrames (a : M) {y : M}
    (hy : y ∈ (chartAt H a).source) (A B : LinearMap.BilinForm ℝ (TangentSpace I y)) :
    hilbertSchmidtInner A B =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        A (Riemannian.Tensor.chartLocalFrame (I := I) a i y)
          (Riemannian.Tensor.chartLocalFrame (I := I) a j y) *
        B (Riemannian.Tensor.chartDualFrame (I := I) a i y)
          (Riemannian.Tensor.chartDualFrame (I := I) a j y) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I y)
  let e (i : Fin (Module.finrank ℝ E)) := Riemannian.Tensor.chartLocalFrame (I := I) a i y
  let e' (i : Fin (Module.finrank ℝ E)) := Riemannian.Tensor.chartDualFrame (I := I) a i y
  have hdelta (k k' : Fin (Module.finrank ℝ (TangentSpace I y))) :
      ∑ i : Fin (Module.finrank ℝ E), inner ℝ (b k) (e i) * inner ℝ (b k') (e' i) =
        if k = k' then 1 else 0 := by
    have h1 : ∑ i : Fin (Module.finrank ℝ E), inner ℝ (b k) (e i) * inner ℝ (b k') (e' i) =
        inner ℝ (b k) (∑ i : Fin (Module.finrank ℝ E), inner ℝ (e' i) (b k') • e i) := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, real_inner_comm (e' i) (b k'), mul_comm]
    rw [h1, (Riemannian.Tensor.sum_inner_chartDualFrame_smul a hy (b k')).1]
    exact orthonormal_iff_ite.mp b.orthonormal k k'
  have hexpA (i j : Fin (Module.finrank ℝ E)) :
      A (e i) (e j) = ∑ k, ∑ l, inner ℝ (b k) (e i) * inner ℝ (b l) (e j) * A (b k) (b l) := by
    conv_lhs => rw [← b.sum_repr' (e i), ← b.sum_repr' (e j)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hexpB (i j : Fin (Module.finrank ℝ E)) :
      B (e' i) (e' j) =
        ∑ k', ∑ l', inner ℝ (b k') (e' i) * inner ℝ (b l') (e' j) * B (b k') (b l') := by
    conv_lhs => rw [← b.sum_repr' (e' i), ← b.sum_repr' (e' j)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun l' _ ↦ by ring
  rw [hilbertSchmidtInner_eq_sum _ _ b]
  symm
  calc
    ∑ i, ∑ j, A (e i) (e j) * B (e' i) (e' j)
      = ∑ i, ∑ j, (∑ k, ∑ l, inner ℝ (b k) (e i) * inner ℝ (b l) (e j) * A (b k) (b l)) *
          (∑ k', ∑ l', inner ℝ (b k') (e' i) * inner ℝ (b l') (e' j) * B (b k') (b l')) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hexpA i j, hexpB i j]
    _ = ∑ k, ∑ l, ∑ k', ∑ l',
          ((∑ i, inner ℝ (b k) (e i) * inner ℝ (b k') (e' i)) *
            (∑ j, inner ℝ (b l) (e j) * inner ℝ (b l') (e' j))) *
            (A (b k) (b l) * B (b k') (b l')) := by
        have hstep1 : ∀ i j,
            (∑ k, ∑ l, inner ℝ (b k) (e i) * inner ℝ (b l) (e j) * A (b k) (b l)) *
              (∑ k', ∑ l', inner ℝ (b k') (e' i) * inner ℝ (b l') (e' j) * B (b k') (b l')) =
            ∑ k, ∑ l, ∑ k', ∑ l',
              (inner ℝ (b k) (e i) * inner ℝ (b k') (e' i)) *
              (inner ℝ (b l) (e j) * inner ℝ (b l') (e' j)) *
              (A (b k) (b l) * B (b k') (b l')) := by
          intro i j
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
            Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun l' _ ↦ by ring
        have hstep2 : ∀ k l k' l',
            ((∑ i, inner ℝ (b k) (e i) * inner ℝ (b k') (e' i)) *
              (∑ j, inner ℝ (b l) (e j) * inner ℝ (b l') (e' j))) *
              (A (b k) (b l) * B (b k') (b l')) =
            ∑ i, ∑ j,
              (inner ℝ (b k) (e i) * inner ℝ (b k') (e' i)) *
              (inner ℝ (b l) (e j) * inner ℝ (b l') (e' j)) *
              (A (b k) (b l) * B (b k') (b l')) := by
          intro k l k' l'
          simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        simp_rw [hstep1, hstep2]
        have hpull : ∀ (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
            Fin (Module.finrank ℝ (TangentSpace I y)) → Fin (Module.finrank ℝ (TangentSpace I y)) →
            Fin (Module.finrank ℝ (TangentSpace I y)) →
            Fin (Module.finrank ℝ (TangentSpace I y)) → ℝ),
            ∑ i, ∑ j, ∑ k, ∑ l, ∑ k', ∑ l', f i j k l k' l' =
              ∑ k, ∑ l, ∑ k', ∑ l', ∑ i, ∑ j, f i j k l k' l' := by
          intro f
          calc
            ∑ i, ∑ j, ∑ k, ∑ l, ∑ k', ∑ l', f i j k l k' l'
              = ∑ i, ∑ k, ∑ j, ∑ l, ∑ k', ∑ l', f i j k l k' l' :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ j, ∑ l, ∑ k', ∑ l', f i j k l k' l' := Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ l, ∑ j, ∑ k', ∑ l', f i j k l k' l' :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ k, ∑ l, ∑ i, ∑ j, ∑ k', ∑ l', f i j k l k' l' :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ k, ∑ l, ∑ i, ∑ k', ∑ j, ∑ l', f i j k l k' l' :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ k, ∑ l, ∑ k', ∑ i, ∑ j, ∑ l', f i j k l k' l' :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ k, ∑ l, ∑ k', ∑ i, ∑ l', ∑ j, f i j k l k' l' :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ k, ∑ l, ∑ k', ∑ l', ∑ i, ∑ j, f i j k l k' l' :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        exact hpull _
    _ = ∑ k, ∑ l, A (b k) (b l) * B (b k) (b l) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        simp_rw [hdelta, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Helper: finite sums of functions differentiable at `x` are differentiable at `x`. -/
private theorem mdiffAt_sum {ι : Type*} (s : Finset ι) (f : ι → M → ℝ) (x : M)
    (hf : ∀ i ∈ s, MDiffAt (f i) x) :
    MDiffAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (mdifferentiableAt_const (c := (0 : ℝ)))
  | insert a t hat ih =>
    have ha : MDiffAt (f a) x := hf a (Finset.mem_insert_self a t)
    have ht : MDiffAt (fun y ↦ ∑ i ∈ t, f i y) x :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun y ↦ ∑ i ∈ insert a t, f i y) = fun y ↦ f a y + ∑ i ∈ t, f i y :=
      funext fun y ↦ Finset.sum_insert hat
    rw [hfn]
    exact ha.add ht

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Helper: `mvfderiv` distributes over finite sums of differentiable real-valued functions. -/
private theorem mvfderiv_sum_apply {ι : Type*} (s : Finset ι) (f : ι → M → ℝ) (x : M)
    (v : TangentSpace I x) (hf : ∀ i ∈ s, MDiffAt (f i) x) :
    mvfderiv I (fun y ↦ ∑ i ∈ s, f i y) x v = ∑ i ∈ s, mvfderiv I (f i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have hfn : (fun y ↦ ∑ i ∈ (∅ : Finset ι), f i y) = fun _ ↦ (0 : ℝ) :=
      funext fun _ ↦ Finset.sum_empty
    rw [hfn, mvfderiv_const, _root_.zero_apply]
  | insert a t hat ih =>
    have ha : MDiffAt (f a) x := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, MDiffAt (f i) x := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_d : MDiffAt (fun y ↦ ∑ i ∈ t, f i y) x := mdiffAt_sum t f x ht
    have hfn : (fun y ↦ ∑ i ∈ insert a t, f i y) = f a + fun y ↦ ∑ i ∈ t, f i y :=
      funext fun y ↦ Finset.sum_insert hat
    rw [hfn, mvfderiv_add ha hsum_d, _root_.add_apply, Finset.sum_insert hat, ih ht]

/-- Derivative of `x ↦ ‖Ric_x‖_HS²` along `v`: `d(|Ric|²)(v) = 2 ⟨∇_v Ric, Ric⟩`. -/
private theorem mvfderiv_hilbertSchmidtNormSq_ricciTensor (x : M) (v : TangentSpace I x)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x)) :
    mvfderiv I (fun y ↦ hilbertSchmidtNormSq ((leviCivitaConnection I M).ricciTensor y)) x v =
      2 * ∑ k, ∑ l, (leviCivitaConnection I M).derivRicciTensor x (b k) (b l) v *
        (leviCivitaConnection I M).ricciTensor x (b k) (b l) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have hx : x ∈ (chartAt H x).source := mem_chart_source H x
  have hU : (chartAt H x).source ∈ 𝓝 x := (chartAt H x).open_source.mem_nhds hx
  let e (i : Fin (Module.finrank ℝ E)) := Riemannian.Tensor.chartLocalFrame (I := I) x i
  let e' (i : Fin (Module.finrank ℝ E)) := Riemannian.Tensor.chartDualFrame (I := I) x i
  have he_sm (i) : ContMDiffAt I I.tangent ∞ (T% (e i)) x :=
    (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) x i).contMDiffAt
      ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx))
  have he'_sm (i) : ContMDiffAt I I.tangent ∞ (T% (e' i)) x :=
    Riemannian.Tensor.contMDiffAt_chartDualFrame (I := I) (n := ∞) x
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx) i
  have he_d (i) : MDiffAt (T% (e i)) x := (he_sm i).mdifferentiableAt (by simp)
  have he'_d (i) : MDiffAt (T% (e' i)) x := (he'_sm i).mdifferentiableAt (by simp)
  have hR_ee (i j) : MDiffAt (fun y ↦ cov.ricciTensor y (e i y) (e j y)) x :=
    (cov.contMDiffAt_ricciTensor_apply (he_sm i) (he_sm j)).mdifferentiableAt (by simp)
  have hR_ee' (i j) : MDiffAt (fun y ↦ cov.ricciTensor y (e' i y) (e' j y)) x :=
    (cov.contMDiffAt_ricciTensor_apply (he'_sm i) (he'_sm j)).mdifferentiableAt (by simp)
  have heq_nhds : (fun y ↦ hilbertSchmidtNormSq (cov.ricciTensor y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, ∑ j,
        cov.ricciTensor y (e i y) (e j y) * cov.ricciTensor y (e' i y) (e' j y) := by
    filter_upwards [hU] with y hy
    rw [hilbertSchmidtNormSq_def]
    exact hilbertSchmidtInner_eq_sum_chartFrames x hy (cov.ricciTensor y) (cov.ricciTensor y)
  have hderiv_eq : mvfderiv I (fun y ↦ hilbertSchmidtNormSq (cov.ricciTensor y)) x v =
      ∑ i, ∑ j, (mvfderiv I (fun y ↦ cov.ricciTensor y (e i y) (e j y)) x v *
          cov.ricciTensor x (e' i x) (e' j x) +
        cov.ricciTensor x (e i x) (e j x) *
          mvfderiv I (fun y ↦ cov.ricciTensor y (e' i y) (e' j y)) x v) := by
    rw [heq_nhds.mvfderiv_eq]
    rw [mvfderiv_sum_apply Finset.univ
      (fun i y ↦ ∑ j, cov.ricciTensor y (e i y) (e j y) *
        cov.ricciTensor y (e' i y) (e' j y)) x v
      (fun i _ ↦ mdiffAt_sum Finset.univ _ x fun j _ ↦ (hR_ee i j).mul (hR_ee' i j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mvfderiv_sum_apply Finset.univ
      (fun j y ↦ cov.ricciTensor y (e i y) (e j y) * cov.ricciTensor y (e' i y) (e' j y)) x v
      (fun j _ ↦ (hR_ee i j).mul (hR_ee' i j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul := congrArg (fun L ↦ L v) (mvfderiv_mul (hR_ee i j) (hR_ee' i j))
    simp only [_root_.add_apply, smul_apply, smul_eq_mul] at hmul
    change mvfderiv I ((fun y ↦ cov.ricciTensor y (e i y) (e j y)) *
      fun y ↦ cov.ricciTensor y (e' i y) (e' j y)) x v = _
    rw [hmul]
    ring
  -- Metric compatibility on `⟪e' k, e i⟫ = δ_{k i}` gives `⟪∇_v e' k, e i⟫ + ⟪e' k, ∇_v e i⟫ = 0`.
  have hdual_deriv (k i : Fin (Module.finrank ℝ E)) :
      inner ℝ (cov (e' k) x v) (e i x) + inner ℝ (e' k x) (cov (e i) x v) = 0 := by
    have hconst : (fun y ↦ inner ℝ (e' k y) (e i y)) =ᶠ[𝓝 x]
        fun _ ↦ (if k = i then (1 : ℝ) else 0) := by
      filter_upwards [hU] with y hy
      exact Riemannian.Tensor.inner_chartDualFrame x hy k i
    have h0 : mvfderiv I (fun y ↦ inner ℝ (e' k y) (e i y)) x v = 0 := by
      rw [hconst.mvfderiv_eq, mvfderiv_const, _root_.zero_apply]
    have h1 := hcov.mvfderiv_inner_eq (FiberBundle.extend E v) (he'_d k) (he_d i)
    simp only [FiberBundle.extend_apply_self] at h1
    linarith
  -- Expand each `mvfderiv` via `cov.derivRicciTensor_apply`.
  have hd_ee (i j) : mvfderiv I (fun y ↦ cov.ricciTensor y (e i y) (e j y)) x v =
      cov.derivRicciTensor x (e i x) (e j x) v +
        cov.ricciTensor x (cov (e i) x v) (e j x) +
        cov.ricciTensor x (e i x) (cov (e j) x v) := by
    have h := cov.derivRicciTensor_apply (he_d i) (he_d j) v
    linarith
  have hd_ee' (i j) : mvfderiv I (fun y ↦ cov.ricciTensor y (e' i y) (e' j y)) x v =
      cov.derivRicciTensor x (e' i x) (e' j x) v +
        cov.ricciTensor x (cov (e' i) x v) (e' j x) +
        cov.ricciTensor x (e' i x) (cov (e' j) x v) := by
    have h := cov.derivRicciTensor_apply (he'_d i) (he'_d j) v
    linarith
  -- Connection-term cancellations in the first and second slots.
  have hcancel1 : ∑ i, ∑ j, (cov.ricciTensor x (cov (e i) x v) (e j x) *
        cov.ricciTensor x (e' i x) (e' j x) +
      cov.ricciTensor x (e i x) (e j x) *
        cov.ricciTensor x (cov (e' i) x v) (e' j x)) = 0 := by
    have h1 : ∀ i j, cov.ricciTensor x (cov (e i) x v) (e j x) *
        cov.ricciTensor x (e' i x) (e' j x) =
        ∑ k, inner ℝ (e' k x) (cov (e i) x v) *
          (cov.ricciTensor x (e k x) (e j x) * cov.ricciTensor x (e' i x) (e' j x)) := by
      intro i j
      conv_lhs => rw [← (Riemannian.Tensor.sum_inner_chartDualFrame_smul x hx (cov (e i) x v)).1]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.sum_mul, mul_assoc]
      rfl
    have h2 : ∀ k j, cov.ricciTensor x (e k x) (e j x) *
        cov.ricciTensor x (cov (e' k) x v) (e' j x) =
        ∑ i, inner ℝ (cov (e' k) x v) (e i x) *
          (cov.ricciTensor x (e k x) (e j x) * cov.ricciTensor x (e' i x) (e' j x)) := by
      intro k j
      conv_lhs =>
        rw [← (Riemannian.Tensor.sum_inner_chartDualFrame_smul x hx (cov (e' k) x v)).2]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm (e i x) (cov (e' k) x v)]
      ring
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h1 i j,
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ h2 k j]
    -- Reindex the second sum so both run over `(i, j, k)`.
    have hswap : (∑ k, ∑ j, ∑ i, inner ℝ (cov (e' k) x v) (e i x) *
          (cov.ricciTensor x (e k x) (e j x) * cov.ricciTensor x (e' i x) (e' j x))) =
        ∑ i, ∑ j, ∑ k, inner ℝ (cov (e' k) x v) (e i x) *
          (cov.ricciTensor x (e k x) (e j x) * cov.ricciTensor x (e' i x) (e' j x)) := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hd := hdual_deriv k i
    calc
      inner ℝ (e' k x) (cov (e i) x v) *
          (cov.ricciTensor x (e k x) (e j x) * cov.ricciTensor x (e' i x) (e' j x)) +
        inner ℝ (cov (e' k) x v) (e i x) *
          (cov.ricciTensor x (e k x) (e j x) * cov.ricciTensor x (e' i x) (e' j x))
        = (inner ℝ (cov (e' k) x v) (e i x) + inner ℝ (e' k x) (cov (e i) x v)) *
          (cov.ricciTensor x (e k x) (e j x) * cov.ricciTensor x (e' i x) (e' j x)) := by ring
      _ = 0 := by rw [hd, zero_mul]
  have hcancel2 : ∑ i, ∑ j, (cov.ricciTensor x (e i x) (cov (e j) x v) *
        cov.ricciTensor x (e' i x) (e' j x) +
      cov.ricciTensor x (e i x) (e j x) *
        cov.ricciTensor x (e' i x) (cov (e' j) x v)) = 0 := by
    have h1 : ∀ i j, cov.ricciTensor x (e i x) (cov (e j) x v) *
        cov.ricciTensor x (e' i x) (e' j x) =
        ∑ k, inner ℝ (e' k x) (cov (e j) x v) *
          (cov.ricciTensor x (e i x) (e k x) * cov.ricciTensor x (e' i x) (e' j x)) := by
      intro i j
      conv_lhs => rw [← (Riemannian.Tensor.sum_inner_chartDualFrame_smul x hx (cov (e j) x v)).1]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul, mul_assoc]
      rfl
    have h2 : ∀ i k, cov.ricciTensor x (e i x) (e k x) *
        cov.ricciTensor x (e' i x) (cov (e' k) x v) =
        ∑ j, inner ℝ (cov (e' k) x v) (e j x) *
          (cov.ricciTensor x (e i x) (e k x) * cov.ricciTensor x (e' i x) (e' j x)) := by
      intro i k
      conv_lhs =>
        rw [← (Riemannian.Tensor.sum_inner_chartDualFrame_smul x hx (cov (e' k) x v)).2]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm (e j x) (cov (e' k) x v)]
      ring
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h1 i j,
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ h2 i k]
    have hswap : ∀ i, (∑ k, ∑ j, inner ℝ (cov (e' k) x v) (e j x) *
          (cov.ricciTensor x (e i x) (e k x) * cov.ricciTensor x (e' i x) (e' j x))) =
        ∑ j, ∑ k, inner ℝ (cov (e' k) x v) (e j x) *
          (cov.ricciTensor x (e i x) (e k x) * cov.ricciTensor x (e' i x) (e' j x)) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have hd := hdual_deriv k j
    calc
      inner ℝ (e' k x) (cov (e j) x v) *
          (cov.ricciTensor x (e i x) (e k x) * cov.ricciTensor x (e' i x) (e' j x)) +
        inner ℝ (cov (e' k) x v) (e j x) *
          (cov.ricciTensor x (e i x) (e k x) * cov.ricciTensor x (e' i x) (e' j x))
        = (inner ℝ (cov (e' k) x v) (e j x) + inner ℝ (e' k x) (cov (e j) x v)) *
          (cov.ricciTensor x (e i x) (e k x) * cov.ricciTensor x (e' i x) (e' j x)) := by ring
      _ = 0 := by rw [hd, zero_mul]
  -- Package `u, w ↦ cov.derivRicciTensor x u w v` as a `BilinForm`.
  let DR : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun u w ↦ cov.derivRicciTensor x u w v)
      (fun u₁ u₂ w ↦ by simp) (fun c u w ↦ by simp)
      (fun u w₁ w₂ ↦ by simp) (fun c u w ↦ by simp)
  have hDR1 : ∑ i, ∑ j, cov.derivRicciTensor x (e i x) (e j x) v *
        cov.ricciTensor x (e' i x) (e' j x) =
      hilbertSchmidtInner DR (cov.ricciTensor x) :=
    (hilbertSchmidtInner_eq_sum_chartFrames x hx DR (cov.ricciTensor x)).symm
  have hDR2 : ∑ i, ∑ j, cov.ricciTensor x (e i x) (e j x) *
        cov.derivRicciTensor x (e' i x) (e' j x) v =
      hilbertSchmidtInner (cov.ricciTensor x) DR :=
    (hilbertSchmidtInner_eq_sum_chartFrames x hx (cov.ricciTensor x) DR).symm
  have hsplit : ∑ i, ∑ j, (mvfderiv I (fun y ↦ cov.ricciTensor y (e i y) (e j y)) x v *
        cov.ricciTensor x (e' i x) (e' j x) +
      cov.ricciTensor x (e i x) (e j x) *
        mvfderiv I (fun y ↦ cov.ricciTensor y (e' i y) (e' j y)) x v) =
      (∑ i, ∑ j, cov.derivRicciTensor x (e i x) (e j x) v *
          cov.ricciTensor x (e' i x) (e' j x)) +
      (∑ i, ∑ j, cov.ricciTensor x (e i x) (e j x) *
          cov.derivRicciTensor x (e' i x) (e' j x) v) +
      (∑ i, ∑ j, (cov.ricciTensor x (cov (e i) x v) (e j x) *
          cov.ricciTensor x (e' i x) (e' j x) +
        cov.ricciTensor x (e i x) (e j x) *
          cov.ricciTensor x (cov (e' i) x v) (e' j x))) +
      (∑ i, ∑ j, (cov.ricciTensor x (e i x) (cov (e j) x v) *
          cov.ricciTensor x (e' i x) (e' j x) +
        cov.ricciTensor x (e i x) (e j x) *
          cov.ricciTensor x (e' i x) (cov (e' j) x v))) := by
    simp_rw [hd_ee, hd_ee', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hderiv_eq, hsplit, hDR1, hDR2, hcancel1, hcancel2, add_zero, add_zero,
    hilbertSchmidtInner_comm (cov.ricciTensor x) DR, hilbertSchmidtInner_eq_sum _ _ b]
  simp only [DR, LinearMap.mk₂_apply]
  ring

/-- Pointwise Lichnerowicz identity when scalar curvature and `|Ric|²` are constant:
`(n - 2) ⟨Hess σ, Ric∘⟩ + 2 σ |Ric∘|² = 0`. -/
private theorem pointwise_lichnerowicz_hessian_tracelessRicci
    (hR : ∀ x y : M, (leviCivitaConnection I M).scalarCurvature x =
      (leviCivitaConnection I M).scalarCurvature y)
    (hRicNorm : ∀ x y : M, hilbertSchmidtNormSq ((leviCivitaConnection I M).ricciTensor x) =
      hilbertSchmidtNormSq ((leviCivitaConnection I M).ricciTensor y))
    {σ : M → ℝ} {V : Π x : M, TangentSpace I x} (hV : IsConformalKillingFieldWith I σ V)
    (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x)) :
    ((Module.finrank ℝ E : ℝ) - 2) *
        (∑ k, ∑ l, hessian I σ x (b k) (b l) *
          (leviCivitaConnection I M).tracelessRicciTensor x (b k) (b l)) +
      2 * σ x * hilbertSchmidtNormSq ((leviCivitaConnection I M).tracelessRicciTensor x) = 0 := by
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  have ht' : cov.IsTorsionFree := (isTorsionFree_iff_torsion_eq_zero cov).2 ht
  set Z := cov.tracelessRicciTensor x
  set φ := skewCovariantDeriv I V x
  have hZsymm : ∀ u w, Z u w = Z w u := fun u w ↦
    (IsMetricCompatible.tracelessRicciTensor_comm (cov := cov) hcov ht x u w)
  have hZtr : ∑ k, Z (b k) (b k) = 0 := by
    rw [← TauCeti.bilinFormTrace_eq_sum Z b]
    exact cov.bilinFormTrace_tracelessRicciTensor x
  -- Both `dR(V)` and `d(|Ric|²)(V)` vanish identically.
  have hdR : mvfderiv I cov.scalarCurvature x (V x) = 0 := by
    have hfn : cov.scalarCurvature = fun _ ↦ cov.scalarCurvature x := funext fun y ↦ hR y x
    rw [hfn, mvfderiv_const, _root_.zero_apply]
  have hdNorm : mvfderiv I (fun y ↦ hilbertSchmidtNormSq (cov.ricciTensor y)) x (V x) = 0 := by
    have hfn : (fun y ↦ hilbertSchmidtNormSq (cov.ricciTensor y)) =
        fun _ ↦ hilbertSchmidtNormSq (cov.ricciTensor x) := funext fun y ↦ hRicNorm y x
    rw [hfn, mvfderiv_const, _root_.zero_apply]
  have hDR_Z : ∑ k, ∑ l, cov.derivRicciTensor x (b k) (b l) (V x) * Z (b k) (b l) = 0 := by
    have hnorm := mvfderiv_hilbertSchmidtNormSq_ricciTensor x (V x) b
    rw [hdNorm] at hnorm
    have htr := hcov.sum_derivRicciTensor_self_eq_mvfderiv_scalarCurvature x b (V x)
    rw [hdR] at htr
    have hsplit : ∑ k, ∑ l, cov.derivRicciTensor x (b k) (b l) (V x) * Z (b k) (b l) =
        (∑ k, ∑ l, cov.derivRicciTensor x (b k) (b l) (V x) * cov.ricciTensor x (b k) (b l)) -
        (cov.scalarCurvature x / (Module.finrank ℝ (TangentSpace I x) : ℝ)) *
          (∑ k, cov.derivRicciTensor x (b k) (b k) (V x)) := by
      have hterm (k l) : cov.derivRicciTensor x (b k) (b l) (V x) * Z (b k) (b l) =
          cov.derivRicciTensor x (b k) (b l) (V x) * cov.ricciTensor x (b k) (b l) -
          (cov.scalarCurvature x / (Module.finrank ℝ (TangentSpace I x) : ℝ)) *
            (cov.derivRicciTensor x (b k) (b l) (V x) * inner ℝ (b k) (b l)) := by
        simp only [Z, CovariantDerivative.tracelessRicciTensor_apply]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hsplit, htr, mul_zero, sub_zero]
    linarith
  -- Choose smooth extensions `F k` with `F k x = b k` to compare Yano's formula and `ℒ_V Ric`.
  choose F hF hFeq using fun k ↦ FiberBundle.exists_contMDiff_section_eq I E ∞ (b k)
  have hYano_sum : ∑ k, ∑ l, lieDerivRicci I V (F k) (F l) x * Z (b k) (b l) =
      -((Module.finrank ℝ E : ℝ) - 2) *
        ∑ k, ∑ l, hessian I σ x (b k) (b l) * Z (b k) (b l) := by
    have hterm (k l) : lieDerivRicci I V (F k) (F l) x * Z (b k) (b l) =
        -((Module.finrank ℝ E : ℝ) - 2) * (hessian I σ x (b k) (b l) * Z (b k) (b l)) -
          laplaceBeltrami I σ x * (inner ℝ (b k) (b l) * Z (b k) (b l)) := by
      rw [hV.lieDerivRicci_eq (hF k) (hF l) x, hFeq k, hFeq l]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdiag : ∑ k, ∑ l, inner ℝ (b k) (b l) * Z (b k) (b l) = 0 := by
      rw [← hZtr]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [orthonormal_iff_ite.mp b.orthonormal, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hdiag, mul_zero, sub_zero]
  have hLie_pt (k l) : lieDerivRicci I V (F k) (F l) x =
      cov.derivRicciTensor x (b k) (b l) (V x) + 2 * σ x * cov.ricciTensor x (b k) (b l) +
        cov.ricciTensor x (φ (b k)) (b l) + cov.ricciTensor x (b k) (φ (b l)) := by
    have hD := cov.derivRicciTensor_apply
      ((hF k).mdifferentiableAt (by simp)) ((hF l).mdifferentiableAt (by simp)) (V x)
    have hbr (m) : VectorField.mlieBracket I V (F m) x = cov (F m) x (V x) - cov V x (F m x) :=
      ((isTorsionFree_iff cov).1 ht' (hV.contMDiff.mdifferentiableAt (by simp))
        ((hF m).mdifferentiableAt (by simp))).symm
    rw [lieDerivRicci_def, hbr k, hbr l, hFeq k, hFeq l]
    rw [hFeq k, hFeq l] at hD
    simp only [map_sub, LinearMap.sub_apply]
    rw [hV.leviCivitaConnection_eq_smul_add_skewCovariantDeriv x (b k),
      hV.leviCivitaConnection_eq_smul_add_skewCovariantDeriv x (b l),
      map_add, map_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    dsimp only [cov, φ] at hD ⊢
    linarith
  -- Skew-symmetry cancellation of the `φ` terms paired with `Z`.
  have hskew_Z1 : ∑ k, ∑ l, Z (φ (b k)) (b l) * Z (b k) (b l) = 0 := by
    have hexp : ∑ k, ∑ l, Z (φ (b k)) (b l) * Z (b k) (b l) =
        ∑ k, ∑ l, ∑ m, inner ℝ (b m) (φ (b k)) * (Z (b m) (b l) * Z (b k) (b l)) := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      conv_lhs => rw [← b.sum_repr' (φ (b k))]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.sum_mul, mul_assoc]
    have hneg : ∑ k, ∑ l, ∑ m, inner ℝ (b m) (φ (b k)) * (Z (b m) (b l) * Z (b k) (b l)) =
        -(∑ k, ∑ l, ∑ m, inner ℝ (b m) (φ (b k)) * (Z (b m) (b l) * Z (b k) (b l))) := by
      calc
        ∑ k, ∑ l, ∑ m, inner ℝ (b m) (φ (b k)) * (Z (b m) (b l) * Z (b k) (b l))
          = ∑ m, ∑ l, ∑ k, inner ℝ (b m) (φ (b k)) * (Z (b m) (b l) * Z (b k) (b l)) := by
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = ∑ m, ∑ l, ∑ k, -(inner ℝ (b k) (φ (b m)) * (Z (b k) (b l) * Z (b m) (b l))) := by
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
              Finset.sum_congr rfl fun k _ ↦ ?_
            have hsk := inner_skewCovariantDeriv_right V x (b m) (b k)
            rw [real_inner_comm (b k) (skewCovariantDeriv I V x (b m))] at hsk
            dsimp only [φ]
            rw [hsk]
            ring
        _ = -(∑ k, ∑ l, ∑ m, inner ℝ (b m) (φ (b k)) * (Z (b m) (b l) * Z (b k) (b l))) := by
            simp_rw [Finset.sum_neg_distrib]
    linarith
  have hskew_Ric : ∑ k, ∑ l,
      (cov.ricciTensor x (φ (b k)) (b l) + cov.ricciTensor x (b k) (φ (b l))) * Z (b k) (b l) =
      0 := by
    have hpt (k l) : cov.ricciTensor x (φ (b k)) (b l) + cov.ricciTensor x (b k) (φ (b l)) =
        Z (φ (b k)) (b l) + Z (b k) (φ (b l)) := by
      have h1 := cov.tracelessRicciTensor_apply x (φ (b k)) (b l)
      have h2 := cov.tracelessRicciTensor_apply x (b k) (φ (b l))
      have hsk := inner_skewCovariantDeriv_left V x (b k) (b l)
      dsimp only [Z, φ] at h1 h2 ⊢
      rw [h1, h2, hsk]
      ring
    simp_rw [hpt, add_mul, Finset.sum_add_distrib]
    have hskew_Z2 : ∑ k, ∑ l, Z (b k) (φ (b l)) * Z (b k) (b l) = 0 := by
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_).trans hskew_Z1
      rw [hZsymm (b k) (φ (b l)), hZsymm (b k) (b l)]
    rw [hskew_Z1, hskew_Z2, add_zero]
  have hRic_Z : ∑ k, ∑ l, cov.ricciTensor x (b k) (b l) * Z (b k) (b l) =
      hilbertSchmidtNormSq Z := by
    rw [hilbertSchmidtNormSq_eq_sum Z b]
    have hpt (k l) : cov.ricciTensor x (b k) (b l) * Z (b k) (b l) =
        Z (b k) (b l) ^ 2 +
          (cov.scalarCurvature x / (Module.finrank ℝ (TangentSpace I x) : ℝ)) *
            (inner ℝ (b k) (b l) * Z (b k) (b l)) := by
      have h1 := cov.tracelessRicciTensor_apply x (b k) (b l)
      dsimp only [Z] at h1 ⊢
      rw [h1]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiag : ∑ k, ∑ l, inner ℝ (b k) (b l) * Z (b k) (b l) = 0 := by
      rw [← hZtr]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [orthonormal_iff_ite.mp b.orthonormal, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hdiag, mul_zero, add_zero]
  have hDirect_sum : ∑ k, ∑ l, lieDerivRicci I V (F k) (F l) x * Z (b k) (b l) =
      2 * σ x * hilbertSchmidtNormSq Z := by
    have hpt (k l) : lieDerivRicci I V (F k) (F l) x * Z (b k) (b l) =
        cov.derivRicciTensor x (b k) (b l) (V x) * Z (b k) (b l) +
        (2 * σ x) * (cov.ricciTensor x (b k) (b l) * Z (b k) (b l)) +
        (cov.ricciTensor x (φ (b k)) (b l) + cov.ricciTensor x (b k) (φ (b l))) *
          Z (b k) (b l) := by
      rw [hLie_pt k l]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hDR_Z, hRic_Z, hskew_Ric]
    ring
  linarith

/-- Smoothness of the vector field `y ↦ rieszDual y (Ric∘_y (∇σ_y, ·))` when `σ` is smooth. -/
private theorem contMDiff_rieszDual_tracelessRicci_mgradient
    {σ : M → ℝ} (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) :
    CMDiff ∞ (T% (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y
      (((leviCivitaConnection I M).tracelessRicciTensor y
        (mgradient I σ y)).toContinuousLinearMap))) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  change CMDiff ∞ (T% (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y
    ((cov.tracelessRicciTensor y (mgradient I σ y)).toContinuousLinearMap)))
  have hG : CMDiff ∞ (T% (mgradient I σ)) := contMDiff_mgradient (n := ∞) hσ
  have hR_vec : CMDiff ∞ (T% (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y
      ((cov.ricciTensor y (mgradient I σ y)).toContinuousLinearMap))) := by
    intro y
    refine Riemannian.Tensor.contMDiffAt_rieszDual y (mem_chart_source H y) fun j ↦ ?_
    have hej : ContMDiffAt I I.tangent ∞
        (T% (Riemannian.Tensor.chartLocalFrame (I := I) y j)) y :=
      (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) y j).contMDiffAt
        ((trivializationAt E (TangentSpace I) y).open_baseSet.mem_nhds
          (by simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source H y))
    simpa [LinearMap.coe_toContinuousLinearMap'] using
      cov.contMDiffAt_ricciTensor_apply (hG y) hej
  have heq : (fun y ↦ TotalSpace.mk' E y (Riemannian.Tensor.rieszDual (I := I) y
        ((cov.tracelessRicciTensor y (mgradient I σ y)).toContinuousLinearMap))) =
      fun y ↦ TotalSpace.mk' E y (Riemannian.Tensor.rieszDual (I := I) y
        ((cov.ricciTensor y (mgradient I σ y)).toContinuousLinearMap) -
        (cov.scalarCurvature y / (Module.finrank ℝ E : ℝ)) • mgradient I σ y) := by
    funext y
    congr 1
    apply ext_inner_right ℝ
    intro w
    rw [Riemannian.Tensor.inner_rieszDual, LinearMap.coe_toContinuousLinearMap',
      inner_sub_left, Riemannian.Tensor.inner_rieszDual, LinearMap.coe_toContinuousLinearMap',
      real_inner_smul_left, cov.tracelessRicciTensor_apply, TauCeti.finrank_tangentSpace]
  rw [show (T% (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y
        ((cov.tracelessRicciTensor y (mgradient I σ y)).toContinuousLinearMap))) =
      fun y ↦ TotalSpace.mk' E y (Riemannian.Tensor.rieszDual (I := I) y
        ((cov.ricciTensor y (mgradient I σ y)).toContinuousLinearMap) -
        (cov.scalarCurvature y / (Module.finrank ℝ E : ℝ)) • mgradient I σ y) from heq]
  exact hR_vec.sub_section ((cov.contMDiff_scalarCurvature.div_const _).smul_section hG)

/-- Divergence of `σ • i_{∇σ}(Ric∘)` when scalar curvature is constant:
`div(σ • i_{∇σ} Ric∘) = Ric∘(∇σ, ∇σ) + σ ⟨Hess σ, Ric∘⟩`. -/
private theorem divergence_smul_rieszDual_tracelessRicci_mgradient
    (hR : ∀ x y : M, (leviCivitaConnection I M).scalarCurvature x =
      (leviCivitaConnection I M).scalarCurvature y)
    {σ : M → ℝ} (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) (x : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x)) :
    divergence I (fun y ↦ σ y • Riemannian.Tensor.rieszDual (I := I) y
        (((leviCivitaConnection I M).tracelessRicciTensor y
          (mgradient I σ y)).toContinuousLinearMap)) x =
      (leviCivitaConnection I M).tracelessRicciTensor x (mgradient I σ x) (mgradient I σ x) +
        σ x * ∑ k, ∑ l, hessian I σ x (b k) (b l) *
          (leviCivitaConnection I M).tracelessRicciTensor x (b k) (b l) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  have hG : CMDiff ∞ (T% (mgradient I σ)) := contMDiff_mgradient (n := ∞) hσ
  let Z_vec : Π y : M, TangentSpace I y := fun y ↦
    Riemannian.Tensor.rieszDual (I := I) y
      ((cov.tracelessRicciTensor y (mgradient I σ y)).toContinuousLinearMap)
  have hZ_sm : CMDiff ∞ (T% Z_vec) := contMDiff_rieszDual_tracelessRicci_mgradient hσ
  have hdiv_smul : divergence I (fun y ↦ σ y • Z_vec y) x =
      mvfderiv I σ x (Z_vec x) + σ x * divergence I Z_vec x := by
    have h := divergence_smul_function I σ Z_vec x
      (hσ.mdifferentiableAt (by simp)) (hZ_sm.mdifferentiableAt (by simp))
    change divergence I (σ • Z_vec) x = _
    linarith
  have hdσ_Z : mvfderiv I σ x (Z_vec x) =
      cov.tracelessRicciTensor x (mgradient I σ x) (mgradient I σ x) := by
    rw [← inner_mgradient, real_inner_comm, Riemannian.Tensor.inner_rieszDual,
      LinearMap.coe_toContinuousLinearMap']
  -- Compute `divergence I Z_vec x` in the orthonormal basis `b`.
  choose F hF hFeq using fun k ↦ FiberBundle.exists_contMDiff_section_eq I E ∞ (b k)
  have hRconst : ∀ y : M, cov.scalarCurvature y = cov.scalarCurvature x := fun y ↦ hR y x
  have hterm (k) : inner ℝ (cov Z_vec x (b k)) (b k) =
      cov.derivRicciTensor x (mgradient I σ x) (b k) (b k) +
        cov.tracelessRicciTensor x (cov (mgradient I σ) x (b k)) (b k) := by
    have hZd : MDiffAt (T% Z_vec) x := hZ_sm.mdifferentiableAt (by simp)
    have hGd : MDiffAt (T% (mgradient I σ)) x := hG.mdifferentiableAt (by simp)
    have hFd : MDiffAt (T% (F k)) x := (hF k).mdifferentiableAt (by simp)
    have hm := hcov.mvfderiv_inner_eq (x := x) (F k) hZd hFd
    have hpair : (fun y ↦ inner ℝ (Z_vec y) (F k y)) =
        (fun y ↦ cov.ricciTensor y (mgradient I σ y) (F k y)) -
          fun y ↦ (cov.scalarCurvature x / (Module.finrank ℝ E : ℝ)) •
            inner ℝ (mgradient I σ y) (F k y) := by
      funext y
      simp only [Z_vec, Pi.sub_apply, smul_eq_mul, Riemannian.Tensor.inner_rieszDual,
        LinearMap.coe_toContinuousLinearMap', cov.tracelessRicciTensor_apply,
        TauCeti.finrank_tangentSpace, hRconst y]
    have hRd : MDiffAt (fun y ↦ cov.ricciTensor y (mgradient I σ y) (F k y)) x :=
      (cov.contMDiffAt_ricciTensor_apply (hG x) (hF k x)).mdifferentiableAt (by simp)
    have hId : MDiffAt (fun y ↦ (cov.scalarCurvature x / (Module.finrank ℝ E : ℝ)) •
        inner ℝ (mgradient I σ y) (F k y)) x :=
      mdifferentiableAt_const.mul (mdifferentiableAt_inner hGd hFd)
    have hD := cov.derivRicciTensor_apply hGd hFd (b k)
    have hGI := hcov.mvfderiv_inner_eq (x := x) (F k) hGd hFd
    rw [hpair, mvfderiv_sub hRd hId, _root_.sub_apply,
      mvfderiv_const_smul (mdifferentiableAt_inner hGd hFd), smul_apply, smul_eq_mul, hGI] at hm
    simp only [hFeq k, Z_vec, Riemannian.Tensor.inner_rieszDual,
      LinearMap.coe_toContinuousLinearMap', cov.tracelessRicciTensor_apply,
      TauCeti.finrank_tangentSpace] at hm hD ⊢
    dsimp only [cov] at hm hD ⊢
    linarith
  have hdiv_Z : divergence I Z_vec x =
      ∑ k, ∑ l, hessian I σ x (b k) (b l) * cov.tracelessRicciTensor x (b k) (b l) := by
    rw [divergence_eq_sum_inner I Z_vec x b, Finset.sum_congr rfl fun k _ ↦ hterm k,
      Finset.sum_add_distrib]
    have hbi : ∑ k, cov.derivRicciTensor x (mgradient I σ x) (b k) (b k) = 0 := by
      have h1 := hcov.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht x b
        (mgradient I σ x)
      have hdR0 : mvfderiv I cov.scalarCurvature x (mgradient I σ x) = 0 := by
        have hfn : cov.scalarCurvature = fun _ ↦ cov.scalarCurvature x := funext hRconst
        rw [hfn, mvfderiv_const, _root_.zero_apply]
      have hcomm : ∑ k, cov.derivRicciTensor x (mgradient I σ x) (b k) (b k) =
          ∑ k, cov.derivRicciTensor x (b k) (mgradient I σ x) (b k) :=
        Finset.sum_congr rfl fun k _ ↦
          congrArg (fun L ↦ L (b k)) (hcov.derivRicciTensor_comm ht x (mgradient I σ x) (b k))
      linarith
    rw [hbi, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [← b.sum_repr' (cov (mgradient I σ) x (b k))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_comm (cov (mgradient I σ) x (b k)) (b l), ← hessian_def,
      IsMetricCompatible.tracelessRicciTensor_comm (cov := cov) hcov ht x (b l) (b k)]
  rw [hdiv_smul, hdσ_Z, hdiv_Z]

/-- Smoothness (hence continuity) of `tracelessHessianSqNorm I f` for smooth `f`. -/
private theorem continuous_tracelessHessianSqNorm (hdim : 0 < Module.finrank ℝ E)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    Continuous (tracelessHessianSqNorm I f) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient (n := ∞) hf
  have hN : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖mgradient I f y‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using contMDiff_inner_mgradient (n := ∞) hf hf
  have hL : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I f) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hf
  have hLN : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I (fun y ↦ ‖mgradient I f y‖ ^ 2)) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hN
  have hdL : Continuous fun x ↦ mvfderiv I (laplaceBeltrami I f) x (mgradient I f x) :=
    ((hL.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hG).continuous
  have hRic_sm : ContMDiff I 𝓘(ℝ) ∞
      (fun x ↦ cov.ricciTensor x (mgradient I f x) (mgradient I f x)) :=
    fun x ↦ cov.contMDiffAt_ricciTensor_apply (hG x) (hG x)
  have hRic : Continuous fun x ↦ cov.ricciTensor x (mgradient I f x) (mgradient I f x) :=
    hRic_sm.continuous
  have hfn : tracelessHessianSqNorm I f = fun x ↦
      (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖mgradient I f y‖ ^ 2) x -
        laplaceBeltrami I f x ^ 2 / (Module.finrank ℝ E : ℝ) -
        mvfderiv I (laplaceBeltrami I f) x (mgradient I f x) -
        cov.ricciTensor x (mgradient I f x) (mgradient I f x) := by
    funext x
    have h := laplaceBeltrami_norm_sq_mgradient_traceless I hf x
    rw [inner_mgradient] at h
    linarith
  rw [hfn]
  have _ := hdim
  exact (((continuous_const.mul hLN.continuous).sub
    ((hL.continuous.pow 2).div_const _)).sub hdL).sub hRic

end PointwiseLichnerowicz

/-! ### 2. Lichnerowicz's 1964 integral identity and Einstein/Obata rigidity -/

section GlobalLichnerowicz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Lichnerowicz's 1964 conformal integral identity**: on a closed smooth Riemannian manifold
$(M, g)$ of dimension $n \ge 2$ with constant scalar curvature $R$ and constant Ricci norm
squared $|\mathrm{Ric}|^2$, every conformal Killing vector field $V$ with conformal factor $\sigma$
satisfies
$$(n - 2)\int_M \left|\mathrm{Hess}\,\sigma - \frac{\Delta\sigma}{n} g\right|^2 \, dv_g
  + 2\int_M \sigma^2 |\mathring{\mathrm{Ric}}|^2 \, dv_g = 0.$$ -/
theorem lichnerowicz_conformal_integral_identity
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hR : ∀ x y : M, (leviCivitaConnection I M).scalarCurvature x =
      (leviCivitaConnection I M).scalarCurvature y)
    (hRicNorm : ∀ x y : M, hilbertSchmidtNormSq ((leviCivitaConnection I M).ricciTensor x) =
      hilbertSchmidtNormSq ((leviCivitaConnection I M).ricciTensor y))
    {σ : M → ℝ} {V : Π x : M, TangentSpace I x} (hV : IsConformalKillingFieldWith I σ V) :
    ((Module.finrank ℝ E : ℝ) - 2) * ∫ x, tracelessHessianSqNorm I σ x ∂riemannianVolume I M +
      2 * ∫ x, σ x ^ 2 * hilbertSchmidtNormSq ((leviCivitaConnection I M).tracelessRicciTensor x)
        ∂riemannianVolume I M = 0 := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  have hpos : 0 < Module.finrank ℝ E := by omega
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hpos
  have hn1_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    linarith
  have hσ : ContMDiff I 𝓘(ℝ) ∞ σ := hV.contMDiff_conformalFactor hpos
  have hG : CMDiff ∞ (T% (mgradient I σ)) := contMDiff_mgradient (n := ∞) hσ
  -- Pick a base point or handle empty `M` cleanly.
  by_cases hne : Nonempty M
  · obtain ⟨x₀⟩ := hne
    set R₀ := cov.scalarCurvature x₀
    have hR0 : ∀ x : M, cov.scalarCurvature x = R₀ := fun x ↦ hR x x₀
    have hΔσ (x : M) : laplaceBeltrami I σ x = -(R₀ / ((Module.finrank ℝ E : ℝ) - 1)) * σ x := by
      have hL := hV.laplaceBeltrami_conformalFactor_eq x
      have hdR : mvfderiv I cov.scalarCurvature x (V x) = 0 := by
        have hfn : cov.scalarCurvature = fun _ ↦ R₀ := funext hR0
        rw [hfn, mvfderiv_const, _root_.zero_apply]
      rw [hdR, hR0 x] at hL
      have hn1_ne : ((Module.finrank ℝ E : ℝ) - 1) ≠ 0 := hn1_pos.ne'
      field_simp at hL ⊢
      linarith
    -- Step 1: Green energy identity gives `∫ ‖∇σ‖² = (R₀ / (n - 1)) ∫ σ²`.
    have hgreen : ∫ x, ‖mgradient I σ x‖ ^ 2 ∂riemannianVolume I M =
        (R₀ / ((Module.finrank ℝ E : ℝ) - 1)) * ∫ x, σ x ^ 2 ∂riemannianVolume I M := by
      have hg := integral_mul_laplaceBeltrami (hσ.of_le (by simp))
        (HasCompactSupport.of_compactSpace _) (hσ.of_le (by simp))
      have hlhs : (fun x ↦ inner ℝ (mgradient I σ x) (mgradient I σ x)) =
          fun x ↦ ‖mgradient I σ x‖ ^ 2 :=
        funext fun x ↦ real_inner_self_eq_norm_sq _
      have hrhs : (fun x ↦ σ x * laplaceBeltrami I σ x) =
          fun x ↦ -(R₀ / ((Module.finrank ℝ E : ℝ) - 1)) * σ x ^ 2 := by
        funext x; rw [hΔσ x]; ring
      rw [hlhs, hrhs, integral_const_mul] at hg
      linarith
    -- Step 2: Integrated Bochner gives `∫ |Hess∘ σ|² + ∫ Ric∘(∇σ, ∇σ) = 0`.
    have hboch_Z : ∫ x, tracelessHessianSqNorm I σ x ∂riemannianVolume I M +
        ∫ x, cov.tracelessRicciTensor x (mgradient I σ x) (mgradient I σ x)
          ∂riemannianVolume I M = 0 := by
      let b (x : M) : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
        (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
          (finCongr (TauCeti.finrank_tangentSpace (I := I) x))
      have hb := integral_sum_hessian_sq_add_ricci hσ (HasCompactSupport.of_compactSpace _) b
      have hpt (x : M) : (∑ i, ∑ j, hessian I σ x (b x i) (b x j) ^ 2) +
          cov.ricciTensor x (mgradient I σ x) (mgradient I σ x) =
          tracelessHessianSqNorm I σ x +
          cov.tracelessRicciTensor x (mgradient I σ x) (mgradient I σ x) +
          (laplaceBeltrami I σ x ^ 2 / (Module.finrank ℝ E : ℝ) +
            (R₀ / (Module.finrank ℝ E : ℝ)) * ‖mgradient I σ x‖ ^ 2) := by
        have hh := hessianSqNorm_eq_tracelessHessianSqNorm_add I σ x
        have hhs : ∑ i, ∑ j, hessian I σ x (b x i) (b x j) ^ 2 = hessianSqNorm I σ x := by
          rw [← hilbertSchmidtNormSq_hessianBilin,
            hilbertSchmidtNormSq_eq_sum (hessianBilin I σ x) (b x)]
          rfl
        have htr := cov.tracelessRicciTensor_apply x (mgradient I σ x) (mgradient I σ x)
        rw [TauCeti.finrank_tangentSpace, hR0 x, real_inner_self_eq_norm_sq] at htr
        linarith
      have hint_th : Integrable (tracelessHessianSqNorm I σ) (riemannianVolume I M) :=
        (continuous_tracelessHessianSqNorm hpos hσ).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcont_Z : Continuous fun x ↦
          cov.tracelessRicciTensor x (mgradient I σ x) (mgradient I σ x) := by
        have hRic_sm : ContMDiff I 𝓘(ℝ) ∞
            (fun x ↦ cov.ricciTensor x (mgradient I σ x) (mgradient I σ x)) :=
          fun x ↦ cov.contMDiffAt_ricciTensor_apply (hG x) (hG x)
        have hN : Continuous fun x ↦ ‖mgradient I σ x‖ ^ 2 := by
          have := (contMDiff_inner_mgradient (n := ∞) hσ hσ).continuous
          simpa only [real_inner_self_eq_norm_sq] using this
        have hfn : (fun x ↦ cov.tracelessRicciTensor x (mgradient I σ x) (mgradient I σ x)) =
            fun x ↦ cov.ricciTensor x (mgradient I σ x) (mgradient I σ x) -
              (R₀ / (Module.finrank ℝ E : ℝ)) * ‖mgradient I σ x‖ ^ 2 := by
          funext x
          rw [cov.tracelessRicciTensor_apply, TauCeti.finrank_tangentSpace, hR0 x,
            real_inner_self_eq_norm_sq]
        rw [hfn]
        exact hRic_sm.continuous.sub (continuous_const.mul hN)
      have hint_Z : Integrable
          (fun x ↦ cov.tracelessRicciTensor x (mgradient I σ x) (mgradient I σ x))
          (riemannianVolume I M) :=
        hcont_Z.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_Δ2 : Integrable (fun x ↦ laplaceBeltrami I σ x ^ 2) (riemannianVolume I M) :=
        ((contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞)
          (by simp) (by simp) hσ).continuous.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hint_Δ2_div : Integrable
          (fun x ↦ laplaceBeltrami I σ x ^ 2 / (Module.finrank ℝ E : ℝ))
          (riemannianVolume I M) :=
        hint_Δ2.div_const _
      have hint_N : Integrable (fun x ↦ ‖mgradient I σ x‖ ^ 2) (riemannianVolume I M) := by
        have hN : Continuous fun x ↦ ‖mgradient I σ x‖ ^ 2 := by
          have := (contMDiff_inner_mgradient (n := ∞) hσ hσ).continuous
          simpa only [real_inner_self_eq_norm_sq] using this
        exact hN.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_cN : Integrable (fun x ↦ (R₀ / (Module.finrank ℝ E : ℝ)) * ‖mgradient I σ x‖ ^ 2)
          (riemannianVolume I M) :=
        hint_N.const_mul _
      have hint_12 : Integrable (fun x ↦ tracelessHessianSqNorm I σ x +
          cov.tracelessRicciTensor x (mgradient I σ x) (mgradient I σ x)) (riemannianVolume I M) :=
        hint_th.add hint_Z
      have hint_34 : Integrable (fun x ↦ laplaceBeltrami I σ x ^ 2 / (Module.finrank ℝ E : ℝ) +
          (R₀ / (Module.finrank ℝ E : ℝ)) * ‖mgradient I σ x‖ ^ 2) (riemannianVolume I M) :=
        hint_Δ2_div.add hint_cN
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
        integral_add hint_12 hint_34, integral_add hint_th hint_Z,
        integral_add hint_Δ2_div hint_cN, integral_div, integral_const_mul, hgreen] at hb
      have hΔ2_eq : ∫ x, laplaceBeltrami I σ x ^ 2 ∂riemannianVolume I M =
          (R₀ / ((Module.finrank ℝ E : ℝ) - 1)) ^ 2 * ∫ x, σ x ^ 2 ∂riemannianVolume I M := by
        have hfn : (fun x ↦ laplaceBeltrami I σ x ^ 2) =
            fun x ↦ (R₀ / ((Module.finrank ℝ E : ℝ) - 1)) ^ 2 * σ x ^ 2 := by
          funext x; rw [hΔσ x]; ring
        rw [hfn, integral_const_mul]
      rw [hΔ2_eq] at hb
      have hcancel : (R₀ / ((Module.finrank ℝ E : ℝ) - 1)) ^ 2 *
            (∫ x, σ x ^ 2 ∂riemannianVolume I M) / (Module.finrank ℝ E : ℝ) +
          R₀ / (Module.finrank ℝ E : ℝ) *
            (R₀ / ((Module.finrank ℝ E : ℝ) - 1) * ∫ x, σ x ^ 2 ∂riemannianVolume I M) =
          (R₀ / ((Module.finrank ℝ E : ℝ) - 1)) ^ 2 * ∫ x, σ x ^ 2 ∂riemannianVolume I M := by
        have hn_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := hn_pos.ne'
        have hn1_ne : ((Module.finrank ℝ E : ℝ) - 1) ≠ 0 := hn1_pos.ne'
        field_simp
        ring
      linarith
    -- Step 3: Integrate `div(σ • i_{∇σ} Ric∘) = 0` and substitute pointwise Lichnerowicz.
    have hW_sm : CMDiff ∞ (T% (fun y ↦ σ y • Riemannian.Tensor.rieszDual (I := I) y
        ((cov.tracelessRicciTensor y (mgradient I σ y)).toContinuousLinearMap))) :=
      hσ.smul_section (contMDiff_rieszDual_tracelessRicci_mgradient hσ)
    have hdiv0 := integral_divergence_eq_zero (hW_sm.of_le (by simp))
      (HasCompactSupport.of_compactSpace _)
    have hdiv_pt (x : M) :
        ((Module.finrank ℝ E : ℝ) - 2) *
          divergence I (fun y ↦ σ y • Riemannian.Tensor.rieszDual (I := I) y
            ((cov.tracelessRicciTensor y (mgradient I σ y)).toContinuousLinearMap)) x =
        ((Module.finrank ℝ E : ℝ) - 2) *
          cov.tracelessRicciTensor x (mgradient I σ x) (mgradient I σ x) -
          2 * (σ x ^ 2 * hilbertSchmidtNormSq (cov.tracelessRicciTensor x)) := by
      let b := stdOrthonormalBasis ℝ (TangentSpace I x)
      have hd := divergence_smul_rieszDual_tracelessRicci_mgradient hR hσ x b
      have hp := pointwise_lichnerowicz_hessian_tracelessRicci hR hRicNorm hV x b
      rw [hd]
      have hmul := congrArg (fun t ↦ σ x * t) hp
      linarith
    have hcont_Z : Continuous fun x ↦
        cov.tracelessRicciTensor x (mgradient I σ x) (mgradient I σ x) := by
      have hRic_sm : ContMDiff I 𝓘(ℝ) ∞
          (fun x ↦ cov.ricciTensor x (mgradient I σ x) (mgradient I σ x)) :=
        fun x ↦ cov.contMDiffAt_ricciTensor_apply (hG x) (hG x)
      have hN : Continuous fun x ↦ ‖mgradient I σ x‖ ^ 2 := by
        have := (contMDiff_inner_mgradient (n := ∞) hσ hσ).continuous
        simpa only [real_inner_self_eq_norm_sq] using this
      have hfn : (fun x ↦ cov.tracelessRicciTensor x (mgradient I σ x) (mgradient I σ x)) =
          fun x ↦ cov.ricciTensor x (mgradient I σ x) (mgradient I σ x) -
            (R₀ / (Module.finrank ℝ E : ℝ)) * ‖mgradient I σ x‖ ^ 2 := by
        funext x
        rw [cov.tracelessRicciTensor_apply, TauCeti.finrank_tangentSpace, hR0 x,
          real_inner_self_eq_norm_sq]
      rw [hfn]
      exact hRic_sm.continuous.sub (continuous_const.mul hN)
    have hint_cZ : Integrable (fun x ↦ ((Module.finrank ℝ E : ℝ) - 2) *
        cov.tracelessRicciTensor x (mgradient I σ x) (mgradient I σ x)) (riemannianVolume I M) :=
      (continuous_const.mul hcont_Z).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_2sZ : Integrable (fun x ↦ 2 * (σ x ^ 2 *
        hilbertSchmidtNormSq (cov.tracelessRicciTensor x))) (riemannianVolume I M) :=
      (continuous_const.mul ((hσ.continuous.pow 2).mul
        cov.continuous_tracelessRicciTensor_hilbertSchmidtNormSq)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h0' : ∫ x, (((Module.finrank ℝ E : ℝ) - 2) *
        cov.tracelessRicciTensor x (mgradient I σ x) (mgradient I σ x) -
        2 * (σ x ^ 2 * hilbertSchmidtNormSq (cov.tracelessRicciTensor x)))
        ∂riemannianVolume I M = 0 := by
      have h1 : ∫ x, ((Module.finrank ℝ E : ℝ) - 2) *
          divergence I (fun y ↦ σ y • Riemannian.Tensor.rieszDual (I := I) y
            ((cov.tracelessRicciTensor y (mgradient I σ y)).toContinuousLinearMap)) x
          ∂riemannianVolume I M = 0 := by
        rw [integral_const_mul, hdiv0, mul_zero]
      rwa [integral_congr_ae (Filter.Eventually.of_forall hdiv_pt)] at h1
    rw [integral_sub hint_cZ hint_2sZ, integral_const_mul, integral_const_mul] at h0'
    have hboch_mul := congrArg (fun t ↦ ((Module.finrank ℝ E : ℝ) - 2) * t) hboch_Z
    linarith
  · rw [not_nonempty_iff] at hne
    have h1 : (fun x : M ↦ tracelessHessianSqNorm I σ x) = fun _ ↦ 0 :=
      funext fun x ↦ hne.elim x
    have h2 : (fun x : M ↦ σ x ^ 2 * hilbertSchmidtNormSq (cov.tracelessRicciTensor x)) =
        fun _ ↦ 0 := funext fun x ↦ hne.elim x
    rw [h1, h2, integral_zero]
    ring

/-- **Lichnerowicz's 1964 Einstein and Obata-equation rigidity**: on a closed connected smooth
Riemannian manifold $(M, g)$ of dimension $n \ge 3$ with constant scalar curvature $R$ and constant
Ricci norm squared $|\mathrm{Ric}|^2$, if $V$ is a non-Killing conformal Killing vector field with
conformal factor $\sigma$, then:
1. $R > 0$ everywhere;
2. $(M, g)$ is Einstein (`(leviCivitaConnection I M).IsEinstein`);
3. $\sigma$ is non-constant and satisfies Obata's Hessian equation
   $\mathrm{Hess}\,\sigma(u, v) = -\frac{R}{n(n-1)}\sigma(x)\langle u, v\rangle$ everywhere. -/
theorem isEinstein_of_const_scalarCurvature_of_const_ricciNormSq_of_conformal
    [PreconnectedSpace M] (hdim : 3 ≤ Module.finrank ℝ E)
    (hR : ∀ x y : M, (leviCivitaConnection I M).scalarCurvature x =
      (leviCivitaConnection I M).scalarCurvature y)
    (hRicNorm : ∀ x y : M, hilbertSchmidtNormSq ((leviCivitaConnection I M).ricciTensor x) =
      hilbertSchmidtNormSq ((leviCivitaConnection I M).ricciTensor y))
    {σ : M → ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsConformalKillingFieldWith I σ V) (hnotK : ¬ IsKillingField I V) :
    (∀ x : M, 0 < (leviCivitaConnection I M).scalarCurvature x) ∧
      (leviCivitaConnection I M).IsEinstein ∧
      (∃ x y : M, σ x ≠ σ y) ∧
      ∀ (x : M) (u v : TangentSpace I x),
        hessian I σ x u v =
          -((leviCivitaConnection I M).scalarCurvature x /
            ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))) *
            σ x * inner ℝ u v := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  have hpos : 0 < Module.finrank ℝ E := by omega
  have hdim2 : 2 ≤ Module.finrank ℝ E := by omega
  have hσ : ContMDiff I 𝓘(ℝ) ∞ σ := hV.contMDiff_conformalFactor hpos
  -- Step 1: `σ` cannot be constant (else `V` is homothetic, hence Killing on compact `M`).
  have hσ_nonconst : ∃ x y : M, σ x ≠ σ y := by
    by_contra hconst
    push Not at hconst
    by_cases hne : Nonempty M
    · obtain ⟨x₀⟩ := hne
      have hhom : IsHomotheticFieldWith I (σ x₀) V := by
        rw [isHomotheticFieldWith_iff]
        exact hV.congr fun x ↦ hconst x x₀
      exact hnotK hhom.isKillingField_of_compactSpace
    · rw [not_nonempty_iff] at hne
      exact hnotK ⟨hV.contMDiff, fun _ _ _ _ x ↦ hne.elim x⟩
  obtain ⟨x₁, x₂, hσ12⟩ := hσ_nonconst
  set R₀ := cov.scalarCurvature x₁
  have hR0 : ∀ x : M, cov.scalarCurvature x = R₀ := fun x ↦ hR x x₁
  -- Step 2: `Δσ = -(R₀ / (n - 1)) σ` and `R₀ > 0`.
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hpos
  have hn1_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    linarith
  have hΔσ (x : M) : laplaceBeltrami I σ x = -(R₀ / ((Module.finrank ℝ E : ℝ) - 1)) * σ x := by
    have hL := hV.laplaceBeltrami_conformalFactor_eq x
    have hdR : mvfderiv I cov.scalarCurvature x (V x) = 0 := by
      have hfn : cov.scalarCurvature = fun _ ↦ R₀ := funext hR0
      rw [hfn, mvfderiv_const, _root_.zero_apply]
    rw [hdR, hR0 x] at hL
    have hn1_ne : ((Module.finrank ℝ E : ℝ) - 1) ≠ 0 := hn1_pos.ne'
    field_simp at hL ⊢
    linarith
  have hgrad_pos : 0 < ∫ x, ‖mgradient I σ x‖ ^ 2 ∂riemannianVolume I M := by
    have hcontN : Continuous fun x ↦ ‖mgradient I σ x‖ ^ 2 := by
      have := (contMDiff_inner_mgradient (n := ∞) hσ hσ).continuous
      simpa only [real_inner_self_eq_norm_sq] using this
    have hge : 0 ≤ ∫ x, ‖mgradient I σ x‖ ^ 2 ∂riemannianVolume I M :=
      integral_nonneg fun _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hge fun h0 ↦ hσ12 ?_
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hcontN.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp h0.symm
    have hzero := (hcontN.ae_eq_iff_eq (riemannianVolume I M) continuous_zero).mp hae
    apply (hσ.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero _ x₁ x₂
    intro z
    ext u
    have hz : ‖mgradient I σ z‖ ^ 2 = 0 := congrFun hzero z
    have hG0 : mgradient I σ z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    change mvfderiv I σ z u = 0
    rw [← inner_mgradient, hG0, inner_zero_left]
  have hgreen : ∫ x, ‖mgradient I σ x‖ ^ 2 ∂riemannianVolume I M =
      (R₀ / ((Module.finrank ℝ E : ℝ) - 1)) * ∫ x, σ x ^ 2 ∂riemannianVolume I M := by
    have hg := integral_mul_laplaceBeltrami (hσ.of_le (by simp))
      (HasCompactSupport.of_compactSpace _) (hσ.of_le (by simp))
    have hlhs : (fun x ↦ inner ℝ (mgradient I σ x) (mgradient I σ x)) =
        fun x ↦ ‖mgradient I σ x‖ ^ 2 :=
      funext fun x ↦ real_inner_self_eq_norm_sq _
    have hrhs : (fun x ↦ σ x * laplaceBeltrami I σ x) =
        fun x ↦ -(R₀ / ((Module.finrank ℝ E : ℝ) - 1)) * σ x ^ 2 := by
      funext x; rw [hΔσ x]; ring
    rw [hlhs, hrhs, integral_const_mul] at hg
    linarith
  have hR0_pos : 0 < R₀ := by
    have hσ2_nonneg : 0 ≤ ∫ x, σ x ^ 2 ∂riemannianVolume I M := integral_nonneg fun _ ↦ sq_nonneg _
    by_contra hle
    push Not at hle
    have hprod_nonpos : (R₀ / ((Module.finrank ℝ E : ℝ) - 1)) *
        ∫ x, σ x ^ 2 ∂riemannianVolume I M ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hle hn1_pos.le) hσ2_nonneg
    linarith
  -- Step 3: Lichnerowicz's integral identity forces both non-negative integrals to vanish.
  have hlich := lichnerowicz_conformal_integral_identity hdim2 hR hRicNorm hV
  have hn2_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    linarith
  have hI1_nonneg : 0 ≤ ∫ x, tracelessHessianSqNorm I σ x ∂riemannianVolume I M :=
    integral_nonneg fun x ↦ tracelessHessianSqNorm_nonneg I σ x
  have hI2_nonneg : 0 ≤ ∫ x, σ x ^ 2 * hilbertSchmidtNormSq (cov.tracelessRicciTensor x)
      ∂riemannianVolume I M :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hilbertSchmidtNormSq_nonneg _)
  have hI1_zero : ∫ x, tracelessHessianSqNorm I σ x ∂riemannianVolume I M = 0 := by nlinarith
  have hI2_zero : ∫ x, σ x ^ 2 * hilbertSchmidtNormSq (cov.tracelessRicciTensor x)
      ∂riemannianVolume I M = 0 := by nlinarith
  -- Pointwise vanishing of `tracelessHessianSqNorm I σ`.
  have hth_zero : ∀ x : M, tracelessHessianSqNorm I σ x = 0 := by
    have hcont := continuous_tracelessHessianSqNorm hpos hσ
    have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ tracelessHessianSqNorm_nonneg I σ x)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hI1_zero
    exact fun x ↦ congrFun ((hcont.ae_eq_iff_eq (riemannianVolume I M) continuous_zero).mp hae) x
  -- Pointwise vanishing of `σ² |Ric∘|²`, hence `|Ric∘|² = 0` everywhere (since it is constant).
  have hZ_zero : cov.IsEinstein := by
    have hcont : Continuous fun x ↦ σ x ^ 2 * hilbertSchmidtNormSq (cov.tracelessRicciTensor x) :=
      (hσ.continuous.pow 2).mul cov.continuous_tracelessRicciTensor_hilbertSchmidtNormSq
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun x ↦ mul_nonneg (sq_nonneg _) (hilbertSchmidtNormSq_nonneg _))
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hI2_zero
    have hpt : ∀ x : M, σ x ^ 2 * hilbertSchmidtNormSq (cov.tracelessRicciTensor x) = 0 :=
      fun x ↦ congrFun ((hcont.ae_eq_iff_eq (riemannianVolume I M) continuous_zero).mp hae) x
    obtain ⟨x_nz, hσ_nz⟩ : ∃ x : M, σ x ≠ 0 := by
      by_cases h1 : σ x₁ = 0
      · exact ⟨x₂, fun h2 ↦ hσ12 (h1.trans h2.symm)⟩
      · exact ⟨x₁, h1⟩
    have hZ_xnz : hilbertSchmidtNormSq (cov.tracelessRicciTensor x_nz) = 0 :=
      (mul_eq_zero.mp (hpt x_nz)).resolve_left (pow_ne_zero 2 hσ_nz)
    rw [cov.isEinstein_iff]
    intro x
    rw [cov.isEinsteinAt_iff, ← hilbertSchmidtNormSq_eq_zero_iff]
    have h1 := cov.ricciTensor_hilbertSchmidtNormSq_eq x
      (by rw [TauCeti.finrank_tangentSpace]; exact hpos)
    have h2 := cov.ricciTensor_hilbertSchmidtNormSq_eq x_nz
      (by rw [TauCeti.finrank_tangentSpace]; exact hpos)
    rw [TauCeti.finrank_tangentSpace] at h1 h2
    have hRN : hilbertSchmidtNormSq (cov.ricciTensor x) =
        hilbertSchmidtNormSq (cov.ricciTensor x_nz) := hRicNorm x x_nz
    have hRS : cov.scalarCurvature x = cov.scalarCurvature x_nz := hR x x_nz
    rw [hRS] at h1
    linarith
  refine ⟨fun x ↦ by rw [hR0 x]; exact hR0_pos, hZ_zero, ⟨x₁, x₂, hσ12⟩, fun x u v ↦ ?_⟩
  have hh := (tracelessHessianSqNorm_eq_zero_iff I σ x).mp (hth_zero x) u v
  rw [hh, hΔσ x, hR0 x]
  have hn_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := hn_pos.ne'
  have hn1_ne : ((Module.finrank ℝ E : ℝ) - 1) ≠ 0 := hn1_pos.ne'
  field_simp

end GlobalLichnerowicz

end RiemannianGeometry
