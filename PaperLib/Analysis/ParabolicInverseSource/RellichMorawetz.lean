module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.ParabolicInverseSource.Weights

import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Pointwise Rellich--Morawetz Parabolic Carleman Divergence Identity

This module establishes the dimension-independent ($n \ge 1$) symmetric--skew decomposition of the
exponentially conjugated heat operator and its exact pointwise Rellich--Morawetz divergence
identity:

1. **Symmetric--skew splitting**: `carlemanConjPot` ($q = \|\nabla_x \psi\|^2 + \partial_t \psi$),
   `carlemanSymOp` ($M_1 v = -\Delta_x v - q v$), `carlemanSkewOp` ($M_2 v = \partial_t v +
   2 \langle \nabla_x \psi, \nabla_x v \rangle + 2 (\Delta_x \psi) v$), and the exact additive
   decomposition `carlemanSymOp_add_carlemanSkewOp`.
2. **Space-time regularity helpers**: `contDiff_deriv_time`, `contDiff_gradient_space`,
   `contDiff_laplacian_space`, `contDiff_carlemanConjPot`, `contDiff_carlemanFluxField`,
   `continuous_deriv_carlemanEnergy`, and `hasDerivAt_carlemanEnergy_time`.
3. **Pointwise divergence identity**: `carlemanFluxField`, `carlemanZeroOrderPot`, and
   `carleman_pointwise_identity` decomposing $2 (M_1 v)(M_2 v)$ into a time derivative, a spatial
   Fr\'echet divergence, a Hessian quadratic form, and a zero-order bulk potential.
4. **Boundary normal-flux reduction**: `inner_carlemanFluxField_eq_of_boundary_zero`, showing that
   under homogeneous Dirichlet data with normal-aligned gradient the outward normal flux simplifies
   to $2 \langle \nabla_x \psi, \nu \rangle (\partial_\nu v)^2$.

## Main declarations

* `TauCeti.PDE.carlemanConjPot`, `TauCeti.PDE.carlemanSymOp`, `TauCeti.PDE.carlemanSkewOp`,
  `TauCeti.PDE.carlemanSymOp_add_carlemanSkewOp`
* `TauCeti.PDE.carlemanFluxField`, `TauCeti.PDE.carlemanZeroOrderPot`
* `TauCeti.PDE.contDiff_deriv_time`, `TauCeti.PDE.contDiff_gradient_space`,
  `TauCeti.PDE.contDiff_laplacian_space`, `TauCeti.PDE.contDiff_carlemanConjPot`,
  `TauCeti.PDE.contDiff_carlemanFluxField`
* `TauCeti.PDE.carleman_pointwise_identity`,
  `TauCeti.PDE.inner_carlemanFluxField_eq_of_boundary_zero`,
  `TauCeti.PDE.continuous_deriv_carlemanEnergy`, `TauCeti.PDE.continuous_deriv_carlemanEnergy_time`,
  `TauCeti.PDE.hasDerivAt_carlemanEnergy_time`,
  `TauCeti.PDE.carlemanZeroOrderPot_smul_carlemanPhi`,
  `TauCeti.PDE.carleman_pointwise_back_bound`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Gradient InnerProductSpace Laplacian Topology

namespace TauCeti.PDE

/-! ### Symmetric--Skew Splitting and Rellich--Morawetz Flux -/

section RellichMorawetz

variable {n : ℕ}

/-- Conjugate potential $q(x, t) = \|\nabla_x \psi(x, t)\|^2 + \partial_t \psi(x, t)$. -/
def carlemanConjPot (ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ‖gradient (fun y ↦ ψ (y, t)) x‖ ^ 2 + deriv (fun τ ↦ ψ (x, τ)) t

theorem carlemanConjPot_def (ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    carlemanConjPot ψ = fun x t ↦
      ‖gradient (fun y ↦ ψ (y, t)) x‖ ^ 2 + deriv (fun τ ↦ ψ (x, τ)) t := by rfl

@[simp, grind =] theorem carlemanConjPot_apply (ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    carlemanConjPot ψ x t =
      ‖gradient (fun y ↦ ψ (y, t)) x‖ ^ 2 + deriv (fun τ ↦ ψ (x, τ)) t := by rfl

/-- Symmetric part $M_1 v(x, t) = -\Delta_x v(x, t) - q(x, t) v(x, t)$ of the conjugated heat
operator. -/
def carlemanSymOp (ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  -Δ (fun y ↦ v (y, t)) x - carlemanConjPot ψ x t * v (x, t)

theorem carlemanSymOp_def (ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    carlemanSymOp ψ v = fun x t ↦
      -Δ (fun y ↦ v (y, t)) x - carlemanConjPot ψ x t * v (x, t) := by rfl

@[simp, grind =] theorem carlemanSymOp_apply (ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    carlemanSymOp ψ v x t =
      -Δ (fun y ↦ v (y, t)) x - carlemanConjPot ψ x t * v (x, t) := by rfl

/-- Skew-symmetric part $M_2 v(x, t) = \partial_t v(x, t) + 2 \langle \nabla_x \psi, \nabla_x v
\rangle + 2 (\Delta_x \psi) v(x, t)$ of the conjugated heat operator. -/
def carlemanSkewOp (ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  deriv (fun τ ↦ v (x, τ)) t +
    2 * ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ +
    2 * Δ (fun y ↦ ψ (y, t)) x * v (x, t)

theorem carlemanSkewOp_def (ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    carlemanSkewOp ψ v = fun x t ↦
      deriv (fun τ ↦ v (x, τ)) t +
        2 * ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ +
        2 * Δ (fun y ↦ ψ (y, t)) x * v (x, t) := by rfl

@[simp, grind =] theorem carlemanSkewOp_apply (ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    carlemanSkewOp ψ v x t =
      deriv (fun τ ↦ v (x, τ)) t +
        2 * ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ +
        2 * Δ (fun y ↦ ψ (y, t)) x * v (x, t) := by rfl

/-- Exact decomposition $M_1 v + M_2 v = \mathrm{conjHeatOp}(\psi, v) + (\Delta_x \psi)\,v$. -/
theorem carlemanSymOp_add_carlemanSkewOp (ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    carlemanSymOp ψ v x t + carlemanSkewOp ψ v x t =
      conjHeatOp ψ v x t + Δ (fun y ↦ ψ (y, t)) x * v (x, t) := by
  simp only [carlemanSymOp_apply, carlemanSkewOp_apply, carlemanConjPot_apply, conjHeatOp_apply,
    heatOp_apply]
  ring

/-- Spatial flux vector field appearing in the Rellich--Morawetz divergence identity for
$2 M_1 v \, M_2 v$. -/
def carlemanFluxField (ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 * deriv (fun τ ↦ v (x, τ)) t +
      4 * ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ +
      4 * Δ (fun y ↦ ψ (y, t)) x * v (x, t)) • gradient (fun y ↦ v (y, t)) x +
    (2 * carlemanConjPot ψ x t * v (x, t) ^ 2 -
      2 * ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2) • gradient (fun y ↦ ψ (y, t)) x -
    (v (x, t) ^ 2) • gradient (fun y ↦ 2 * Δ (fun z ↦ ψ (z, t)) y) x

theorem carlemanFluxField_def (ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (t : ℝ) :
    carlemanFluxField ψ v t = fun x ↦
      (2 * deriv (fun τ ↦ v (x, τ)) t +
          4 * ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ +
          4 * Δ (fun y ↦ ψ (y, t)) x * v (x, t)) • gradient (fun y ↦ v (y, t)) x +
        (2 * carlemanConjPot ψ x t * v (x, t) ^ 2 -
          2 * ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2) • gradient (fun y ↦ ψ (y, t)) x -
        (v (x, t) ^ 2) • gradient (fun y ↦ 2 * Δ (fun z ↦ ψ (z, t)) y) x := by rfl

@[simp, grind =] theorem carlemanFluxField_apply (ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    carlemanFluxField ψ v t x =
      (2 * deriv (fun τ ↦ v (x, τ)) t +
          4 * ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ +
          4 * Δ (fun y ↦ ψ (y, t)) x * v (x, t)) • gradient (fun y ↦ v (y, t)) x +
        (2 * carlemanConjPot ψ x t * v (x, t) ^ 2 -
          2 * ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2) • gradient (fun y ↦ ψ (y, t)) x -
        (v (x, t) ^ 2) • gradient (fun y ↦ 2 * Δ (fun z ↦ ψ (z, t)) y) x := by rfl

/-- Zero-order bulk potential
$P(\psi) = \partial_t q + 2 \langle \nabla_x q, \nabla_x \psi \rangle
- 2 q \Delta_x \psi - 2 \Delta_x (\Delta_x \psi)$. -/
def carlemanZeroOrderPot (ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  deriv (fun τ ↦ carlemanConjPot ψ x τ) t +
    2 * ⟪gradient (fun y ↦ carlemanConjPot ψ y t) x, gradient (fun y ↦ ψ (y, t)) x⟫_ℝ -
    2 * carlemanConjPot ψ x t * Δ (fun y ↦ ψ (y, t)) x -
    2 * Δ (fun y ↦ Δ (fun z ↦ ψ (z, t)) y) x

theorem carlemanZeroOrderPot_def (ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    carlemanZeroOrderPot ψ = fun x t ↦
      deriv (fun τ ↦ carlemanConjPot ψ x τ) t +
        2 * ⟪gradient (fun y ↦ carlemanConjPot ψ y t) x, gradient (fun y ↦ ψ (y, t)) x⟫_ℝ -
        2 * carlemanConjPot ψ x t * Δ (fun y ↦ ψ (y, t)) x -
        2 * Δ (fun y ↦ Δ (fun z ↦ ψ (z, t)) y) x := by rfl

@[simp, grind =] theorem carlemanZeroOrderPot_apply (ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    carlemanZeroOrderPot ψ x t =
      deriv (fun τ ↦ carlemanConjPot ψ x τ) t +
        2 * ⟪gradient (fun y ↦ carlemanConjPot ψ y t) x, gradient (fun y ↦ ψ (y, t)) x⟫_ℝ -
        2 * carlemanConjPot ψ x t * Δ (fun y ↦ ψ (y, t)) x -
        2 * Δ (fun y ↦ Δ (fun z ↦ ψ (z, t)) y) x := by rfl

private lemma deriv_time_eq_fderiv {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    deriv (fun τ ↦ f (x, τ)) t = fderiv ℝ f (x, t) (0, 1) := by
  have hγ : HasDerivAt (fun τ : ℝ ↦ (x, τ)) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact ((hf.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t hγ).deriv

/-- Space-time $C^m$ regularity of the time derivative $\partial_t f$ when $f \in C^{m+1}$. -/
theorem contDiff_deriv_time {m k : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : ContDiff ℝ k f) (hm : m + 1 ≤ k) :
    ContDiff ℝ m (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (fun τ ↦ f (p.1, τ)) p.2) := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (le_trans le_add_self hm)
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (fun τ ↦ f (p.1, τ)) p.2) =
      fun p ↦ ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))
        (fderiv ℝ f p) := funext fun p ↦ deriv_time_eq_fderiv h1 p.1 p.2
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (hf.fderiv_right hm)

private lemma fderiv_space_slice {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    fderiv ℝ (fun y ↦ f (y, t)) x =
      (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) := by
  have hγ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hc : HasFDerivAt (fun y ↦ f (y, t))
      ((fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) x :=
    (hf.differentiable one_ne_zero (x, t)).hasFDerivAt.comp x hγ
  exact hc.fderiv

/-- Space-time $C^m$ regularity of the spatial gradient $\nabla_x f$ when $f \in C^{m+1}$. -/
theorem contDiff_gradient_space {m k : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : ContDiff ℝ k f) (hm : m + 1 ≤ k) :
    ContDiff ℝ m (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ f (y, p.2)) p.1) := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (le_trans le_add_self hm)
  let L : ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n) × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ f (y, p.2)) p.1) =
      fun p ↦ L (fderiv ℝ f p) := funext fun p ↦ by
    rw [gradient, fderiv_space_slice h1 p.1 p.2]; rfl
  rw [heq]
  exact L.contDiff.comp (hf.fderiv_right hm)

/-- Space-time $C^m$ regularity of the spatial Laplacian $\Delta_x f$ when $f \in C^{m+2}$. -/
theorem contDiff_laplacian_space {m k : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : ContDiff ℝ k f) (hm : m + 2 ≤ k) :
    ContDiff ℝ m (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ f (y, p.2)) p.1) := by
  have h2 : ContDiff ℝ 2 f := hf.of_le (le_trans le_add_self hm)
  have h1 : ContDiff ℝ 1 f := h2.of_le one_le_two
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ f (y, p.2)) p.1) =
      fun p ↦ ∑ j : Fin n, fderiv ℝ (fderiv ℝ f) p
        (EuclideanSpace.single j 1, 0) (EuclideanSpace.single j 1, 0) := by
    funext ⟨x, t⟩
    have hfx : ContDiff ℝ 2 (fun y ↦ f (y, t)) := h2.comp (contDiff_id.prodMk contDiff_const)
    rw [← fderivDivergence_gradient_eq_laplacian hfx x, fderivDivergence_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoord : (fun y ↦ gradient (fun z ↦ f (z, t)) y j) =
        fun y ↦ fderiv ℝ f (y, t) (EuclideanSpace.single j 1, 0) := funext fun y ↦ by
      rw [gradient_apply_eq_fderiv, fderiv_space_slice h1 y t]; rfl
    rw [hcoord]
    have hD2 : DifferentiableAt ℝ (fderiv ℝ f) (x, t) :=
      (h2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x, t)
    have hγ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    let ev : ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ
        ((EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n)), (0 : ℝ))
    have hcomp := (ev.hasFDerivAt.comp (x, t) hD2.hasFDerivAt).comp x hγ
    have hfun : (fun y ↦ fderiv ℝ f (y, t) (EuclideanSpace.single j 1, 0)) =
        (ev ∘ fderiv ℝ f) ∘ (fun y ↦ (y, t)) := rfl
    rw [hfun, hcomp.fderiv]; rfl
  rw [heq]
  have hD1 : ContDiff ℝ (m + 1) (fderiv ℝ f) :=
    hf.fderiv_right (by convert hm using 1; norm_num [add_assoc])
  have hD2 : ContDiff ℝ m (fderiv ℝ (fderiv ℝ f)) := hD1.fderiv_right le_rfl
  refine ContDiff.sum fun j _ ↦ ?_
  let ej : EuclideanSpace ℝ (Fin n) × ℝ := (EuclideanSpace.single j 1, 0)
  let L : ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ ej).comp (ContinuousLinearMap.apply ℝ _ ej)
  exact L.contDiff.comp hD2

/-- Space-time $C^3$ regularity of `carlemanConjPot ψ` for $\psi \in C^4$. -/
theorem contDiff_carlemanConjPot {ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hψ : ContDiff ℝ 4 ψ) :
    ContDiff ℝ 3 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ carlemanConjPot ψ p.1 p.2) := by
  have hg : ContDiff ℝ 3
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ ψ (y, p.2)) p.1) :=
    contDiff_gradient_space hψ (by norm_num)
  have ht : ContDiff ℝ 3
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (fun τ ↦ ψ (p.1, τ)) p.2) :=
    contDiff_deriv_time hψ (by norm_num)
  exact (hg.norm_sq ℝ).add ht

private lemma contDiff_gradient_one {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ 2 v) : ContDiff ℝ 1 (gradient v) :=
  contDiff_gradient (k := 1) (hv.of_le (by norm_num))

private lemma contDiff_inner_one {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun x ↦ ⟪f x, g x⟫_ℝ) := hf.inner ℝ hg

private lemma contDiff_norm_sq_one {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (fun x ↦ ‖f x‖ ^ 2) := hf.norm_sq ℝ

private lemma contDiff_const_mul_real (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (fun y ↦ c * f y) := contDiff_const.mul hf

private lemma contDiff_mul_real {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun y ↦ f y * g y) := hf.mul hg

private lemma contDiff_add_real {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun y ↦ f y + g y) := hf.add hg

private lemma contDiff_sub_real {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun y ↦ f y - g y) := hf.sub hg

private lemma contDiff_sq_real {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (fun y ↦ f y ^ 2) := by
  simpa only [sq] using hf.mul hf

private lemma contDiff_smul_vec {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (ha : ContDiff ℝ 1 a) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (fun y ↦ a y • F y) := ha.smul hF

private lemma contDiff_add_vec {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) :
    ContDiff ℝ 1 (fun y ↦ F y + G y) := hF.add hG

private lemma contDiff_sub_vec {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) :
    ContDiff ℝ 1 (fun y ↦ F y - G y) := hF.sub hG

private lemma contDiff_const_mul_two (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (fun y ↦ c * f y) := contDiff_const.mul hf

private lemma contDiff_laplacian_slice {ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (t : ℝ) :
    ContDiff ℝ 2 (fun y ↦ Δ (fun z ↦ ψ (z, t)) y) :=
  (hψ.comp (contDiff_id.prodMk contDiff_const)).laplacian (by norm_num)

private lemma contDiff_grad_two_laplacian_slice {ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (t : ℝ) :
    ContDiff ℝ 1 (fun y ↦ gradient (fun z ↦ 2 * Δ (fun w ↦ ψ (w, t)) z) y) :=
  contDiff_gradient_one (contDiff_const_mul_two 2 (contDiff_laplacian_slice hψ t))

private lemma contDiff_carlemanConjPot_slice {ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (t : ℝ) :
    ContDiff ℝ 1 (fun y ↦ carlemanConjPot ψ y t) := by
  have heq : (fun y ↦ carlemanConjPot ψ y t) =
      fun y ↦ ‖gradient (fun z ↦ ψ (z, t)) y‖ ^ 2 + deriv (fun τ ↦ ψ (y, τ)) t :=
    funext fun y ↦ carlemanConjPot_apply ψ y t
  rw [heq]
  have hg : ContDiff ℝ 1 (fun y ↦ gradient (fun z ↦ ψ (z, t)) y) :=
    contDiff_gradient_one ((hψ.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num))
  have ht : ContDiff ℝ 1 (fun y ↦ deriv (fun τ ↦ ψ (y, τ)) t) :=
    (contDiff_deriv_time (m := 1) hψ (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  exact contDiff_add_real (contDiff_norm_sq_one hg) ht

private lemma contDiff_carlemanConjPot_time {ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (fun τ ↦ carlemanConjPot ψ x τ) := by
  have heq : (fun τ ↦ carlemanConjPot ψ x τ) =
      fun τ ↦ ‖gradient (fun y ↦ ψ (y, τ)) x‖ ^ 2 + deriv (fun s ↦ ψ (x, s)) τ :=
    funext fun τ ↦ carlemanConjPot_apply ψ x τ
  rw [heq]
  have hg : ContDiff ℝ 1 (fun τ ↦ gradient (fun y ↦ ψ (y, τ)) x) :=
    (contDiff_gradient_space (m := 1) hψ (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have ht : ContDiff ℝ 1 (fun τ ↦ deriv (fun s ↦ ψ (x, s)) τ) :=
    (contDiff_deriv_time (m := 1) hψ (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  exact (hg.norm_sq ℝ).add ht

/-- Spatial $C^1$ regularity of the Rellich--Morawetz flux field `carlemanFluxField ψ v t`. -/
theorem contDiff_carlemanFluxField {ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (hv : ContDiff ℝ 2 v) (t : ℝ) :
    ContDiff ℝ 1 (carlemanFluxField ψ v t) := by
  have hψx : ContDiff ℝ 4 (fun y ↦ ψ (y, t)) := hψ.comp (contDiff_id.prodMk contDiff_const)
  have hvx : ContDiff ℝ 2 (fun y ↦ v (y, t)) := hv.comp (contDiff_id.prodMk contDiff_const)
  have hvx1 : ContDiff ℝ 1 (fun y ↦ v (y, t)) := hvx.of_le one_le_two
  have hvt : ContDiff ℝ 1 (fun y ↦ deriv (fun τ ↦ v (y, τ)) t) :=
    (contDiff_deriv_time hv (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hgv : ContDiff ℝ 1 (fun y ↦ gradient (fun z ↦ v (z, t)) y) := contDiff_gradient_one hvx
  have hgψ : ContDiff ℝ 1 (fun y ↦ gradient (fun z ↦ ψ (z, t)) y) :=
    contDiff_gradient_one (hψx.of_le (by norm_num))
  have hΔψ := contDiff_laplacian_slice hψ t
  have hgμ := contDiff_grad_two_laplacian_slice hψ t
  have hq := contDiff_carlemanConjPot_slice hψ t
  have ha := contDiff_add_real
    (contDiff_add_real (contDiff_const_mul_real 2 hvt)
      (contDiff_const_mul_real 4 (contDiff_inner_one hgψ hgv)))
    (contDiff_mul_real (contDiff_const_mul_real 4 (hΔψ.of_le one_le_two)) hvx1)
  have hc := contDiff_sq_real hvx1
  have hb := contDiff_sub_real
    (contDiff_mul_real (contDiff_const_mul_real 2 hq) hc)
    (contDiff_const_mul_real 2 (contDiff_norm_sq_one hgv))
  rw [carlemanFluxField_def]
  exact contDiff_sub_vec (contDiff_add_vec (contDiff_smul_vec ha hgv) (contDiff_smul_vec hb hgψ))
    (contDiff_smul_vec hc hgμ)

private lemma fderivDivergence_add {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ F y + G y) x = fderivDivergence F x + fderivDivergence G x := by
  simp only [fderivDivergence_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let qj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
    (qj.contDiff.comp hF).differentiable one_ne_zero x
  have hGj : DifferentiableAt ℝ (fun y ↦ G y j) x :=
    (qj.contDiff.comp hG).differentiable one_ne_zero x
  change fderiv ℝ (fun y ↦ F y j + G y j) x _ = _
  rw [fderiv_fun_add hFj hGj]; simp

private lemma fderivDivergence_sub {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ F y - G y) x = fderivDivergence F x - fderivDivergence G x := by
  simp only [fderivDivergence_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let qj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
    (qj.contDiff.comp hF).differentiable one_ne_zero x
  have hGj : DifferentiableAt ℝ (fun y ↦ G y j) x :=
    (qj.contDiff.comp hG).differentiable one_ne_zero x
  change fderiv ℝ (fun y ↦ F y j - G y j) x _ = _
  rw [fderiv_fun_sub hFj hGj]; simp

private lemma fderivDivergence_smul_gradient {a f : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha : ContDiff ℝ 1 a) (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ a y • gradient f y) x =
      ⟪gradient a x, gradient f x⟫_ℝ + a x * Δ f x := by
  rw [fderivDivergence_smul_eq ha (contDiff_gradient_one hf) x,
    fderivDivergence_gradient_eq_laplacian hf x]

private lemma mixed_deriv_comm {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (j : Fin n) :
    gradient (fun y ↦ deriv (fun τ ↦ f (y, τ)) t) x j =
      deriv (fun τ ↦ gradient (fun y ↦ f (y, τ)) x j) t := by
  have h1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hD2 : DifferentiableAt ℝ (fderiv ℝ f) (x, t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x, t)
  have hL : gradient (fun y ↦ deriv (fun τ ↦ f (y, τ)) t) x j =
      fderiv ℝ (fderiv ℝ f) (x, t) (EuclideanSpace.single j 1, 0) (0, 1) := by
    rw [gradient_apply_eq_fderiv, show (fun y ↦ deriv (fun τ ↦ f (y, τ)) t) =
      fun y ↦ fderiv ℝ f (y, t) (0, 1) from funext fun y ↦ deriv_time_eq_fderiv h1 y t]
    have hγ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    let ev : ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))
    have hc := (ev.hasFDerivAt.comp (x, t) hD2.hasFDerivAt).comp x hγ
    have hfun : (fun y ↦ fderiv ℝ f (y, t) (0, 1)) = (ev ∘ fderiv ℝ f) ∘ (fun y ↦ (y, t)) := rfl
    rw [hfun, hc.fderiv]; rfl
  have hR : deriv (fun τ ↦ gradient (fun y ↦ f (y, τ)) x j) t =
      fderiv ℝ (fderiv ℝ f) (x, t) (0, 1) (EuclideanSpace.single j 1, 0) := by
    have hfun : (fun τ ↦ gradient (fun y ↦ f (y, τ)) x j) =
        fun τ ↦ fderiv ℝ f (x, τ) (EuclideanSpace.single j 1, 0) := funext fun τ ↦ by
      rw [gradient_apply_eq_fderiv, fderiv_space_slice h1 x τ]; rfl
    rw [hfun]
    have hγ : HasDerivAt (fun τ : ℝ ↦ (x, τ)) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    let ev : ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ
        ((EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n)), (0 : ℝ))
    have hc : HasDerivAt (fun τ ↦ fderiv ℝ f (x, τ) (EuclideanSpace.single j 1, 0))
        (fderiv ℝ (fderiv ℝ f) (x, t) (0, 1) (EuclideanSpace.single j 1, 0)) t :=
      (ev.hasFDerivAt.comp (x, t) hD2.hasFDerivAt).comp_hasDerivAt t hγ
    exact hc.deriv
  rw [hL, hR]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

private lemma deriv_norm_sq_gradient_time {v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    deriv (fun τ ↦ ‖gradient (fun y ↦ v (y, τ)) x‖ ^ 2) t =
      2 * ⟪gradient (fun y ↦ deriv (fun τ ↦ v (y, τ)) t) x,
        gradient (fun y ↦ v (y, t)) x⟫_ℝ := by
  have hfun : (fun τ ↦ ‖gradient (fun y ↦ v (y, τ)) x‖ ^ 2) =
      fun τ ↦ ∑ j : Fin n, (gradient (fun y ↦ v (y, τ)) x j) ^ 2 := funext fun τ ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hfun]
  have hgv : ContDiff ℝ 1 (fun τ ↦ gradient (fun y ↦ v (y, τ)) x) :=
    (contDiff_gradient_space hv (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have hsum : HasDerivAt (fun τ ↦ ∑ j : Fin n, (gradient (fun y ↦ v (y, τ)) x j) ^ 2)
      (∑ j : Fin n, 2 * gradient (fun y ↦ v (y, t)) x j *
        deriv (fun τ ↦ gradient (fun y ↦ v (y, τ)) x j) t) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    let qj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hj : DifferentiableAt ℝ (fun τ ↦ gradient (fun y ↦ v (y, τ)) x j) t :=
      (qj.contDiff.comp hgv).differentiable one_ne_zero t
    exact (hj.hasDerivAt.fun_pow 2).congr_deriv (by ring)
  rw [hsum.deriv, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mixed_deriv_comm hv x t j]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma div_rellich_piece {ψx vx : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψx : ContDiff ℝ 2 ψx) (hvx : ContDiff ℝ 2 vx) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ (4 * ⟪gradient ψx y, gradient vx y⟫_ℝ) • gradient vx y -
        (2 * ‖gradient vx y‖ ^ 2) • gradient ψx y) x =
      4 * hessianQuad ψx x (gradient vx x) - 2 * Δ ψx x * ‖gradient vx x‖ ^ 2 +
        4 * ⟪gradient ψx x, gradient vx x⟫_ℝ * Δ vx x := by
  have hgψ : ContDiff ℝ 1 (gradient ψx) := contDiff_gradient_one hψx
  have hgv : ContDiff ℝ 1 (gradient vx) := contDiff_gradient_one hvx
  have h1 : ContDiff ℝ 1 (fun y ↦ 4 * ⟪gradient ψx y, gradient vx y⟫_ℝ) :=
    contDiff_const_mul_real 4 (contDiff_inner_one hgψ hgv)
  have h2 : ContDiff ℝ 1 (fun y ↦ 2 * ‖gradient vx y‖ ^ 2) :=
    contDiff_const_mul_real 2 (contDiff_norm_sq_one hgv)
  have h1s : ContDiff ℝ 1 (fun y ↦ (4 * ⟪gradient ψx y, gradient vx y⟫_ℝ) • gradient vx y) :=
    contDiff_smul_vec h1 hgv
  have h2s : ContDiff ℝ 1 (fun y ↦ (2 * ‖gradient vx y‖ ^ 2) • gradient ψx y) :=
    contDiff_smul_vec h2 hgψ
  rw [fderivDivergence_sub h1s h2s x,
    fderivDivergence_smul_gradient h1 hvx x, fderivDivergence_smul_gradient h2 hψx x]
  have hH : ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 2 h → ∀ i j,
      fderiv ℝ (fun y ↦ gradient h y i) x (EuclideanSpace.single j 1) = hessianMatrix h x j i := by
    intro h hh i j
    rw [show (fun y ↦ gradient h y i) = fun y ↦ fderiv ℝ h y (EuclideanSpace.single i 1) from
      funext fun y ↦ gradient_apply_eq_fderiv h y i, hessianMatrix_apply,
      fderiv_clm_apply ((hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
        (differentiableAt_const _)]
    simp
  have hg1 : ∀ j : Fin n, gradient (fun y ↦ 4 * ⟪gradient ψx y, gradient vx y⟫_ℝ) x j =
      4 * ∑ i : Fin n, (hessianMatrix ψx x j i * gradient vx x i +
        gradient ψx x i * hessianMatrix vx x j i) := fun j ↦ by
    rw [gradient_apply_eq_fderiv,
      fderiv_const_mul ((contDiff_inner_one hgψ hgv).differentiable one_ne_zero x) 4,
      smul_apply, smul_eq_mul]
    congr 1
    rw [show (fun y ↦ ⟪gradient ψx y, gradient vx y⟫_ℝ) =
      fun y ↦ ∑ i : Fin n, gradient ψx y i * gradient vx y i from funext fun y ↦ by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]]
    have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin n, gradient ψx y i * gradient vx y i)
        (∑ i : Fin n, (gradient ψx x i • fderiv ℝ (fun y ↦ gradient vx y i) x +
          gradient vx x i • fderiv ℝ (fun y ↦ gradient ψx y i) x)) x := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      let qi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
      have hψi : DifferentiableAt ℝ (fun y ↦ gradient ψx y i) x :=
        (qi.contDiff.comp hgψ).differentiable one_ne_zero x
      have hvi : DifferentiableAt ℝ (fun y ↦ gradient vx y i) x :=
        (qi.contDiff.comp hgv).differentiable one_ne_zero x
      exact hψi.hasFDerivAt.fun_mul hvi.hasFDerivAt
    rw [hsum.fderiv, sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [add_apply, smul_apply, smul_eq_mul, hH hψx, hH hvx]; ring
  have hg2 : ∀ j : Fin n, gradient (fun y ↦ 2 * ‖gradient vx y‖ ^ 2) x j =
      4 * ∑ i : Fin n, hessianMatrix vx x j i * gradient vx x i := fun j ↦ by
    rw [gradient_apply_eq_fderiv,
      fderiv_const_mul ((contDiff_norm_sq_one hgv).differentiable one_ne_zero x) 2,
      smul_apply, smul_eq_mul]
    rw [show (fun y ↦ ‖gradient vx y‖ ^ 2) = fun y ↦ ∑ i : Fin n, gradient vx y i ^ 2 from
      funext fun y ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]]
    have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin n, gradient vx y i ^ 2)
        (∑ i : Fin n, (2 * gradient vx x i) • fderiv ℝ (fun y ↦ gradient vx y i) x) x := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      let qi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
      have hvi : DifferentiableAt ℝ (fun y ↦ gradient vx y i) x :=
        (qi.contDiff.comp hgv).differentiable one_ne_zero x
      simpa [pow_one] using hvi.hasFDerivAt.pow 2
    rw [hsum.fderiv, sum_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [smul_apply, smul_eq_mul, hH hvx]; ring
  have hcancel : ⟪gradient (fun y ↦ 4 * ⟪gradient ψx y, gradient vx y⟫_ℝ) x, gradient vx x⟫_ℝ -
      ⟪gradient (fun y ↦ 2 * ‖gradient vx y‖ ^ 2) x, gradient ψx x⟫_ℝ =
      4 * hessianQuad ψx x (gradient vx x) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, hessianQuad_apply, Finset.mul_sum]
    simp_rw [RCLike.inner_apply, conj_trivial, hg1, hg2, Finset.mul_sum]
    have hψ_symm : ∀ i j, hessianMatrix ψx x j i = hessianMatrix ψx x i j := fun i j ↦
      congrFun (congrFun (hessianMatrix_isSymm hψx.contDiffAt) i) j
    have hv_symm : ∀ i j, hessianMatrix vx x j i = hessianMatrix vx x i j := fun i j ↦
      congrFun (congrFun (hessianMatrix_isSymm hvx.contDiffAt) i) j
    have hS1 : (∑ j : Fin n, ∑ i : Fin n, gradient vx x j *
          (4 * (hessianMatrix ψx x j i * gradient vx x i +
            gradient ψx x i * hessianMatrix vx x j i))) =
        (∑ j : Fin n, ∑ i : Fin n,
          4 * (hessianMatrix ψx x i j * gradient vx x i * gradient vx x j)) +
        (∑ j : Fin n, ∑ i : Fin n,
          4 * (gradient ψx x i * hessianMatrix vx x i j * gradient vx x j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hψ_symm i j, hv_symm i j]; ring
    have hS2 : (∑ j : Fin n, ∑ i : Fin n, gradient ψx x j *
          (4 * (hessianMatrix vx x j i * gradient vx x i))) =
        ∑ j : Fin n, ∑ i : Fin n,
          4 * (gradient ψx x i * hessianMatrix vx x i j * gradient vx x j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hS0 : (∑ j : Fin n, ∑ i : Fin n,
          4 * (hessianMatrix ψx x i j * gradient vx x i * gradient vx x j)) =
        ∑ i : Fin n, ∑ j : Fin n,
          4 * (hessianMatrix ψx x i j * gradient vx x i * gradient vx x j) := Finset.sum_comm
    linarith [hS1, hS2, hS0]
  linarith [hcancel]

/-- Product rule for the Euclidean gradient $\nabla(f g) = g \nabla f + f \nabla g$. -/
theorem gradient_mul_eq {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y * g y) x = g x • gradient f x + f x • gradient g x := by
  have h : HasFDerivAt (fun y ↦ f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.fun_mul hg.hasFDerivAt
  rw [gradient, h.fderiv, map_add, map_smul, map_smul, add_comm]; rfl

/-- Power rule for the Euclidean gradient $\nabla(f^2) = (2 f) \nabla f$. -/
theorem gradient_sq_eq {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) :
    gradient (fun y ↦ f y ^ 2) x = (2 * f x) • gradient f x := by
  have h : HasFDerivAt (fun y ↦ f y ^ 2) ((2 * f x) • fderiv ℝ f x) x := by
    simpa [pow_one] using hf.hasFDerivAt.pow 2
  rw [gradient, h.fderiv, map_smul]; rfl

/-- **Dimension-independent ($n \ge 1$) pointwise Rellich--Morawetz Carleman divergence identity.**
For $\psi \in C^4(\mathbb{R}^n \times \mathbb{R})$ and $v \in C^2(\mathbb{R}^n \times \mathbb{R})$,
$$
2 M_1 v \, M_2 v = \partial_t \big(\|\nabla_x v\|^2 - q v^2\big) - \mathrm{div}_x F(\psi, v)
  + 4 \langle D^2_x \psi \, \nabla_x v, \nabla_x v \rangle
  + 2 (\Delta_x \psi) \|\nabla_x v\|^2 + P(\psi) v^2.
$$ -/
theorem carleman_pointwise_identity
    {ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (hv : ContDiff ℝ 2 v)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    2 * carlemanSymOp ψ v x t * carlemanSkewOp ψ v x t =
      deriv (fun τ ↦ ‖gradient (fun y ↦ v (y, τ)) x‖ ^ 2 -
          carlemanConjPot ψ x τ * v (x, τ) ^ 2) t -
        fderivDivergence (carlemanFluxField ψ v t) x +
        4 * hessianQuad (fun y ↦ ψ (y, t)) x (gradient (fun y ↦ v (y, t)) x) +
        2 * Δ (fun y ↦ ψ (y, t)) x * ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2 +
        carlemanZeroOrderPot ψ x t * v (x, t) ^ 2 := by
  set ψx : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ψ (y, t)
  set vx : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ v (y, t)
  set μx : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ 2 * Δ ψx y
  set qx : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ carlemanConjPot ψ y t
  have hψx : ContDiff ℝ 4 ψx := hψ.comp (contDiff_id.prodMk contDiff_const)
  have hψx2 : ContDiff ℝ 2 ψx := hψx.of_le (by norm_num)
  have hvx : ContDiff ℝ 2 vx := hv.comp (contDiff_id.prodMk contDiff_const)
  have hvx1 : ContDiff ℝ 1 vx := hvx.of_le one_le_two
  have hvx2 : ContDiff ℝ 1 (fun y ↦ vx y ^ 2) := contDiff_sq_real hvx1
  have hvt_cd : ContDiff ℝ 1 (fun y ↦ deriv (fun τ ↦ v (y, τ)) t) :=
    (contDiff_deriv_time hv (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hgv : ContDiff ℝ 1 (gradient vx) := contDiff_gradient_one hvx
  have hgψ : ContDiff ℝ 1 (gradient ψx) := contDiff_gradient_one hψx2
  have hΔψ : ContDiff ℝ 2 (Δ ψx) := hψx.laplacian (by norm_num)
  have hμx : ContDiff ℝ 2 μx := contDiff_const_mul_two 2 hΔψ
  have hμx1 : ContDiff ℝ 1 μx := hμx.of_le one_le_two
  have hgμ : ContDiff ℝ 1 (gradient μx) := contDiff_gradient_one hμx
  have hqx : ContDiff ℝ 1 qx := contDiff_carlemanConjPot_slice hψ t
  -- Time derivative `∂_t (‖∇v‖² - q v²)`
  have hdt : deriv (fun τ ↦ ‖gradient (fun y ↦ v (y, τ)) x‖ ^ 2 -
        carlemanConjPot ψ x τ * v (x, τ) ^ 2) t =
      2 * ⟪gradient (fun y ↦ deriv (fun τ ↦ v (y, τ)) t) x, gradient vx x⟫_ℝ -
        deriv (fun τ ↦ carlemanConjPot ψ x τ) t * v (x, t) ^ 2 -
        2 * qx x * vx x * deriv (fun τ ↦ v (x, τ)) t := by
    have h1 : DifferentiableAt ℝ (fun τ ↦ ‖gradient (fun y ↦ v (y, τ)) x‖ ^ 2) t :=
      (((contDiff_gradient_space hv (by norm_num)).norm_sq ℝ).comp
        (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero t
    have hqt : DifferentiableAt ℝ (fun τ ↦ carlemanConjPot ψ x τ) t :=
      (contDiff_carlemanConjPot_time hψ x).differentiable one_ne_zero t
    have hvt : DifferentiableAt ℝ (fun τ ↦ v (x, τ)) t :=
      ((hv.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero t
    have h2 : HasDerivAt (fun τ ↦ carlemanConjPot ψ x τ * v (x, τ) ^ 2)
        (deriv (fun τ ↦ carlemanConjPot ψ x τ) t * v (x, t) ^ 2 +
          qx x * (2 * vx x * deriv (fun τ ↦ v (x, τ)) t)) t := by
      have hv2 : HasDerivAt (fun τ ↦ v (x, τ) ^ 2)
          (2 * vx x * deriv (fun τ ↦ v (x, τ)) t) t :=
        (hvt.hasDerivAt.fun_pow 2).congr_deriv (by simp [vx])
      exact (hqt.hasDerivAt.fun_mul hv2).congr_deriv (by simp [qx, vx, mul_comm, add_comm])
    rw [(h1.hasDerivAt.fun_sub h2).deriv, deriv_norm_sq_gradient_time hv x t]; ring
  -- Split `carlemanFluxField` into the 4 Rellich--Morawetz pieces
  let F₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (2 * deriv (fun τ ↦ v (y, τ)) t) • gradient vx y
  let F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (4 * ⟪gradient ψx y, gradient vx y⟫_ℝ) • gradient vx y -
      (2 * ‖gradient vx y‖ ^ 2) • gradient ψx y
  let F₃ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (2 * μx y * vx y) • gradient vx y - (vx y ^ 2) • gradient μx y
  let F₄ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (2 * qx y * vx y ^ 2) • gradient ψx y
  have h2vt : ContDiff ℝ 1 (fun y ↦ 2 * deriv (fun τ ↦ v (y, τ)) t) :=
    contDiff_const_mul_real 2 hvt_cd
  have h2μv : ContDiff ℝ 1 (fun y ↦ 2 * μx y * vx y) :=
    contDiff_mul_real (contDiff_const_mul_real 2 hμx1) hvx1
  have h2qv2 : ContDiff ℝ 1 (fun y ↦ 2 * qx y * vx y ^ 2) :=
    contDiff_mul_real (contDiff_const_mul_real 2 hqx) hvx2
  have hF₁ : ContDiff ℝ 1 F₁ := contDiff_smul_vec h2vt hgv
  have hF₂a : ContDiff ℝ 1 (fun y ↦ (4 * ⟪gradient ψx y, gradient vx y⟫_ℝ) • gradient vx y) :=
    contDiff_smul_vec (contDiff_const_mul_real 4 (contDiff_inner_one hgψ hgv)) hgv
  have hF₂b : ContDiff ℝ 1 (fun y ↦ (2 * ‖gradient vx y‖ ^ 2) • gradient ψx y) :=
    contDiff_smul_vec (contDiff_const_mul_real 2 (contDiff_norm_sq_one hgv)) hgψ
  have hF₂ : ContDiff ℝ 1 F₂ := contDiff_sub_vec hF₂a hF₂b
  have hF₃a : ContDiff ℝ 1 (fun y ↦ (2 * μx y * vx y) • gradient vx y) :=
    contDiff_smul_vec h2μv hgv
  have hF₃b : ContDiff ℝ 1 (fun y ↦ (vx y ^ 2) • gradient μx y) := contDiff_smul_vec hvx2 hgμ
  have hF₃ : ContDiff ℝ 1 F₃ := contDiff_sub_vec hF₃a hF₃b
  have hF₄ : ContDiff ℝ 1 F₄ := contDiff_smul_vec h2qv2 hgψ
  have hF₁₂ : ContDiff ℝ 1 (fun y ↦ F₁ y + F₂ y) := contDiff_add_vec hF₁ hF₂
  have hF₁₂₃ : ContDiff ℝ 1 (fun y ↦ (F₁ y + F₂ y) + F₃ y) := contDiff_add_vec hF₁₂ hF₃
  have hF_eq : carlemanFluxField ψ v t = fun y ↦ ((F₁ y + F₂ y) + F₃ y) + F₄ y := funext fun y ↦ by
    simp only [carlemanFluxField_apply, F₁, F₂, F₃, F₄, ψx, vx, μx, qx]
    module
  have hdiv1 : fderivDivergence F₁ x =
      2 * ⟪gradient (fun y ↦ deriv (fun τ ↦ v (y, τ)) t) x, gradient vx x⟫_ℝ +
        2 * deriv (fun τ ↦ v (x, τ)) t * Δ vx x := by
    rw [fderivDivergence_smul_gradient h2vt hvx x]
    have hg : gradient (fun y ↦ 2 * deriv (fun τ ↦ v (y, τ)) t) x =
        (2 : ℝ) • gradient (fun y ↦ deriv (fun τ ↦ v (y, τ)) t) x := by
      rw [gradient, fderiv_const_mul (hvt_cd.differentiable one_ne_zero x) 2, map_smul]; rfl
    rw [hg, real_inner_smul_left]
  have hdiv2 : fderivDivergence F₂ x =
      4 * hessianQuad ψx x (gradient vx x) - 2 * Δ ψx x * ‖gradient vx x‖ ^ 2 +
        4 * ⟪gradient ψx x, gradient vx x⟫_ℝ * Δ vx x := div_rellich_piece hψx2 hvx x
  have hdiv3 : fderivDivergence F₃ x =
      2 * μx x * ‖gradient vx x‖ ^ 2 + 2 * μx x * vx x * Δ vx x -
        vx x ^ 2 * (2 * Δ (Δ ψx) x) := by
    have hμd := hμx1.differentiable one_ne_zero x
    have hvd := hvx1.differentiable one_ne_zero x
    rw [fderivDivergence_sub hF₃a hF₃b x,
      fderivDivergence_smul_gradient h2μv hvx x,
      fderivDivergence_smul_gradient hvx2 hμx x,
      show (fun y ↦ 2 * μx y * vx y) = fun y ↦ (2 * μx y) * vx y from rfl,
      gradient_mul_eq (hμd.const_mul 2) hvd, gradient_sq_eq hvd]
    have hg2μ : gradient (fun y ↦ 2 * μx y) x = (2 : ℝ) • gradient μx x := by
      rw [gradient, fderiv_const_mul hμd 2, map_smul]; rfl
    have hlapμ : Δ μx x = 2 * Δ (Δ ψx) x := by
      have hsm : μx = (2 : ℝ) • Δ ψx := rfl
      rw [hsm, InnerProductSpace.laplacian_smul (2 : ℝ) hΔψ.contDiffAt, smul_eq_mul]
    rw [hg2μ, hlapμ, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm (gradient vx x) (gradient μx x)]
    ring
  have hdiv4 : fderivDivergence F₄ x =
      2 * vx x ^ 2 * ⟪gradient qx x, gradient ψx x⟫_ℝ +
        4 * qx x * vx x * ⟪gradient ψx x, gradient vx x⟫_ℝ +
        2 * qx x * vx x ^ 2 * Δ ψx x := by
    have hqd := hqx.differentiable one_ne_zero x
    have hvd := hvx1.differentiable one_ne_zero x
    rw [fderivDivergence_smul_gradient h2qv2 hψx2 x,
      show (fun y ↦ 2 * qx y * vx y ^ 2) = fun y ↦ (2 * qx y) * (vx y ^ 2) from rfl,
      gradient_mul_eq (hqd.const_mul 2) (hvd.fun_pow 2), gradient_sq_eq hvd]
    have hg2q : gradient (fun y ↦ 2 * qx y) x = (2 : ℝ) • gradient qx x := by
      rw [gradient, fderiv_const_mul hqd 2, map_smul]; rfl
    rw [hg2q, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_comm (gradient vx x) (gradient ψx x)]
    ring
  rw [hF_eq, fderivDivergence_add hF₁₂₃ hF₄ x, fderivDivergence_add hF₁₂ hF₃ x,
    fderivDivergence_add hF₁ hF₂ x, hdt, hdiv1, hdiv2, hdiv3, hdiv4]
  simp only [carlemanSymOp_apply, carlemanSkewOp_apply, carlemanZeroOrderPot_apply,
    ψx, vx, μx, qx]
  ring

/-- **Boundary normal-flux reduction.**
At a boundary point $x$ where $v(x, t) = 0$, $\partial_t v(x, t) = 0$, $\|\nu\| = 1$, and
$\nabla_x v(x, t) = \langle \nabla_x v(x, t), \nu \rangle \nu$, the normal flux of
`carlemanFluxField ψ v t` simplifies to
$2 \langle \nabla_x \psi(x, t), \nu \rangle \langle \nabla_x v(x, t), \nu \rangle^2$. -/
theorem inner_carlemanFluxField_eq_of_boundary_zero
    {ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {t : ℝ} {x ν : EuclideanSpace ℝ (Fin n)}
    (hv0 : v (x, t) = 0) (hvt0 : deriv (fun τ ↦ v (x, τ)) t = 0)
    (hν_unit : ‖ν‖ = 1)
    (hgrad_v : gradient (fun y ↦ v (y, t)) x = ⟪gradient (fun y ↦ v (y, t)) x, ν⟫_ℝ • ν) :
    ⟪carlemanFluxField ψ v t x, ν⟫_ℝ =
      2 * ⟪gradient (fun y ↦ ψ (y, t)) x, ν⟫_ℝ *
        ⟪gradient (fun y ↦ v (y, t)) x, ν⟫_ℝ ^ 2 := by
  have hvv : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν_unit, one_pow]
  have hnorm_v : ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2 =
      ⟪gradient (fun y ↦ v (y, t)) x, ν⟫_ℝ ^ 2 := by
    conv_lhs => rw [hgrad_v]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hν_unit, one_pow, mul_one]
  rw [carlemanFluxField_apply, hv0, hvt0, hnorm_v]
  simp only [mul_zero, zero_add, zero_pow two_ne_zero, zero_smul, sub_zero, add_zero]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nth_rw 1 [hgrad_v]
  rw [inner_smul_right]
  ring

/-- Space-time continuity of the time derivative of the Carleman energy density
$\|\nabla_x v\|^2 - q_\psi v^2$. -/
theorem continuous_deriv_carlemanEnergy {ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (hv : ContDiff ℝ 2 v) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (fun τ ↦ ‖gradient (fun y ↦ v (y, τ)) p.1‖ ^ 2 -
        carlemanConjPot ψ p.1 τ * v (p.1, τ) ^ 2) p.2) := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le one_le_two
  have hdt_v : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (fun τ ↦ v (p.1, τ)) p.2) := (contDiff_deriv_time (m := 1) hv (by norm_num)).continuous
  have hgv : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      gradient (fun y ↦ v (y, p.2)) p.1) :=
    (contDiff_gradient_space (m := 1) hv (by norm_num)).continuous
  have hD2v : Continuous (fderiv ℝ (fderiv ℝ v)) :=
    ((hv.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  have hmix : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      2 * ⟪gradient (fun y ↦ deriv (fun τ ↦ v (y, τ)) p.2) p.1,
        gradient (fun y ↦ v (y, p.2)) p.1⟫_ℝ) := by
    have hinner : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ⟪gradient (fun y ↦ deriv (fun τ ↦ v (y, τ)) p.2) p.1,
          gradient (fun y ↦ v (y, p.2)) p.1⟫_ℝ) =
        fun p ↦ ∑ j : Fin n,
          gradient (fun y ↦ v (y, p.2)) p.1 j *
            fderiv ℝ (fderiv ℝ v) p (EuclideanSpace.single j 1, 0) (0, 1) := by
      funext ⟨x, t⟩
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      congr 1
      rw [gradient_apply_eq_fderiv, show (fun y ↦ deriv (fun τ ↦ v (y, τ)) t) =
        fun y ↦ fderiv ℝ v (y, t) (0, 1) from funext fun y ↦ deriv_time_eq_fderiv hv1 y t]
      have hD2 : DifferentiableAt ℝ (fderiv ℝ v) (x, t) :=
        (hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x, t)
      have hγ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
      let ev : ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))
      have hc := (ev.hasFDerivAt.comp (x, t) hD2.hasFDerivAt).comp x hγ
      have hfun : (fun y ↦ fderiv ℝ v (y, t) (0, 1)) = (ev ∘ fderiv ℝ v) ∘ (fun y ↦ (y, t)) := rfl
      rw [hfun, hc.fderiv]; rfl
    rw [show (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        2 * ⟪gradient (fun y ↦ deriv (fun τ ↦ v (y, τ)) p.2) p.1,
          gradient (fun y ↦ v (y, p.2)) p.1⟫_ℝ) =
        fun p ↦ 2 * ∑ j : Fin n,
          gradient (fun y ↦ v (y, p.2)) p.1 j *
            fderiv ℝ (fderiv ℝ v) p (EuclideanSpace.single j 1, 0) (0, 1) from
      funext fun p ↦ congrArg (2 * ·) (congrFun hinner p)]
    refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦ ?_)
    let qj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    let L : ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single j 1, (0 : ℝ)))
    exact (qj.continuous.comp hgv).mul (L.continuous.comp hD2v)
  have hq_cd : ContDiff ℝ 3 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ carlemanConjPot ψ p.1 p.2) :=
    contDiff_carlemanConjPot hψ
  have hdt_q : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (fun τ ↦ carlemanConjPot ψ p.1 τ) p.2) :=
    (contDiff_deriv_time (m := 1) hq_cd (by norm_num)).continuous
  have hformula : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (fun τ ↦ ‖gradient (fun y ↦ v (y, τ)) p.1‖ ^ 2 -
        carlemanConjPot ψ p.1 τ * v (p.1, τ) ^ 2) p.2) =
      fun p ↦
        2 * ⟪gradient (fun y ↦ deriv (fun τ ↦ v (y, τ)) p.2) p.1,
          gradient (fun y ↦ v (y, p.2)) p.1⟫_ℝ -
        deriv (fun τ ↦ carlemanConjPot ψ p.1 τ) p.2 * v p ^ 2 -
        2 * carlemanConjPot ψ p.1 p.2 * v p * deriv (fun τ ↦ v (p.1, τ)) p.2 := by
    funext ⟨x, t⟩
    have h1 : DifferentiableAt ℝ (fun τ ↦ ‖gradient (fun y ↦ v (y, τ)) x‖ ^ 2) t :=
      (((contDiff_gradient_space (m := 1) hv (by norm_num)).norm_sq ℝ).comp
        (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero t
    have hqt : DifferentiableAt ℝ (fun τ ↦ carlemanConjPot ψ x τ) t :=
      (contDiff_carlemanConjPot_time hψ x).differentiable one_ne_zero t
    have hvt : DifferentiableAt ℝ (fun τ ↦ v (x, τ)) t :=
      (hv1.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero t
    have hv2 : HasDerivAt (fun τ ↦ v (x, τ) ^ 2) (2 * v (x, t) * deriv (fun τ ↦ v (x, τ)) t) t :=
      (hvt.hasDerivAt.fun_pow 2).congr_deriv (by simp)
    have h2 : HasDerivAt (fun τ ↦ carlemanConjPot ψ x τ * v (x, τ) ^ 2)
        (deriv (fun τ ↦ carlemanConjPot ψ x τ) t * v (x, t) ^ 2 +
          carlemanConjPot ψ x t * (2 * v (x, t) * deriv (fun τ ↦ v (x, τ)) t)) t :=
      (hqt.hasDerivAt.fun_mul hv2).congr_deriv (by ring)
    rw [(h1.hasDerivAt.fun_sub h2).deriv, deriv_norm_sq_gradient_time hv x t]; ring
  rw [hformula]
  exact (hmix.sub (hdt_q.mul (hv.continuous.pow 2))).sub
    (((continuous_const.mul hq_cd.continuous).mul hv.continuous).mul hdt_v)

/-- Temporal differentiability of the Carleman energy density
$\tau \mapsto \|\nabla_x v(x, \tau)\|^2 - q_\psi(x, \tau) v(x, \tau)^2$. -/
theorem hasDerivAt_carlemanEnergy_time
    {ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (hv : ContDiff ℝ 2 v)
    (x : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    HasDerivAt
      (fun u ↦ ‖gradient (fun y ↦ v (y, u)) x‖ ^ 2 - carlemanConjPot ψ x u * v (x, u) ^ 2)
      (deriv (fun u ↦ ‖gradient (fun y ↦ v (y, u)) x‖ ^ 2 -
        carlemanConjPot ψ x u * v (x, u) ^ 2) τ) τ := by
  have h1 : DifferentiableAt ℝ (fun u ↦ ‖gradient (fun y ↦ v (y, u)) x‖ ^ 2) τ :=
    (((contDiff_gradient_space (m := 1) hv (by norm_num)).norm_sq ℝ).comp
      (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero τ
  have h2 : DifferentiableAt ℝ (fun u ↦ carlemanConjPot ψ x u * v (x, u) ^ 2) τ :=
    ((contDiff_carlemanConjPot_time hψ x).differentiable one_ne_zero τ).mul
      (((hv.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)).differentiable
        one_ne_zero τ |>.fun_pow 2)
  exact (h1.sub h2).hasDerivAt

/-- Polynomial-in-$s$ expansion of $P(s \varphi) - 2 (\Delta_x (s \varphi))^2$ separating the
leading $s^3$ coercive term from continuous $O(s^2)$ and $O(s)$ lower-order remainders. -/
theorem carlemanZeroOrderPot_smul_carlemanPhi
    {d : EuclideanSpace ℝ (Fin n) → ℝ} (hd : ContDiff ℝ 4 d) (lam β t₀ : ℝ) :
    ∃ A₂ A₁ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      Continuous A₂ ∧ Continuous A₁ ∧
      ∀ s x t,
        carlemanZeroOrderPot (fun p ↦ s * carlemanPhi d lam β t₀ p.1 p.2) x t -
            2 * Δ (fun y ↦ s * carlemanPhi d lam β t₀ y t) x ^ 2 =
          s ^ 3 * (lam ^ 3 * carlemanPhi d lam β t₀ x t ^ 3 *
            (2 * lam * ‖gradient d x‖ ^ 4 +
              2 * ⟪gradient (fun y ↦ ‖gradient d y‖ ^ 2) x, gradient d x⟫_ℝ -
              2 * ‖gradient d x‖ ^ 2 * Δ d x)) +
          s ^ 2 * A₂ (x, t) + s * A₁ (x, t) := by
  let φx : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (lam * d x)
  let φt : ℝ → ℝ := fun t ↦ Real.exp (-lam * β * (t - t₀) ^ 2)
  have hφx : ContDiff ℝ 4 φx := (contDiff_const.mul hd).exp
  have hφ_split : ∀ x t, carlemanPhi d lam β t₀ x t = φx x * φt t := fun x t ↦ by
    simp only [carlemanPhi_apply, φx, φt, ← Real.exp_add]; congr 1; ring
  have hgd : ContDiff ℝ 3 (gradient d) := contDiff_gradient (k := 3) (hd.of_le (by norm_num))
  have hgd_norm : ContDiff ℝ 3 (fun y ↦ ‖gradient d y‖ ^ 2) := hgd.norm_sq ℝ
  have hφ_cd : ContDiff ℝ 4 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      carlemanPhi d lam β t₀ p.1 p.2) := contDiff_carlemanPhi hd lam β t₀
  let A₂ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
    (-4 * lam ^ 3 * β * (p.2 - t₀) * carlemanPhi d lam β t₀ p.1 p.2 ^ 2 * ‖gradient d p.1‖ ^ 2) +
    (-4 * lam ^ 3 * β * (p.2 - t₀) * carlemanPhi d lam β t₀ p.1 p.2 ^ 2 * ‖gradient d p.1‖ ^ 2) -
    2 * (-2 * lam * β * (p.2 - t₀) * carlemanPhi d lam β t₀ p.1 p.2) *
      (φt p.2 * Δ φx p.1) - 2 * (φt p.2 * Δ φx p.1) ^ 2
  let A₁ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
    (-2 * lam * β * carlemanPhi d lam β t₀ p.1 p.2 +
      4 * lam ^ 2 * β ^ 2 * (p.2 - t₀) ^ 2 * carlemanPhi d lam β t₀ p.1 p.2) -
    2 * (φt p.2 * Δ (Δ φx) p.1)
  have hφt_cont : Continuous φt :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  have hΔφx_cd : ContDiff ℝ 2 (Δ φx) := hφx.laplacian (by norm_num)
  have hA₂_cont : Continuous A₂ := by
    have hφc := hφ_cd.continuous
    have hnc : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖gradient d p.1‖ ^ 2) :=
      hgd_norm.continuous.comp continuous_fst
    have hΔc : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ φt p.2 * Δ φx p.1) :=
      (hφt_cont.comp continuous_snd).mul (hΔφx_cd.continuous.comp continuous_fst)
    have ht : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 - t₀) :=
      continuous_snd.sub continuous_const
    dsimp only [A₂]; fun_prop
  have hA₁_cont : Continuous A₁ := by
    have hφc := hφ_cd.continuous
    have hΔ2c : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ φt p.2 * Δ (Δ φx) p.1) :=
      (hφt_cont.comp continuous_snd).mul (hΔφx_cd.continuous_laplacian.comp continuous_fst)
    have ht : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 - t₀) :=
      continuous_snd.sub continuous_const
    dsimp only [A₁]; fun_prop
  refine ⟨A₂, A₁, hA₂_cont, hA₁_cont, fun s x t ↦ ?_⟩
  let φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ carlemanPhi d lam β t₀ p.1 p.2
  have hφ_slice : ∀ τ, ContDiff ℝ 4 (fun y ↦ φ (y, τ)) := fun τ ↦
    hφ_cd.comp (contDiff_id.prodMk contDiff_const)
  have hgrad_sφ : ∀ y τ, gradient (fun z ↦ s * φ (z, τ)) y =
      (s * lam * φ (y, τ)) • gradient d y := fun y τ ↦ by
    have hdφ : DifferentiableAt ℝ (fun z ↦ φ (z, τ)) y :=
      (hφ_slice τ).differentiable (by norm_num) y
    have h1 : gradient (fun z ↦ s * φ (z, τ)) y = s • gradient (fun z ↦ φ (z, τ)) y := by
      rw [gradient, fderiv_const_mul hdφ s, map_smul]; rfl
    rw [h1, gradient_carlemanPhi (hd.differentiable (by norm_num) y), smul_smul]
    simp only [φ]; ring_nf
  have hdt_sφ : ∀ y τ, deriv (fun u ↦ s * φ (y, u)) τ =
      s * (-2 * lam * β * (τ - t₀) * φ (y, τ)) := fun y τ ↦ by
    rw [((hasDerivAt_carlemanPhi_time d lam β t₀ y τ).const_mul s).deriv]
  have hq_eq : ∀ y τ, carlemanConjPot (fun p ↦ s * φ p) y τ =
      s ^ 2 * (lam ^ 2 * φ (y, τ) ^ 2 * ‖gradient d y‖ ^ 2) +
        s * (-2 * lam * β * (τ - t₀) * φ (y, τ)) := fun y τ ↦ by
    rw [carlemanConjPot_apply, hgrad_sφ, hdt_sφ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hdt_q : deriv (fun τ ↦ carlemanConjPot (fun p ↦ s * φ p) x τ) t =
      s ^ 2 * (-4 * lam ^ 3 * β * (t - t₀) * φ (x, t) ^ 2 * ‖gradient d x‖ ^ 2) +
        s * (-2 * lam * β * φ (x, t) + 4 * lam ^ 2 * β ^ 2 * (t - t₀) ^ 2 * φ (x, t)) := by
    rw [show (fun τ ↦ carlemanConjPot (fun p ↦ s * φ p) x τ) =
      fun τ ↦ s ^ 2 * (lam ^ 2 * φ (x, τ) ^ 2 * ‖gradient d x‖ ^ 2) +
        s * (-2 * lam * β * (τ - t₀) * φ (x, τ)) from funext (hq_eq x)]
    have hφt' := hasDerivAt_carlemanPhi_time d lam β t₀ x t
    have h1 : HasDerivAt (fun τ ↦ s ^ 2 * (lam ^ 2 * φ (x, τ) ^ 2 * ‖gradient d x‖ ^ 2))
        (s ^ 2 * (-4 * lam ^ 3 * β * (t - t₀) * φ (x, t) ^ 2 * ‖gradient d x‖ ^ 2)) t := by
      have ha := (((hφt'.fun_pow 2).const_mul (lam ^ 2)).mul_const (‖gradient d x‖ ^ 2)).const_mul
        (s ^ 2)
      exact ha.congr_deriv (by ring)
    have h2 : HasDerivAt (fun τ ↦ s * (-2 * lam * β * (τ - t₀) * φ (x, τ)))
        (s * (-2 * lam * β * φ (x, t) + 4 * lam ^ 2 * β ^ 2 * (t - t₀) ^ 2 * φ (x, t))) t := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -2 * lam * β * (τ - t₀)) (-2 * lam * β) t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-2 * lam * β)
      exact ((hlin.fun_mul hφt').const_mul s).congr_deriv (by ring)
    exact (h1.fun_add h2).deriv
  have hgrad_q : gradient (fun y ↦ carlemanConjPot (fun p ↦ s * φ p) y t) x =
      (s ^ 2 * lam ^ 2) • ((2 * lam * φ (x, t) ^ 2 * ‖gradient d x‖ ^ 2) • gradient d x +
        φ (x, t) ^ 2 • gradient (fun y ↦ ‖gradient d y‖ ^ 2) x) +
      (s * (-2 * lam ^ 2 * β * (t - t₀) * φ (x, t))) • gradient d x := by
    rw [show (fun y ↦ carlemanConjPot (fun p ↦ s * φ p) y t) =
      fun y ↦ (s ^ 2 * lam ^ 2) * (φ (y, t) ^ 2 * ‖gradient d y‖ ^ 2) +
        (s * (-2 * lam * β * (t - t₀))) * φ (y, t) from funext fun y ↦ by rw [hq_eq]; ring]
    have hφd : DifferentiableAt ℝ (fun y ↦ φ (y, t)) x :=
      (hφ_slice t).differentiable (by norm_num) x
    have hnd : DifferentiableAt ℝ (fun y ↦ ‖gradient d y‖ ^ 2) x :=
      hgd_norm.differentiable (by norm_num) x
    have hprod : DifferentiableAt ℝ (fun y ↦ φ (y, t) ^ 2 * ‖gradient d y‖ ^ 2) x :=
      (hφd.fun_pow 2).fun_mul hnd
    have hf1 : DifferentiableAt ℝ (fun y ↦ (s ^ 2 * lam ^ 2) * (φ (y, t) ^ 2 * ‖gradient d y‖ ^ 2))
        x := hprod.const_mul _
    have hf2 : DifferentiableAt ℝ (fun y ↦ (s * (-2 * lam * β * (t - t₀))) * φ (y, t)) x :=
      hφd.const_mul _
    have hadd : gradient (fun y ↦ (s ^ 2 * lam ^ 2) * (φ (y, t) ^ 2 * ‖gradient d y‖ ^ 2) +
          (s * (-2 * lam * β * (t - t₀))) * φ (y, t)) x =
        (s ^ 2 * lam ^ 2) • gradient (fun y ↦ φ (y, t) ^ 2 * ‖gradient d y‖ ^ 2) x +
          (s * (-2 * lam * β * (t - t₀))) • gradient (fun y ↦ φ (y, t)) x := by
      rw [gradient, fderiv_fun_add hf1 hf2,
        fderiv_const_mul hprod _, fderiv_const_mul hφd _,
        map_add, map_smul, map_smul]; rfl
    rw [hadd, gradient_mul_eq (hφd.fun_pow 2) hnd, gradient_sq_eq hφd,
      gradient_carlemanPhi (hd.differentiable (by norm_num) x)]
    simp only [smul_smul, φ]
    exact congrArg₂ (· + ·)
      (congrArg _ (congrArg (· + _) (congrArg (· • _) (by ring))))
      (congrArg (· • _) (by ring))
  have hlap_φ_split : ∀ y, Δ (fun z ↦ φ (z, t)) y = φt t * Δ φx y := fun y ↦ by
    have hfun : (fun z ↦ φ (z, t)) = (φt t) • φx := funext fun z ↦ by
      simp only [φ, hφ_split, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hfun, InnerProductSpace.laplacian_smul (φt t) (hφx.of_le (by norm_num)).contDiffAt,
      smul_eq_mul]
  have hlap_sφ : Δ (fun y ↦ s * φ (y, t)) x = s * Δ (fun y ↦ φ (y, t)) x := by
    have hfun : (fun y ↦ s * φ (y, t)) = s • (fun y ↦ φ (y, t)) := rfl
    rw [hfun, InnerProductSpace.laplacian_smul s ((hφ_slice t).of_le (by norm_num)).contDiffAt,
      smul_eq_mul]
  have hlap2_sφ : Δ (fun y ↦ Δ (fun z ↦ s * φ (z, t)) y) x = s * (φt t * Δ (Δ φx) x) := by
    have hfun : (fun y ↦ Δ (fun z ↦ s * φ (z, t)) y) = (s * φt t) • Δ φx := funext fun y ↦ by
      have hf : (fun z ↦ s * φ (z, t)) = (s * φt t) • φx := funext fun z ↦ by
        simp only [φ, hφ_split, Pi.smul_apply, smul_eq_mul]; ring
      rw [hf, InnerProductSpace.laplacian_smul _ (hφx.of_le (by norm_num)).contDiffAt]
      simp [smul_eq_mul]
    rw [hfun, InnerProductSpace.laplacian_smul _ hΔφx_cd.contDiffAt, smul_eq_mul, mul_assoc]
  rw [carlemanZeroOrderPot_apply, hdt_q, hgrad_q, hgrad_sφ, hq_eq, hlap_sφ, hlap2_sφ]
  have hlap_φ_val : Δ (fun y ↦ φ (y, t)) x =
      lam * φ (x, t) * Δ d x + lam ^ 2 * φ (x, t) * ‖gradient d x‖ ^ 2 :=
    laplacian_carlemanPhi (hd.of_le (by norm_num)).contDiffAt lam β t₀ t
  have hlap_φ_eq : φt t * Δ φx x = Δ (fun y ↦ φ (y, t)) x := (hlap_φ_split x).symm
  rw [inner_add_left, real_inner_smul_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  simp only [A₂, A₁, hlap_φ_eq, φ]
  rw [hlap_φ_val]
  ring

/-- Temporal continuity of the time derivative of the Carleman energy density at fixed $x$. -/
theorem continuous_deriv_carlemanEnergy_time {ψ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun τ ↦ deriv (fun u ↦ ‖gradient (fun y ↦ v (y, u)) x‖ ^ 2 -
      carlemanConjPot ψ x u * v (x, u) ^ 2) τ) := by
  have h1 := continuous_deriv_carlemanEnergy hψ hv
  have hγ : Continuous (fun τ : ℝ ↦ (x, τ)) := continuous_const.prodMk continuous_id
  have h2 := h1.comp hγ
  have heq : ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (fun τ ↦ ‖gradient (fun y ↦ v (y, τ)) p.1‖ ^ 2 -
        carlemanConjPot ψ p.1 τ * v (p.1, τ) ^ 2) p.2) ∘ fun τ : ℝ ↦ (x, τ)) =
      (fun τ ↦ deriv (fun u ↦ ‖gradient (fun y ↦ v (y, u)) x‖ ^ 2 -
        carlemanConjPot ψ x u * v (x, u) ^ 2) τ) := by
    funext τ; rfl
  rwa [heq] at h2

/-- Pointwise back-transformation bound converting the conjugated symmetric--skew Carleman
density for $v = e^\psi z$ back to the weighted derivatives of $z$. -/
theorem carleman_pointwise_back_bound
    {ψ z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {s K_g K_t K_Δφ c₁ c₃ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hz : ContDiff ℝ 2 z)
    (hs1 : 1 ≤ s) (hc₁ : 0 < c₁) (hc₃ : 0 < c₃)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hgψ_le : ‖gradient (fun y ↦ ψ (y, t)) x‖ ≤ s * K_g)
    (hdtψ_le : |deriv (fun τ ↦ ψ (x, τ)) t| ≤ s * K_t)
    (hΔψ_le : |Δ (fun y ↦ ψ (y, t)) x| ≤ s * K_Δφ) :
    let v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ Real.exp (ψ p) * z p
    let C_back : ℝ := max 3 (max ((2 + 24 * K_g ^ 2) / c₁)
      ((1 + 2 * K_g ^ 2 + 3 * (K_t + K_Δφ) ^ 2 + 3 * (2 * K_Δφ + K_t) ^ 2) / c₃))
    ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
      s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
        Real.exp (ψ (x, t)) ^ 2 ≤
      C_back * (carlemanSymOp ψ v x t ^ 2 + carlemanSkewOp ψ v x t ^ 2 +
        c₁ * s * ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2 + c₃ * s ^ 3 * v (x, t) ^ 2) := by
  intro v C_back
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hv_cd : ContDiff ℝ 2 v := hψ.exp.mul hz
  have hz_eq_v : ∀ p, z p = Real.exp (-ψ p) * v p := fun p ↦ by
    simp only [v, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hcancel : Real.exp (ψ (x, t)) * Real.exp (-ψ (x, t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3sq : ∀ a b c : ℝ, (a - b - c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := fun a b c ↦ by
    nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b - c)]
  have hgrad_z_eq : Real.exp (ψ (x, t)) • gradient (fun y ↦ z (y, t)) x =
      gradient (fun y ↦ v (y, t)) x - v (x, t) • gradient (fun y ↦ ψ (y, t)) x := by
    have hgv : gradient (fun y ↦ v (y, t)) x =
        Real.exp (ψ (x, t)) • gradient (fun y ↦ z (y, t)) x +
          v (x, t) • gradient (fun y ↦ ψ (y, t)) x := by
      rw [gradient_exp_mul_eq hψ hz x t, smul_add, smul_smul]
    rw [hgv]; abel
  have hgrad_z_bd : ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 * Real.exp (ψ (x, t)) ^ 2 ≤
      2 * ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2 + 2 * (s * K_g) ^ 2 * v (x, t) ^ 2 := by
    have hlhs : ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 * Real.exp (ψ (x, t)) ^ 2 =
        ‖Real.exp (ψ (x, t)) • gradient (fun y ↦ z (y, t)) x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]; ring
    rw [hlhs, hgrad_z_eq]
    have htri : ‖gradient (fun y ↦ v (y, t)) x - v (x, t) • gradient (fun y ↦ ψ (y, t)) x‖ ≤
        ‖gradient (fun y ↦ v (y, t)) x‖ + |v (x, t)| * (s * K_g) := by
      calc _ ≤ ‖gradient (fun y ↦ v (y, t)) x‖ + ‖v (x, t) • gradient (fun y ↦ ψ (y, t)) x‖ :=
            norm_sub_le _ _
        _ = ‖gradient (fun y ↦ v (y, t)) x‖ + |v (x, t)| * ‖gradient (fun y ↦ ψ (y, t)) x‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hgψ_le (abs_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hvabs : (|v (x, t)| * (s * K_g)) ^ 2 = (s * K_g) ^ 2 * v (x, t) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    nlinarith [sq_nonneg (‖gradient (fun y ↦ v (y, t)) x‖ - |v (x, t)| * (s * K_g))]
  have hb2 : (2 * ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ) ^ 2 ≤
      4 * (s * K_g) ^ 2 * ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2 := by
    have h1 : |⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ| ≤
        s * K_g * ‖gradient (fun y ↦ v (y, t)) x‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgψ_le (norm_nonneg _))
    have h2 : ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ ^ 2 ≤
        (s * K_g * ‖gradient (fun y ↦ v (y, t)) x‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith
  have hΔ_z_bd : Δ (fun y ↦ z (y, t)) x ^ 2 * Real.exp (ψ (x, t)) ^ 2 ≤
      3 * carlemanSymOp ψ v x t ^ 2 +
        12 * (s * K_g) ^ 2 * ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2 +
        3 * (s * (K_t + K_Δφ)) ^ 2 * v (x, t) ^ 2 := by
    have hΔ_eq : Real.exp (ψ (x, t)) * Δ (fun y ↦ z (y, t)) x =
        -carlemanSymOp ψ v x t -
          2 * ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ -
          (deriv (fun τ ↦ ψ (x, τ)) t + Δ (fun y ↦ ψ (y, t)) x) * v (x, t) := by
      have hfun : (fun y ↦ z (y, t)) = fun y ↦ Real.exp (-ψ (y, t)) * v (y, t) :=
        funext fun y ↦ hz_eq_v (y, t)
      rw [hfun, laplacian_exp_neg_mul hψ hv_cd x t, ← mul_assoc, hcancel, one_mul]
      simp only [carlemanSymOp_apply, carlemanConjPot_apply]; ring
    have hlhs : Δ (fun y ↦ z (y, t)) x ^ 2 * Real.exp (ψ (x, t)) ^ 2 =
        (Real.exp (ψ (x, t)) * Δ (fun y ↦ z (y, t)) x) ^ 2 := by ring
    have hc1 : |deriv (fun τ ↦ ψ (x, τ)) t + Δ (fun y ↦ ψ (y, t)) x| ≤ s * (K_t + K_Δφ) :=
      (abs_add_le _ _).trans (by linarith)
    have hc2 : ((deriv (fun τ ↦ ψ (x, τ)) t + Δ (fun y ↦ ψ (y, t)) x) * v (x, t)) ^ 2 ≤
        (s * (K_t + K_Δφ)) ^ 2 * v (x, t) ^ 2 := by
      rw [mul_pow, ← sq_abs (deriv _ t + _)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hc1 2) (sq_nonneg _)
    rw [hlhs, hΔ_eq]
    have := h3sq (-carlemanSymOp ψ v x t)
      (2 * ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ)
      ((deriv (fun τ ↦ ψ (x, τ)) t + Δ (fun y ↦ ψ (y, t)) x) * v (x, t))
    nlinarith
  have hdt_z_bd : deriv (fun τ ↦ z (x, τ)) t ^ 2 * Real.exp (ψ (x, t)) ^ 2 ≤
      3 * carlemanSkewOp ψ v x t ^ 2 +
        12 * (s * K_g) ^ 2 * ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2 +
        3 * (s * (2 * K_Δφ + K_t)) ^ 2 * v (x, t) ^ 2 := by
    have hdt_eq : Real.exp (ψ (x, t)) * deriv (fun τ ↦ z (x, τ)) t =
        carlemanSkewOp ψ v x t -
          2 * ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ -
          (2 * Δ (fun y ↦ ψ (y, t)) x + deriv (fun τ ↦ ψ (x, τ)) t) * v (x, t) := by
      have hfun : (fun τ ↦ z (x, τ)) = fun τ ↦ Real.exp (-ψ (x, τ)) * v (x, τ) :=
        funext fun τ ↦ hz_eq_v (x, τ)
      rw [hfun, deriv_exp_neg_mul_time (hψ.of_le one_le_two) (hv_cd.of_le one_le_two) x t,
        ← mul_assoc, hcancel, one_mul]
      simp only [carlemanSkewOp_apply]; ring
    have hlhs : deriv (fun τ ↦ z (x, τ)) t ^ 2 * Real.exp (ψ (x, t)) ^ 2 =
        (Real.exp (ψ (x, t)) * deriv (fun τ ↦ z (x, τ)) t) ^ 2 := by ring
    have hc1 : |2 * Δ (fun y ↦ ψ (y, t)) x + deriv (fun τ ↦ ψ (x, τ)) t| ≤
        s * (2 * K_Δφ + K_t) :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos two_pos]; linarith)
    have hc2 : ((2 * Δ (fun y ↦ ψ (y, t)) x + deriv (fun τ ↦ ψ (x, τ)) t) * v (x, t)) ^ 2 ≤
        (s * (2 * K_Δφ + K_t)) ^ 2 * v (x, t) ^ 2 := by
      rw [mul_pow, ← sq_abs (2 * _ + _)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hc1 2) (sq_nonneg _)
    rw [hlhs, hdt_eq]
    have := h3sq (carlemanSkewOp ψ v x t)
      (2 * ⟪gradient (fun y ↦ ψ (y, t)) x, gradient (fun y ↦ v (y, t)) x⟫_ℝ)
      ((2 * Δ (fun y ↦ ψ (y, t)) x + deriv (fun τ ↦ ψ (x, τ)) t) * v (x, t))
    nlinarith
  have hinv_le : 1 / s ≤ 1 := (div_le_one hs_pos).mpr hs1
  have hs_le_s3 : s ≤ s ^ 3 := by
    have hs2 : s ≤ s ^ 2 := by nlinarith
    have hs23 : s ^ 2 ≤ s ^ 3 := by
      simpa [pow_succ] using mul_le_mul_of_nonneg_left hs1 (sq_nonneg s)
    exact hs2.trans hs23
  have h1s : (1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 * Real.exp (ψ (x, t)) ^ 2 +
        Δ (fun y ↦ z (y, t)) x ^ 2 * Real.exp (ψ (x, t)) ^ 2) ≤
      3 * carlemanSymOp ψ v x t ^ 2 + 3 * carlemanSkewOp ψ v x t ^ 2 +
      24 * K_g ^ 2 * s * ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2 +
      (3 * (K_t + K_Δφ) ^ 2 + 3 * (2 * K_Δφ + K_t) ^ 2) * s ^ 3 * v (x, t) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hdt_z_bd hΔ_z_bd) (by positivity : 0 ≤ 1 / s)
    have hsimp : (1 / s) * (3 * carlemanSkewOp ψ v x t ^ 2 +
          12 * (s * K_g) ^ 2 * ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2 +
          3 * (s * (2 * K_Δφ + K_t)) ^ 2 * v (x, t) ^ 2 +
          (3 * carlemanSymOp ψ v x t ^ 2 +
            12 * (s * K_g) ^ 2 * ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2 +
            3 * (s * (K_t + K_Δφ)) ^ 2 * v (x, t) ^ 2)) =
        (1 / s) * (3 * carlemanSymOp ψ v x t ^ 2 + 3 * carlemanSkewOp ψ v x t ^ 2) +
        24 * K_g ^ 2 * s * ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2 +
        (3 * (K_t + K_Δφ) ^ 2 + 3 * (2 * K_Δφ + K_t) ^ 2) * s * v (x, t) ^ 2 := by
      field_simp; ring
    have h1 := mul_le_of_le_one_left
      (by positivity : 0 ≤ 3 * carlemanSymOp ψ v x t ^ 2 + 3 * carlemanSkewOp ψ v x t ^ 2) hinv_le
    have h2 : (3 * (K_t + K_Δφ) ^ 2 + 3 * (2 * K_Δφ + K_t) ^ 2) * s * v (x, t) ^ 2 ≤
        (3 * (K_t + K_Δφ) ^ 2 + 3 * (2 * K_Δφ + K_t) ^ 2) * s ^ 3 * v (x, t) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs_le_s3 (by positivity)) (sq_nonneg _)
    linarith
  have h2s : s * (‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 * Real.exp (ψ (x, t)) ^ 2) ≤
      2 * s * ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2 + 2 * K_g ^ 2 * s ^ 3 * v (x, t) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hgrad_z_bd hs_pos.le; linarith
  have hzv : z (x, t) ^ 2 * Real.exp (ψ (x, t)) ^ 2 = v (x, t) ^ 2 := by simp only [v]; ring
  have hC3 : (3 : ℝ) ≤ C_back := le_max_left _ _
  have hCg : 2 + 24 * K_g ^ 2 ≤ C_back * c₁ :=
    (div_le_iff₀ hc₁).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hCv : 1 + 2 * K_g ^ 2 + 3 * (K_t + K_Δφ) ^ 2 + 3 * (2 * K_Δφ + K_t) ^ 2 ≤ C_back * c₃ :=
    (div_le_iff₀ hc₃).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hmul_sym := mul_le_mul_of_nonneg_right hC3 (sq_nonneg (carlemanSymOp ψ v x t))
  have hmul_skew := mul_le_mul_of_nonneg_right hC3 (sq_nonneg (carlemanSkewOp ψ v x t))
  have hmul_g := mul_le_mul_of_nonneg_right hCg
    (by positivity : 0 ≤ s * ‖gradient (fun y ↦ v (y, t)) x‖ ^ 2)
  have hmul_v := mul_le_mul_of_nonneg_right hCv (by positivity : 0 ≤ s ^ 3 * v (x, t) ^ 2)
  have hL_exp : ((1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 + Δ (fun y ↦ z (y, t)) x ^ 2) +
        s * ‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 + s ^ 3 * z (x, t) ^ 2) *
        Real.exp (ψ (x, t)) ^ 2 =
      (1 / s) * (deriv (fun τ ↦ z (x, τ)) t ^ 2 * Real.exp (ψ (x, t)) ^ 2 +
        Δ (fun y ↦ z (y, t)) x ^ 2 * Real.exp (ψ (x, t)) ^ 2) +
      s * (‖gradient (fun y ↦ z (y, t)) x‖ ^ 2 * Real.exp (ψ (x, t)) ^ 2) +
      s ^ 3 * (z (x, t) ^ 2 * Real.exp (ψ (x, t)) ^ 2) := by ring
  rw [hL_exp, hzv]
  linarith

end RellichMorawetz

end TauCeti.PDE
