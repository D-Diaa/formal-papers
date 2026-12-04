/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Barrier Calculus: $C^4$ Schwarz Symmetry, BCD Inequalities, and $C^{1,1}$ Lower Bounds

Under standard Lean axioms, multivariable calculus infrastructure for barrier arguments in
second-order elliptic PDEs and Sum Hessian equations on $\mathbb{R}^N$:

* **Coordinate partial derivatives and $C^4$ Schwarz symmetry**: `PaperLib.PDE.partialDeriv`,
  `PaperLib.PDE.partialDeriv_def`, `PaperLib.PDE.partialDeriv_comm`,
  `PaperLib.PDE.hessianMatrix_symm_entry`, `PaperLib.PDE.partialDeriv_hessianMatrix_comm`, and
  `PaperLib.PDE.partialDeriv_partialDeriv_hessianMatrix_comm`.
* **Brendle–Choi–Daskalopoulos (BCD) maximum-eigenvalue differential inequalities**:
  `PaperLib.PDE.bcd_first_and_second_deriv`, giving the exact first-derivative identity on the
  maximal eigenspace and the second-derivative lower bound with the off-diagonal spectral-gap
  sum.
* **$C^{1,1}$ symmetric second-difference lower bounds**:
  `PaperLib.PDE.second_deriv_comp_ge_of_lipschitz_fderiv` and
  `PaperLib.PDE.second_deriv_comp_ge_of_rpow_convex`.

## Main definitions

* `PaperLib.PDE.partialDeriv`: coordinate partial derivative $\partial_i u(x) = Du(x)(e_i)$ on
  $\mathbb{R}^N$.

## Main results

* `PaperLib.PDE.partialDeriv_def`, `PaperLib.PDE.partialDeriv_comm`,
  `PaperLib.PDE.hessianMatrix_symm_entry`, `PaperLib.PDE.partialDeriv_hessianMatrix_comm`,
  `PaperLib.PDE.partialDeriv_partialDeriv_hessianMatrix_comm`: definitional unfolding and
  second-, third-, and fourth-order Schwarz symmetry for coordinate partials and the Euclidean
  Hessian `euclidHessian`.
* `PaperLib.PDE.bcd_first_and_second_deriv`: Brendle–Choi–Daskalopoulos (BCD) first-derivative
  identity and second-derivative lower bound at an upper touching point of the largest Hessian
  eigenvalue.
* `PaperLib.PDE.second_deriv_comp_ge_of_lipschitz_fderiv`,
  `PaperLib.PDE.second_deriv_comp_ge_of_rpow_convex`: second-derivative lower bounds along $C^2$
  curves composed with $C^{1,1}$ functions and with $C^{1,1}$ maps whose $1/k$-th power is
  convex in the gradient argument.

## References

* L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second order
  elliptic equations, III: Functions of the eigenvalues of the Hessian*, Acta Math. 155 (1985),
  261–301, DOI: `10.1007/bf02392544`.
* J.-B. Hiriart-Urruty and C. Lemaréchal, *Fundamentals of Convex Analysis*, Springer, 2001,
  DOI: `10.1007/978-3-642-56468-0`.
* R. Haslhofer and B. Kleiner, *On Brendle's estimate for the inscribed radius under mean
  curvature flow*, Int. Math. Res. Not. IMRN 2015, no. 15, 6558–6561 (2014),
  DOI: `10.1093/imrn/rnu139`.
* B. Andrews, P. Guan, and L. Ni, *Flow by powers of the Gauss curvature*, Adv. Math. 299 (2016),
  174–201, DOI: `10.1016/j.aim.2016.05.008`.
-/

public section
noncomputable section

open Filter Matrix Metric Set Topology
open scoped NNReal

namespace PaperLib.PDE

open TauCeti.PDE

/-! ### 1. Coordinate Partial Derivatives and $C^4$ Schwarz Symmetry -/

section PartialDerivSchwarz

variable {N : ℕ}

/-- Coordinate partial derivative $\partial_i u(x) = D u(x)(e_i)$ on $\mathbb{R}^N$. -/
@[expose] def partialDeriv (u : EuclideanSpace ℝ (Fin N) → ℝ) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `partialDeriv u i x`. -/
theorem partialDeriv_def (u : EuclideanSpace ℝ (Fin N) → ℝ) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin N)) :
    partialDeriv u i x = fderiv ℝ u x (EuclideanSpace.single i 1) := rfl

private lemma partialDeriv_congr_of_eventuallyEq {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (h : u =ᶠ[𝓝 x] v) (i : Fin N) :
    partialDeriv u i x = partialDeriv v i x := by
  simp only [partialDeriv, h.fderiv_eq]

private lemma hessianMatrix_apply_eq_partialDeriv (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (a b : Fin N) :
    euclidHessian u x a b = partialDeriv (partialDeriv u b) a x := by
  rw [euclidHessian_apply]; rfl

private lemma contDiffAt_partialDeriv {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {m : ℕ} (hu : ContDiffAt ℝ (m + 1 : ℕ) u x) (i : Fin N) :
    ContDiffAt ℝ (m : ℕ) (partialDeriv u i) x := by
  have hfd : ContDiffAt ℝ (m : ℕ) (fderiv ℝ u) x := hu.fderiv_right (by norm_cast)
  have happ : ContDiff ℝ (m : ℕ)
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff
  exact happ.contDiffAt.comp x hfd

private lemma contDiffOn_partialDeriv {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {m : ℕ}
    (hu : ContDiffOn ℝ (m + 1 : ℕ) u Ω) (i : Fin N) :
    ContDiffOn ℝ (m : ℕ) (partialDeriv u i) Ω := fun _ hx ↦
  (contDiffAt_partialDeriv (hu.contDiffAt (hΩ.mem_nhds hx)) i).contDiffWithinAt

private lemma partialDeriv_partialDeriv_eq_fderiv_fderiv {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u x) (a b : Fin N) :
    partialDeriv (partialDeriv u a) b x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single a (1 : ℝ)) x)
  have hfun : partialDeriv u a = fun y ↦ fderiv ℝ u y (EuclideanSpace.single a 1) :=
    funext fun _ ↦ rfl
  rw [partialDeriv, hfun, hclm.fderiv]; simp

/-- Schwarz symmetry of second coordinate partial derivatives for $u \in C^2(\Omega)$ on an open
set $\Omega \subseteq \mathbb{R}^N$. -/
theorem partialDeriv_comm {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Ω) (hu : ContDiffOn ℝ 2 u Ω) (a b : Fin N) :
    partialDeriv (partialDeriv u a) b x = partialDeriv (partialDeriv u b) a x := by
  have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
  rw [partialDeriv_partialDeriv_eq_fderiv_fderiv hu_at a b,
    partialDeriv_partialDeriv_eq_fderiv_fderiv hu_at b a]
  exact hu_at.isSymmSndFDerivAt (by simp) (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)

/-- Symmetry of entries of `euclidHessian u x` for $u \in C^2(\Omega)$ on an open set $\Omega$. -/
theorem hessianMatrix_symm_entry {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Ω) (hu : ContDiffOn ℝ 2 u Ω) (a b : Fin N) :
    euclidHessian u x a b = euclidHessian u x b a := by
  rw [hessianMatrix_apply_eq_partialDeriv, hessianMatrix_apply_eq_partialDeriv]
  exact partialDeriv_comm hΩ hx hu b a

/-- Third-order Schwarz symmetry for `euclidHessian`: for $u \in C^3(\Omega)$ on an open set
$\Omega \subseteq \mathbb{R}^N$, $\partial_i (\partial_a \partial_b u)(x) =
\partial_b (\partial_a \partial_i u)(x)$. -/
theorem partialDeriv_hessianMatrix_comm {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Ω) (hu : ContDiffOn ℝ 3 u Ω) (a b i : Fin N) :
    partialDeriv (fun y ↦ euclidHessian u y a b) i x =
      partialDeriv (fun y ↦ euclidHessian u y a i) b x := by
  have hu2 : ContDiffOn ℝ 2 u Ω := hu.of_le (by norm_num)
  have h1 : (fun y ↦ euclidHessian u y a b) =ᶠ[𝓝 x] partialDeriv (partialDeriv u a) b :=
    Filter.mem_of_superset (hΩ.mem_nhds hx) fun y hy ↦ by
      change euclidHessian u y a b = partialDeriv (partialDeriv u a) b y
      rw [hessianMatrix_apply_eq_partialDeriv]; exact partialDeriv_comm hΩ hy hu2 b a
  have h2 : (fun y ↦ euclidHessian u y a i) =ᶠ[𝓝 x] partialDeriv (partialDeriv u a) i :=
    Filter.mem_of_superset (hΩ.mem_nhds hx) fun y hy ↦ by
      change euclidHessian u y a i = partialDeriv (partialDeriv u a) i y
      rw [hessianMatrix_apply_eq_partialDeriv]; exact partialDeriv_comm hΩ hy hu2 i a
  have hua : ContDiffOn ℝ 2 (partialDeriv u a) Ω :=
    contDiffOn_partialDeriv hΩ (m := 2) (by simpa using hu) a
  rw [partialDeriv_congr_of_eventuallyEq h1 i, partialDeriv_congr_of_eventuallyEq h2 b]
  exact partialDeriv_comm hΩ hx hua b i

/-- Fourth-order Schwarz symmetry for `euclidHessian`: for $u \in C^4(\Omega)$ on an open set
$\Omega \subseteq \mathbb{R}^N$, $\partial_j \partial_i (\partial_a \partial_b u)(x) =
\partial_b \partial_a (\partial_i \partial_j u)(x)$. -/
theorem partialDeriv_partialDeriv_hessianMatrix_comm {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Ω) (hu : ContDiffOn ℝ 4 u Ω) (a b i j : Fin N) :
    partialDeriv (fun y ↦ partialDeriv (fun z ↦ euclidHessian u z a b) i y) j x =
      partialDeriv (fun y ↦ partialDeriv (fun z ↦ euclidHessian u z i j) a y) b x := by
  have hu2 : ContDiffOn ℝ 2 u Ω := hu.of_le (by norm_num)
  have hDb : ContDiffOn ℝ 3 (partialDeriv u b) Ω :=
    contDiffOn_partialDeriv hΩ (m := 3) (by simpa using hu) b
  have hDi : ContDiffOn ℝ 3 (partialDeriv u i) Ω :=
    contDiffOn_partialDeriv hΩ (m := 3) (by simpa using hu) i
  have hDib : ContDiffOn ℝ 2 (partialDeriv (partialDeriv u b) i) Ω :=
    contDiffOn_partialDeriv hΩ (m := 2) (by simpa using hDb) i
  have hDji : ContDiffOn ℝ 2 (partialDeriv (partialDeriv u i) j) Ω :=
    contDiffOn_partialDeriv hΩ (m := 2) (by simpa using hDi) j
  rw [show (fun z ↦ euclidHessian u z a b) = partialDeriv (partialDeriv u b) a from
      funext fun z ↦ hessianMatrix_apply_eq_partialDeriv u z a b,
    show (fun z ↦ euclidHessian u z i j) = partialDeriv (partialDeriv u j) i from
      funext fun z ↦ hessianMatrix_apply_eq_partialDeriv u z i j]
  have hstep1 : partialDeriv (partialDeriv (partialDeriv u b) a) i =ᶠ[𝓝 x]
      partialDeriv (partialDeriv (partialDeriv u b) i) a :=
    Filter.mem_of_superset (hΩ.mem_nhds hx) fun y hy ↦
      partialDeriv_comm hΩ hy (hDb.of_le (by norm_num)) a i
  have hstep3 : partialDeriv (partialDeriv (partialDeriv u b) i) j =ᶠ[𝓝 x]
      partialDeriv (partialDeriv (partialDeriv u i) b) j :=
    Filter.mem_of_superset (hΩ.mem_nhds hx) fun y hy ↦
      partialDeriv_congr_of_eventuallyEq
        (Filter.mem_of_superset (hΩ.mem_nhds hy) fun z hz ↦ partialDeriv_comm hΩ hz hu2 b i) j
  have hstep4 : partialDeriv (partialDeriv (partialDeriv u i) b) j =ᶠ[𝓝 x]
      partialDeriv (partialDeriv (partialDeriv u i) j) b :=
    Filter.mem_of_superset (hΩ.mem_nhds hx) fun y hy ↦
      partialDeriv_comm hΩ hy (hDi.of_le (by norm_num)) b j
  have hstep6 : partialDeriv (partialDeriv (partialDeriv u i) j) a =ᶠ[𝓝 x]
      partialDeriv (partialDeriv (partialDeriv u j) i) a :=
    Filter.mem_of_superset (hΩ.mem_nhds hx) fun y hy ↦
      partialDeriv_congr_of_eventuallyEq
        (Filter.mem_of_superset (hΩ.mem_nhds hy) fun z hz ↦ partialDeriv_comm hΩ hz hu2 i j) a
  calc partialDeriv (partialDeriv (partialDeriv (partialDeriv u b) a) i) j x
      = partialDeriv (partialDeriv (partialDeriv (partialDeriv u b) i) a) j x :=
        partialDeriv_congr_of_eventuallyEq hstep1 j
    _ = partialDeriv (partialDeriv (partialDeriv (partialDeriv u b) i) j) a x :=
        partialDeriv_comm hΩ hx hDib a j
    _ = partialDeriv (partialDeriv (partialDeriv (partialDeriv u i) b) j) a x :=
        partialDeriv_congr_of_eventuallyEq hstep3 a
    _ = partialDeriv (partialDeriv (partialDeriv (partialDeriv u i) j) b) a x :=
        partialDeriv_congr_of_eventuallyEq hstep4 a
    _ = partialDeriv (partialDeriv (partialDeriv (partialDeriv u i) j) a) b x :=
        partialDeriv_comm hΩ hx hDji b a
    _ = partialDeriv (partialDeriv (partialDeriv (partialDeriv u j) i) a) b x :=
        partialDeriv_congr_of_eventuallyEq hstep6 b

end PartialDerivSchwarz

/-! ### 2. Brendle–Choi–Daskalopoulos Maximum-Eigenvalue Inequalities -/

section BCDInequalities

variable {N : ℕ}

private lemma differentiableAt_deriv_of_contDiffAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {t₀ : ℝ} (hf : ContDiffAt ℝ 2 f t₀) :
    DifferentiableAt ℝ (deriv f) t₀ := by
  have h1 : deriv f = fun t ↦ fderiv ℝ f t 1 := funext fun _ ↦ rfl
  rw [h1]
  exact ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (1 : ℝ))

private lemma contDiffAt_line_comp {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 f x₀) (i : Fin N) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ f (x₀ + t • EuclideanSpace.single i 1)) 0 := by
  have hline : ContDiff ℝ 2 (fun t : ℝ ↦ x₀ + t • EuclideanSpace.single i (1 : ℝ)) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hf0 : ContDiffAt ℝ 2 f (x₀ + (0 : ℝ) • EuclideanSpace.single i 1) := by simpa using hf
  exact hf0.comp 0 hline.contDiffAt

private lemma hasDerivAt_line_comp {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hf : DifferentiableAt ℝ f x₀) (i : Fin N) :
    HasDerivAt (fun t : ℝ ↦ f (x₀ + t • EuclideanSpace.single i 1)) (partialDeriv f i x₀) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x₀
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq (x := 0) hline (by simp)

private lemma deriv_deriv_line_comp {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 f x₀) (i : Fin N) :
    deriv (deriv fun t : ℝ ↦ f (x₀ + t • EuclideanSpace.single i 1)) 0 =
      partialDeriv (partialDeriv f i) i x₀ := by
  have hf0 : ContDiffAt ℝ 2 f (x₀ + (0 : ℝ) • EuclideanSpace.single i 1) := by simpa using hf
  have h := hf0.deriv_deriv_comp_add_smul
  simp only [zero_smul, add_zero] at h
  rw [h, partialDeriv_partialDeriv_eq_fderiv_fderiv hf i i]

private lemma hasDerivAt_deriv_mul_at_zero {a b : ℝ → ℝ}
    (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0) :
    HasDerivAt (deriv fun t : ℝ ↦ a t * b t)
      (deriv (deriv a) 0 * b 0 + 2 * deriv a 0 * deriv b 0 + a 0 * deriv (deriv b) 0) 0 := by
  have hev : (deriv fun t : ℝ ↦ a t * b t) =ᶠ[𝓝 0]
      fun t ↦ deriv a t * b t + a t * deriv b t := by
    filter_upwards [(ha.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
      (hb.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero] with t hat hbt
    exact (hat.hasDerivAt.mul hbt.hasDerivAt).deriv
  have ha0 : HasDerivAt a (deriv a 0) 0 := (ha.differentiableAt two_ne_zero).hasDerivAt
  have hb0 : HasDerivAt b (deriv b 0) 0 := (hb.differentiableAt two_ne_zero).hasDerivAt
  have ha'0 : HasDerivAt (deriv a) (deriv (deriv a) 0) 0 :=
    (differentiableAt_deriv_of_contDiffAt ha).hasDerivAt
  have hb'0 : HasDerivAt (deriv b) (deriv (deriv b) 0) 0 :=
    (differentiableAt_deriv_of_contDiffAt hb).hasDerivAt
  exact (((ha'0.mul hb0).add (ha0.mul hb'0)).congr_deriv (by ring)).congr_of_eventuallyEq hev

private lemma quadForm_eq_double_sum (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    v ⬝ᵥ (M *ᵥ v) = ∑ r : Fin N, ∑ s : Fin N, v r * v s * M r s := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma double_sum_diagonal (lam v : Fin N → ℝ) :
    ∑ r : Fin N, ∑ s : Fin N, v r * v s * Matrix.diagonal lam r s =
      ∑ r : Fin N, v r ^ 2 * lam r := by
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · simp [sq]
  · intro s _ hsr; simp [hsr.symm]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma contDiffOn_hessianMatrix_entry {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 4 u Ω)
    (a b : Fin N) : ContDiffOn ℝ 2 (fun y ↦ euclidHessian u y a b) Ω := by
  rw [show (fun y ↦ euclidHessian u y a b) = partialDeriv (partialDeriv u b) a from
    funext fun y ↦ hessianMatrix_apply_eq_partialDeriv u y a b]
  have h1 : ContDiffOn ℝ 3 (partialDeriv u b) Ω :=
    contDiffOn_partialDeriv hΩ (m := 3) (by simpa using hu) b
  exact contDiffOn_partialDeriv hΩ (m := 2) (by simpa using h1) a

private lemma bcd_first_deriv_aux {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hN : 1 ≤ N) (hΩ : IsOpen Ω) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ Ω)
    {u ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 4 u Ω) (hψ : ContDiffOn ℝ 2 ψ Ω)
    {lam : Fin N → ℝ} (hdiag : euclidHessian u x₀ = Matrix.diagonal lam) {μ : ℕ}
    (hlam_eq : ∀ j : Fin N, j.val < μ → lam j = lam ⟨0, hN⟩)
    (hψ0 : ψ x₀ = lam ⟨0, hN⟩)
    (hbound : ∀ x ∈ Ω, ∀ v : Fin N → ℝ, (∑ j : Fin N, v j ^ 2 = 1) →
      v ⬝ᵥ (euclidHessian u x *ᵥ v) ≤ ψ x)
    (i : Fin N) :
    ∀ a b : Fin N, a.val < μ → b.val < μ →
      partialDeriv (fun y ↦ euclidHessian u y a b) i x₀ =
        if a = b then partialDeriv ψ i x₀ else 0 := by
  classical
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ x₀ + t • EuclideanSpace.single i 1
  have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Ω :=
    (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).eventually
      (hΩ.mem_nhds (by simpa [γ] using hx₀))
  have hu2 : ContDiffOn ℝ 2 u Ω := hu.of_le (by norm_num)
  have hf_d0 : ∀ a b : Fin N, HasDerivAt (fun t : ℝ ↦ euclidHessian u (γ t) a b)
      (partialDeriv (fun y ↦ euclidHessian u y a b) i x₀) 0 := fun a b ↦
    hasDerivAt_line_comp (((contDiffOn_hessianMatrix_entry hΩ hu a b).contDiffAt
      (hΩ.mem_nhds hx₀)).differentiableAt two_ne_zero) i
  have hφ_d0 : HasDerivAt (fun t : ℝ ↦ ψ (γ t)) (partialDeriv ψ i x₀) 0 :=
    hasDerivAt_line_comp ((hψ.contDiffAt (hΩ.mem_nhds hx₀)).differentiableAt two_ne_zero) i
  have hquad_deriv : ∀ v : Fin N → ℝ, (∑ j : Fin N, v j ^ 2 = 1) →
      (∀ j : Fin N, μ ≤ j.val → v j = 0) →
      ∑ r : Fin N, ∑ s : Fin N, v r * v s * partialDeriv (fun y ↦ euclidHessian u y r s) i x₀ =
        partialDeriv ψ i x₀ := by
    intro v hv_unit hv_supp
    let g : ℝ → ℝ := fun t ↦ ψ (γ t) - v ⬝ᵥ (euclidHessian u (γ t) *ᵥ v)
    have hg0 : g 0 = 0 := by
      have hsum0 : v ⬝ᵥ (euclidHessian u x₀ *ᵥ v) = lam ⟨0, hN⟩ := by
        rw [quadForm_eq_double_sum, hdiag, double_sum_diagonal]
        have hterm : ∀ r : Fin N, v r ^ 2 * lam r = v r ^ 2 * lam ⟨0, hN⟩ := fun r ↦ by
          by_cases hr : r.val < μ
          · rw [hlam_eq r hr]
          · rw [hv_supp r (Nat.le_of_not_lt hr)]; simp
        simp_rw [hterm, ← Finset.sum_mul, hv_unit, one_mul]
      dsimp only [g, γ]; rw [zero_smul, add_zero, hψ0, hsum0, sub_self]
    have hg_min : IsLocalMin g 0 := by
      filter_upwards [hγ_mem] with t ht
      rw [hg0]; exact sub_nonneg.mpr (hbound (γ t) ht v hv_unit)
    have hq_d : HasDerivAt (fun t ↦ v ⬝ᵥ (euclidHessian u (γ t) *ᵥ v))
        (∑ r : Fin N, ∑ s : Fin N,
          v r * v s * partialDeriv (fun y ↦ euclidHessian u y r s) i x₀) 0 := by
      rw [show (fun t ↦ v ⬝ᵥ (euclidHessian u (γ t) *ᵥ v)) =
          fun t ↦ ∑ r : Fin N, ∑ s : Fin N, v r * v s * euclidHessian u (γ t) r s from
        funext fun t ↦ quadForm_eq_double_sum (euclidHessian u (γ t)) v]
      exact HasDerivAt.fun_sum fun r _ ↦ HasDerivAt.fun_sum fun s _ ↦
        (hf_d0 r s).const_mul (v r * v s)
    have hzero : partialDeriv ψ i x₀ - ∑ r : Fin N, ∑ s : Fin N,
        v r * v s * partialDeriv (fun y ↦ euclidHessian u y r s) i x₀ = 0 := by
      rw [← (hφ_d0.sub hq_d).deriv]; exact hg_min.deriv_eq_zero
    linarith
  have hdiag_d : ∀ a : Fin N, a.val < μ →
      partialDeriv (fun y ↦ euclidHessian u y a a) i x₀ = partialDeriv ψ i x₀ := by
    intro a ha
    let v : Fin N → ℝ := fun j ↦ if j = a then 1 else 0
    have hv_unit : ∑ j : Fin N, v j ^ 2 = 1 := by simp [v]
    have hv_supp : ∀ j : Fin N, μ ≤ j.val → v j = 0 := fun j hj ↦ by
      simp [v, show j ≠ a from fun h ↦ by subst h; omega]
    have hq := hquad_deriv v hv_unit hv_supp
    have hval : ∑ r : Fin N, ∑ s : Fin N,
        v r * v s * partialDeriv (fun y ↦ euclidHessian u y r s) i x₀ =
        partialDeriv (fun y ↦ euclidHessian u y a a) i x₀ := by simp [v]
    linarith
  intro a b ha hb
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]; exact hdiag_d a ha
  · simp only [hab, ↓reduceIte]
    let c : ℝ := 1 / Real.sqrt 2
    have hc2 : c ^ 2 = 1 / 2 := by
      dsimp only [c]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    let v : Fin N → ℝ := fun j ↦ (if j = a then c else 0) + (if j = b then c else 0)
    have hv_unit : ∑ j : Fin N, v j ^ 2 = 1 := by
      have hsplit : ∀ j : Fin N, v j ^ 2 =
          (if j = a then c ^ 2 else 0) + (if j = b then c ^ 2 else 0) := fun j ↦ by
        dsimp only [v]
        by_cases hja : j = a
        · subst hja; simp [hab]
        · by_cases hjb : j = b <;> simp [hja, hjb, Ne.symm hab]
      simp_rw [hsplit, Finset.sum_add_distrib]; simp [hc2]; norm_num
    have hv_supp : ∀ j : Fin N, μ ≤ j.val → v j = 0 := fun j hj ↦ by
      simp [v, show j ≠ a from fun h ↦ by subst h; omega,
        show j ≠ b from fun h ↦ by subst h; omega]
    have hq := hquad_deriv v hv_unit hv_supp
    have hsym_ab : partialDeriv (fun y ↦ euclidHessian u y b a) i x₀ =
        partialDeriv (fun y ↦ euclidHessian u y a b) i x₀ :=
      partialDeriv_congr_of_eventuallyEq (Filter.mem_of_superset (hΩ.mem_nhds hx₀) fun y hy ↦
        hessianMatrix_symm_entry hΩ hy hu2 b a) i
    have hterm : ∀ r s : Fin N, v r * v s * partialDeriv (fun y ↦ euclidHessian u y r s) i x₀ =
        (if r = a ∧ s = a then
          c ^ 2 * partialDeriv (fun y ↦ euclidHessian u y a a) i x₀ else 0) +
        (if r = a ∧ s = b then
          c ^ 2 * partialDeriv (fun y ↦ euclidHessian u y a b) i x₀ else 0) +
        (if r = b ∧ s = a then
          c ^ 2 * partialDeriv (fun y ↦ euclidHessian u y b a) i x₀ else 0) +
        (if r = b ∧ s = b then
          c ^ 2 * partialDeriv (fun y ↦ euclidHessian u y b b) i x₀ else 0) := by
      intro r s
      by_cases hra : r = a <;> by_cases hrb : r = b <;>
        by_cases hsa : s = a <;> by_cases hsb : s = b
      all_goals first
        | exact absurd (hra.symm.trans hrb) hab | exact absurd (hsa.symm.trans hsb) hab
        | simp [v, hra, hrb, hsa, hsb, hab, Ne.symm hab, sq]
    simp_rw [hterm, Finset.sum_add_distrib] at hq
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hc2, hdiag_d a ha, hdiag_d b hb, hsym_ab] at hq
    linarith

private lemma quadForm_perturb_expand {M : Matrix (Fin N) (Fin N) ℝ} (e₀ : Fin N) (w : Fin N → ℝ)
    (hw0 : w e₀ = 0) (hsym : ∀ j : Fin N, M j e₀ = M e₀ j) (t : ℝ) :
    let vt : Fin N → ℝ := fun j ↦ (if j = e₀ then 1 else 0) + t * w j
    vt ⬝ᵥ (M *ᵥ vt) = M e₀ e₀ + 2 * t * (∑ j : Fin N, w j * M e₀ j) +
      t ^ 2 * (∑ r : Fin N, ∑ s : Fin N, w r * w s * M r s) := by
  classical
  intro vt
  rw [quadForm_eq_double_sum]
  have hexp : ∀ r k : Fin N, vt r * vt k * M r k =
      (if r = e₀ ∧ k = e₀ then M e₀ e₀ else 0) +
      (if r = e₀ then t * (w k * M e₀ k) else 0) +
      (if k = e₀ then t * (w r * M e₀ r) else 0) +
      t ^ 2 * (w r * w k * M r k) := fun r k ↦ by
    by_cases hr : r = e₀ <;> by_cases hk : k = e₀
    · subst hr; subst hk; simp [vt, hw0]
    · subst hr; simp [vt, hk, hw0]; ring
    · subst hk; rw [hsym r]; simp [vt, hr, hw0]; ring
    · simp [vt, hr, hk]; ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have h1 : ∑ r : Fin N, ∑ k : Fin N, (if r = e₀ ∧ k = e₀ then M e₀ e₀ else 0) = M e₀ e₀ := by
    simp [ite_and]
  have h2 : ∑ r : Fin N, ∑ k : Fin N, (if r = e₀ then t * (w k * M e₀ k) else 0) =
      t * ∑ k : Fin N, w k * M e₀ k := by simp [Finset.mul_sum]
  have h3 : ∑ r : Fin N, ∑ k : Fin N, (if k = e₀ then t * (w r * M e₀ r) else 0) =
      t * ∑ r : Fin N, w r * M e₀ r := by simp [Finset.mul_sum]
  have h4 : ∑ r : Fin N, ∑ k : Fin N, t ^ 2 * (w r * w k * M r k) =
      t ^ 2 * ∑ r : Fin N, ∑ k : Fin N, w r * w k * M r k := by simp [Finset.mul_sum]
  rw [h1, h2, h3, h4]; ring

private lemma bcd_second_deriv_poly_sum {c : ℝ} {f₀ f₁ f₂ φ : ℝ → ℝ}
    (hφ : ContDiffAt ℝ 2 φ 0) (hf₀ : ContDiffAt ℝ 2 f₀ 0)
    (hf₁ : ContDiffAt ℝ 2 f₁ 0) (hf₂ : ContDiffAt ℝ 2 f₂ 0) :
    deriv (deriv fun t : ℝ ↦ (1 + c * t ^ 2) * φ t - (f₀ t + 2 * t * f₁ t + t ^ 2 * f₂ t)) 0 =
      (2 * c * φ 0 + deriv (deriv φ) 0) -
        (deriv (deriv f₀) 0 + 4 * deriv f₁ 0 + 2 * f₂ 0) := by
  have hp1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ 1 + c * t ^ 2) 0 :=
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).contDiffAt
  have hp2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ 2 * t) 0 := (contDiff_const.mul contDiff_id).contDiffAt
  have hp3 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ 2) 0 := (contDiff_id.pow 2).contDiffAt
  have h1 : HasDerivAt (deriv fun t : ℝ ↦ (1 + c * t ^ 2) * φ t)
      (2 * c * φ 0 + deriv (deriv φ) 0) 0 := by
    have hder : (deriv fun t : ℝ ↦ 1 + c * t ^ 2) = fun t ↦ 2 * c * t := funext fun t ↦
      ((((hasDerivAt_pow 2 t).const_mul c).const_add (1 : ℝ)).congr_deriv (by ring)).deriv
    have hd1 : deriv (fun t : ℝ ↦ 1 + c * t ^ 2) 0 = 0 := by rw [hder]; ring
    have hd2 : deriv (deriv fun t : ℝ ↦ 1 + c * t ^ 2) 0 = 2 * c := by
      rw [hder]; exact (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * c)).congr_deriv (by ring)).deriv
    exact (hasDerivAt_deriv_mul_at_zero hp1 hφ).congr_deriv (by rw [hd1, hd2]; ring)
  have h2 : HasDerivAt (deriv f₀) (deriv (deriv f₀) 0) 0 :=
    (differentiableAt_deriv_of_contDiffAt hf₀).hasDerivAt
  have h3 : HasDerivAt (deriv fun t : ℝ ↦ (2 * t) * f₁ t) (4 * deriv f₁ 0) 0 := by
    have hder : (deriv fun t : ℝ ↦ 2 * t) = fun _ ↦ (2 : ℝ) := funext fun t ↦
      (((hasDerivAt_id' t).const_mul (2 : ℝ)).congr_deriv (by ring)).deriv
    have hd1 : deriv (fun t : ℝ ↦ 2 * t) 0 = 2 := by rw [hder]
    have hd2 : deriv (deriv fun t : ℝ ↦ 2 * t) 0 = 0 := by rw [hder]; simp
    exact (hasDerivAt_deriv_mul_at_zero hp2 hf₁).congr_deriv (by rw [hd1, hd2]; ring)
  have h4 : HasDerivAt (deriv fun t : ℝ ↦ t ^ 2 * f₂ t) (2 * f₂ 0) 0 := by
    have hder : (deriv fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t := funext fun t ↦
      ((hasDerivAt_pow 2 t).congr_deriv (by ring)).deriv
    have hd1 : deriv (fun t : ℝ ↦ t ^ 2) 0 = 0 := by rw [hder]; ring
    have hd2 : deriv (deriv fun t : ℝ ↦ t ^ 2) 0 = 2 := by
      rw [hder]; exact (((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).congr_deriv (by ring)).deriv
    exact (hasDerivAt_deriv_mul_at_zero hp3 hf₂).congr_deriv (by rw [hd1, hd2]; ring)
  have hG_ev : deriv (fun t : ℝ ↦ (1 + c * t ^ 2) * φ t -
      (f₀ t + 2 * t * f₁ t + t ^ 2 * f₂ t)) =ᶠ[𝓝 0]
      fun t ↦ deriv (fun s ↦ (1 + c * s ^ 2) * φ s) t -
        (deriv f₀ t + deriv (fun s ↦ 2 * s * f₁ s) t + deriv (fun s ↦ s ^ 2 * f₂ s) t) := by
    filter_upwards [((hp1.mul hφ).eventually (by simp)).mono fun _ h ↦
        h.differentiableAt two_ne_zero,
      (hf₀.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
      ((hp2.mul hf₁).eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
      ((hp3.mul hf₂).eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero]
      with t hA hB hC hD
    exact (hA.hasDerivAt.sub ((hB.hasDerivAt.add hC.hasDerivAt).add hD.hasDerivAt)).deriv
  exact ((h1.sub ((h2.add h3).add h4)).congr_of_eventuallyEq hG_ev).deriv

/-- **Brendle–Choi–Daskalopoulos (BCD) maximum-eigenvalue differential inequalities** for the
Hessian matrix `euclidHessian u` of a $C^4$ function $u$ touched from above at $x_0$ by a $C^2$
function $\psi$.

If $D^2 u(x_0) = \mathrm{diag}(\lambda)$ has maximal eigenvalue $\lambda_0$ of multiplicity $\mu$
($\lambda_j = \lambda_0$ for $j < \mu$ and $\lambda_j < \lambda_0$ for $j \ge \mu$),
$\psi(x_0) = \lambda_0$, and $v^\top D^2 u(x) v \le \psi(x)$ for all $x \in \Omega$ and unit
vectors $v \in \mathbb{R}^N$, then for every coordinate direction $i \in \mathrm{Fin}\,N$:
1. $\partial_i (D^2 u)_{ab}(x_0) = \delta_{ab}\,\partial_i \psi(x_0)$ for all $a, b < \mu$;
2. $\partial_i^2 \psi(x_0) \ge \partial_i^2 (D^2 u)_{00}(x_0) +
   2 \sum_{j \ge \mu} \frac{(\partial_i (D^2 u)_{0j}(x_0))^2}{\lambda_0 - \lambda_j}$. -/
theorem bcd_first_and_second_deriv {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hN : 1 ≤ N) (hΩ : IsOpen Ω) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ Ω)
    {u ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 4 u Ω) (hψ : ContDiffOn ℝ 2 ψ Ω)
    {lam : Fin N → ℝ} (hdiag : euclidHessian u x₀ = Matrix.diagonal lam)
    {μ : ℕ} (hμ1 : 1 ≤ μ)
    (hlam_eq : ∀ j : Fin N, j.val < μ → lam j = lam ⟨0, hN⟩)
    (hlam_lt : ∀ j : Fin N, μ ≤ j.val → lam j < lam ⟨0, hN⟩)
    (hψ0 : ψ x₀ = lam ⟨0, hN⟩)
    (hbound : ∀ x ∈ Ω, ∀ v : Fin N → ℝ, (∑ j : Fin N, v j ^ 2 = 1) →
      v ⬝ᵥ (euclidHessian u x *ᵥ v) ≤ ψ x)
    (i : Fin N) :
    (∀ a b : Fin N, a.val < μ → b.val < μ →
      partialDeriv (fun y ↦ euclidHessian u y a b) i x₀ =
        if a = b then partialDeriv ψ i x₀ else 0) ∧
    partialDeriv (partialDeriv ψ i) i x₀ ≥
      partialDeriv (fun y ↦ partialDeriv (fun z ↦ euclidHessian u z ⟨0, hN⟩ ⟨0, hN⟩) i y) i x₀ +
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ μ ≤ j.val),
          (partialDeriv (fun y ↦ euclidHessian u y ⟨0, hN⟩ j) i x₀) ^ 2 /
            (lam ⟨0, hN⟩ - lam j) := by
  classical
  refine ⟨bcd_first_deriv_aux hN hΩ hx₀ hu hψ hdiag hlam_eq hψ0 hbound i, ?_⟩
  let e₀ : Fin N := ⟨0, hN⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ x₀ + t • EuclideanSpace.single i 1
  have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Ω :=
    (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).eventually
      (hΩ.mem_nhds (by simpa [γ] using hx₀))
  have hu2 : ContDiffOn ℝ 2 u Ω := hu.of_le (by norm_num)
  have hφ_c2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ ψ (γ t)) 0 :=
    contDiffAt_line_comp (hψ.contDiffAt (hΩ.mem_nhds hx₀)) i
  have hf_c2 : ∀ a b : Fin N, ContDiffAt ℝ 2 (fun t : ℝ ↦ euclidHessian u (γ t) a b) 0 :=
    fun a b ↦ contDiffAt_line_comp
      ((contDiffOn_hessianMatrix_entry hΩ hu a b).contDiffAt (hΩ.mem_nhds hx₀)) i
  have hf_d0 : ∀ a b : Fin N, HasDerivAt (fun t : ℝ ↦ euclidHessian u (γ t) a b)
      (partialDeriv (fun y ↦ euclidHessian u y a b) i x₀) 0 := fun a b ↦
    hasDerivAt_line_comp (((contDiffOn_hessianMatrix_entry hΩ hu a b).contDiffAt
      (hΩ.mem_nhds hx₀)).differentiableAt two_ne_zero) i
  let w : Fin N → ℝ := fun j ↦
    if μ ≤ j.val then partialDeriv (fun y ↦ euclidHessian u y e₀ j) i x₀ / (lam e₀ - lam j) else 0
  have hw0 : w e₀ = 0 := by have hlt : ¬ μ ≤ e₀.val := by simp [e₀]; omega
                            simp [w, hlt]
  let c : ℝ := ∑ j : Fin N, w j ^ 2
  have hc_nonneg : 0 ≤ c := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let q₁ : ℝ → ℝ := fun t ↦ ∑ j : Fin N, w j * euclidHessian u (γ t) e₀ j
  let q₂ : ℝ → ℝ := fun t ↦ ∑ r : Fin N, ∑ s : Fin N, w r * w s * euclidHessian u (γ t) r s
  let G : ℝ → ℝ := fun t ↦
    (1 + c * t ^ 2) * ψ (γ t) - (euclidHessian u (γ t) e₀ e₀ + 2 * t * q₁ t + t ^ 2 * q₂ t)
  have hG0 : G 0 = 0 := by
    have hH0 : euclidHessian u x₀ e₀ e₀ = lam e₀ := by rw [hdiag]; simp
    dsimp only [G, γ]; rw [zero_smul, add_zero, hψ0, hH0]; ring
  have hG_min : IsLocalMin G 0 := by
    filter_upwards [hγ_mem] with t ht
    rw [hG0]
    have hden_pos : 0 < 1 + c * t ^ 2 := by nlinarith [sq_nonneg t]
    let vt : Fin N → ℝ := fun j ↦ (if j = e₀ then 1 else 0) + t * w j
    have hvt_sq : ∑ j : Fin N, vt j ^ 2 = 1 + c * t ^ 2 := by
      have hterm : ∀ j : Fin N, vt j ^ 2 = (if j = e₀ then 1 else 0) + t ^ 2 * w j ^ 2 := fun j ↦ by
        by_cases hj : j = e₀
        · subst hj; simp [vt, hw0]
        · simp [vt, hj]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; simp [c, mul_comm]
    let s : ℝ := 1 / Real.sqrt (1 + c * t ^ 2)
    have hs2 : s ^ 2 = (1 + c * t ^ 2)⁻¹ := by
      dsimp only [s]; rw [div_pow, one_pow, Real.sq_sqrt hden_pos.le, one_div]
    let ut : Fin N → ℝ := fun j ↦ s * vt j
    have hut_unit : ∑ j : Fin N, ut j ^ 2 = 1 := by
      simp_rw [show ∀ j : Fin N, ut j ^ 2 = s ^ 2 * vt j ^ 2 from fun j ↦ by dsimp [ut]; ring,
        ← Finset.mul_sum, hvt_sq, hs2]
      exact inv_mul_cancel₀ hden_pos.ne'
    have hbd := hbound (γ t) ht ut hut_unit
    have hquad_ut : ut ⬝ᵥ (euclidHessian u (γ t) *ᵥ ut) =
        s ^ 2 * (vt ⬝ᵥ (euclidHessian u (γ t) *ᵥ vt)) := by
      rw [quadForm_eq_double_sum, quadForm_eq_double_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [ut]; ring
    have hquad_vt := quadForm_perturb_expand e₀ w hw0
      (fun j ↦ hessianMatrix_symm_entry hΩ ht hu2 j e₀) t
    rw [hquad_ut, hs2, hquad_vt] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd hden_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hden_pos.ne', one_mul] at hmul; linarith
  have hq₁_c2 : ContDiffAt ℝ 2 q₁ 0 := ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hf_c2 e₀ j)
  have hq₂_c2 : ContDiffAt ℝ 2 q₂ 0 :=
    ContDiffAt.sum fun r _ ↦ ContDiffAt.sum fun s _ ↦ contDiffAt_const.mul (hf_c2 r s)
  have hG_c2 : ContDiffAt ℝ 2 G 0 :=
    (((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).contDiffAt.mul hφ_c2).sub
      (((hf_c2 e₀ e₀).add ((contDiff_const.mul contDiff_id).contDiffAt.mul hq₁_c2)).add
        ((contDiff_id.pow 2).contDiffAt.mul hq₂_c2)))
  have hG_d2_nonneg : 0 ≤ deriv (deriv G) 0 :=
    TauCeti.deriv_deriv_nonneg_of_isLocalMin hG_c2.continuousAt hG_min
  have hG_d2_eq := bcd_second_deriv_poly_sum (c := c) hφ_c2 (hf_c2 e₀ e₀) hq₁_c2 hq₂_c2
  have hφ0 : ψ (γ 0) = lam e₀ := by simpa [γ] using hψ0
  have hφ2 := deriv_deriv_line_comp (hψ.contDiffAt (hΩ.mem_nhds hx₀)) i
  have hf02 := deriv_deriv_line_comp
    ((contDiffOn_hessianMatrix_entry hΩ hu e₀ e₀).contDiffAt (hΩ.mem_nhds hx₀)) i
  have hq1_d : deriv q₁ 0 =
      ∑ j : Fin N, w j * partialDeriv (fun y ↦ euclidHessian u y e₀ j) i x₀ :=
    (HasDerivAt.fun_sum fun j _ ↦ (hf_d0 e₀ j).const_mul (w j)).deriv
  have hq2_0 : q₂ 0 = ∑ j : Fin N, w j ^ 2 * lam j := by
    simp only [q₂, γ, zero_smul, add_zero, hdiag]; exact double_sum_diagonal lam w
  have hsum_id : 2 * c * lam e₀ -
      4 * ∑ j : Fin N, w j * partialDeriv (fun y ↦ euclidHessian u y e₀ j) i x₀ -
      2 * ∑ j : Fin N, w j ^ 2 * lam j =
      -(2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ μ ≤ j.val),
          (partialDeriv (fun y ↦ euclidHessian u y e₀ j) i x₀) ^ 2 / (lam e₀ - lam j)) := by
    have hcomb : 2 * c * lam e₀ -
        4 * ∑ j : Fin N, w j * partialDeriv (fun y ↦ euclidHessian u y e₀ j) i x₀ -
        2 * ∑ j : Fin N, w j ^ 2 * lam j =
        2 * ∑ j : Fin N, (w j ^ 2 * (lam e₀ - lam j) -
          2 * w j * partialDeriv (fun y ↦ euclidHessian u y e₀ j) i x₀) := by
      simp only [c, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcomb, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N)) (fun j ↦ μ ≤ j.val)]
    have hzero_rest : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ μ ≤ j.val),
        (w j ^ 2 * (lam e₀ - lam j) -
          2 * w j * partialDeriv (fun y ↦ euclidHessian u y e₀ j) i x₀) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [w, (Finset.mem_filter.mp hj).2]
    rw [hzero_rest, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hge : μ ≤ j.val := (Finset.mem_filter.mp hj).2
    have hgap : lam e₀ - lam j ≠ 0 := sub_ne_zero.mpr (hlam_lt j hge).ne'
    simp only [w, hge, ↓reduceIte]; field_simp [hgap]; ring
  rw [hφ0, hφ2, hf02, hq1_d, hq2_0] at hG_d2_eq
  linarith [hG_d2_nonneg, hG_d2_eq, hsum_id]

end BCDInequalities

/-! ### 3. $C^{1,1}$ Symmetric Second-Difference Lower Bounds -/

section C11SecondDifferenceBounds

private lemma tendsto_neg_zero_right : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun h : ℝ ↦ -h) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  exact h.mono_left nhdsWithin_le_nhds

private lemma deriv_prodMk {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f₁ : ℝ → E₁} {f₂ : ℝ → E₂} {t : ℝ}
    (h₁ : DifferentiableAt ℝ f₁ t) (h₂ : DifferentiableAt ℝ f₂ t) :
    deriv (fun s ↦ (f₁ s, f₂ s)) t = (deriv f₁ t, deriv f₂ t) := by
  change fderiv ℝ (fun s ↦ (f₁ s, f₂ s)) t 1 = (fderiv ℝ f₁ t 1, fderiv ℝ f₂ t 1)
  rw [(h₁.hasFDerivAt.prodMk h₂.hasFDerivAt).fderiv]; rfl

private lemma tendsto_symm_second_diff {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ 0) :
    Tendsto (fun h : ℝ ↦ (φ h - 2 * φ 0 + φ (-h)) / h ^ 2) (𝓝[>] 0) (𝓝 (deriv (deriv φ) 0)) := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp (hφ.eventually (by simp))
  have hd_diff : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 :=
    (differentiableAt_deriv_of_contDiffAt hφ).hasDerivAt
  have hslope : Tendsto (fun t : ℝ ↦ (deriv φ t - deriv φ 0) / t) (𝓝[≠] 0)
      (𝓝 (deriv (deriv φ) 0)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hd_diff
    rwa [show slope (deriv φ) 0 = fun t ↦ (deriv φ t - deriv φ 0) / t from
      funext fun t ↦ by simp [slope_def_field]] at hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hslope ε hε)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀_pos hδ₁_pos)] with h hh
  have hh_pos : 0 < h := hh.1
  have hh_lt0 : h < δ₀ := hh.2.trans_le (min_le_left _ _)
  have hh_lt1 : h < δ₁ := hh.2.trans_le (min_le_right _ _)
  let q : ℝ := (φ h - 2 * φ 0 + φ (-h)) / h ^ 2
  let H : ℝ → ℝ := fun t ↦ (φ t + φ (-t) - 2 * φ 0) - q * t ^ 2
  have hH0 : H 0 = 0 := by simp only [H, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero]; ring
  have hHh : H h = 0 := by simp only [H, q]; field_simp [(pow_pos hh_pos 2).ne']; ring
  have hH_diff : ∀ t ∈ Icc (0 : ℝ) h,
      HasDerivAt H (deriv φ t - deriv φ (-t) - 2 * q * t) t := fun t ht ↦ by
    have ht_ball : dist t 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hh_lt0
    have hnt_ball : dist (-t) 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg ht.1]; exact ht.2.trans_lt hh_lt0
    have h1 : HasDerivAt φ (deriv φ t) t := ((hδ₀ ht_ball).differentiableAt two_ne_zero).hasDerivAt
    have h2 : HasDerivAt (fun s ↦ φ (-s)) (-deriv φ (-t)) t := by
      have hc := ((hδ₀ hnt_ball).differentiableAt two_ne_zero).hasDerivAt.comp t
        (hasDerivAt_id' t).neg
      exact hc.congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ ↦ q * s ^ 2) (2 * q * t) t :=
      ((hasDerivAt_pow 2 t).const_mul q).congr_deriv (by ring)
    exact (((h1.add h2).sub_const (2 * φ 0)).sub h3).congr_deriv (by ring)
  obtain ⟨c, hc_mem, hc_zero⟩ := exists_deriv_eq_zero hh_pos
    (fun t ht ↦ (hH_diff t ht).continuousAt.continuousWithinAt) (hH0.trans hHh.symm)
  have hc_pos : 0 < c := hc_mem.1
  have hc_lt1 : c < δ₁ := hc_mem.2.trans hh_lt1
  have hq_eq : q = (1 / 2 : ℝ) *
      ((deriv φ c - deriv φ 0) / c + (deriv φ (-c) - deriv φ 0) / (-c)) := by
    have hzero : deriv φ c - deriv φ (-c) - 2 * q * c = 0 :=
      (hH_diff c ⟨hc_mem.1.le, hc_mem.2.le⟩).deriv.symm.trans hc_zero
    field_simp [hc_pos.ne']; linarith
  have hpos_bd : dist ((deriv φ c - deriv φ 0) / c) (deriv (deriv φ) 0) < ε :=
    hδ₁ ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc_pos]; exact hc_lt1,
      hc_pos.ne'⟩
  have hneg_bd : dist ((deriv φ (-c) - deriv φ 0) / (-c)) (deriv (deriv φ) 0) < ε :=
    hδ₁ ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hc_pos]; exact hc_lt1,
      neg_ne_zero.mpr hc_pos.ne'⟩
  rw [Real.dist_eq] at hpos_bd hneg_bd ⊢
  change |q - deriv (deriv φ) 0| < ε
  rw [hq_eq]
  have havg : (1 / 2 : ℝ) *
      ((deriv φ c - deriv φ 0) / c + (deriv φ (-c) - deriv φ 0) / (-c)) - deriv (deriv φ) 0 =
      (1 / 2 : ℝ) * (((deriv φ c - deriv φ 0) / c - deriv (deriv φ) 0) +
        ((deriv φ (-c) - deriv φ 0) / (-c) - deriv (deriv φ) 0)) := by ring
  rw [havg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [abs_add_le ((deriv φ c - deriv φ 0) / c - deriv (deriv φ) 0)
    ((deriv φ (-c) - deriv φ 0) / (-c) - deriv (deriv φ) 0)]

private lemma c11_segment_lower_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {a₀ b c : F} {r : ℝ} {K : ℝ≥0}
    (hb : b ∈ ball a₀ r) (hc : c ∈ ball a₀ r)
    (hf_diff : DifferentiableOn ℝ f (ball a₀ r))
    (hf_lip : LipschitzOnWith K (fderiv ℝ f) (ball a₀ r)) :
    f c - f b - fderiv ℝ f a₀ (c - b) ≥
      -((K : ℝ) * ((1 / 2 : ℝ) * ‖c - b‖ ^ 2 + ‖b - a₀‖ * ‖c - b‖)) := by
  have ha₀ : a₀ ∈ ball a₀ r :=
    Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hb))
  let L : F →L[ℝ] ℝ := fderiv ℝ f a₀
  let γ : ℝ → F := fun s ↦ b + s • (c - b)
  let ψ : ℝ → ℝ := fun s ↦
    f (γ s) - f b - L (s • (c - b)) +
      (K : ℝ) * ((1 / 2 : ℝ) * s ^ 2 * ‖c - b‖ ^ 2 + s * ‖b - a₀‖ * ‖c - b‖)
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ ball a₀ r := fun s hs ↦ by
    have heq : γ s = (1 - s) • b + s • c := by simp only [γ, sub_smul, one_smul, smul_sub]; abel
    rw [heq]; exact convex_ball a₀ r hb hc (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hψ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ ((fderiv ℝ f (γ s) - L) (c - b) +
        (K : ℝ) * (s * ‖c - b‖ ^ 2 + ‖b - a₀‖ * ‖c - b‖)) s := fun s hs ↦ by
    have hγ_d : HasDerivAt γ (c - b) s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (c - b)).const_add b
    have h1 : HasDerivAt (fun t ↦ f (γ t)) (fderiv ℝ f (γ s) (c - b)) s :=
      (hf_diff.differentiableAt (isOpen_ball.mem_nhds (hγ_mem s hs))).hasFDerivAt.comp_hasDerivAt
        s hγ_d
    have h2 : HasDerivAt (fun t : ℝ ↦ L (t • (c - b))) (L (c - b)) s := by
      simpa only [map_smul, smul_eq_mul] using
        ((hasDerivAt_id' s).mul_const (L (c - b))).congr_deriv (one_mul _)
    have h3 : HasDerivAt
        (fun t : ℝ ↦ (K : ℝ) * ((1 / 2 : ℝ) * t ^ 2 * ‖c - b‖ ^ 2 + t * ‖b - a₀‖ * ‖c - b‖))
        ((K : ℝ) * (s * ‖c - b‖ ^ 2 + ‖b - a₀‖ * ‖c - b‖)) s := by
      have ha := ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).mul_const (‖c - b‖ ^ 2)
      have hb' := ((hasDerivAt_id' s).mul_const (‖b - a₀‖)).mul_const ‖c - b‖
      exact ((ha.add hb').const_mul (K : ℝ)).congr_deriv (by ring)
    exact (((h1.sub_const (f b)).sub h2).add h3).congr_deriv (by simp)
  have hψ_mono : MonotoneOn ψ (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
    rw [(hψ_deriv s hs').deriv]
    have hnorm : ‖γ s - a₀‖ ≤ ‖b - a₀‖ + s * ‖c - b‖ := by
      rw [show γ s - a₀ = (b - a₀) + s • (c - b) by simp only [γ]; abel]
      calc ‖(b - a₀) + s • (c - b)‖ ≤ ‖b - a₀‖ + ‖s • (c - b)‖ := norm_add_le _ _
        _ = ‖b - a₀‖ + s * ‖c - b‖ := by rw [norm_smul, Real.norm_of_nonneg hs'.1]
    have hlip : ‖fderiv ℝ f (γ s) - L‖ ≤ (K : ℝ) * (‖b - a₀‖ + s * ‖c - b‖) := by
      have hdist := hf_lip.dist_le_mul (γ s) (hγ_mem s hs') a₀ ha₀
      rw [dist_eq_norm, dist_eq_norm] at hdist
      exact hdist.trans (mul_le_mul_of_nonneg_left hnorm K.coe_nonneg)
    have hbd : -((fderiv ℝ f (γ s) - L) (c - b)) ≤
        (K : ℝ) * (s * ‖c - b‖ ^ 2 + ‖b - a₀‖ * ‖c - b‖) := by
      calc -((fderiv ℝ f (γ s) - L) (c - b))
          ≤ |(fderiv ℝ f (γ s) - L) (c - b)| := neg_le_abs _
        _ = ‖(fderiv ℝ f (γ s) - L) (c - b)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ f (γ s) - L‖ * ‖c - b‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((K : ℝ) * (‖b - a₀‖ + s * ‖c - b‖)) * ‖c - b‖ :=
            mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = (K : ℝ) * (s * ‖c - b‖ ^ 2 + ‖b - a₀‖ * ‖c - b‖) := by ring
    linarith
  have hle : ψ 0 ≤ ψ 1 := hψ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h0 : ψ 0 = 0 := by simp [ψ, γ]
  have h1 : ψ 1 = f c - f b - L (c - b) +
      (K : ℝ) * ((1 / 2 : ℝ) * ‖c - b‖ ^ 2 + ‖b - a₀‖ * ‖c - b‖) := by
    have hγ1 : γ 1 = c := by simp [γ]
    simp [ψ, hγ1]
  linarith

private lemma deriv_deriv_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] ℝ) {y : ℝ → F} (hy : ContDiffAt ℝ 2 y 0) :
    deriv (deriv fun t : ℝ ↦ L (y t)) 0 = L (deriv (deriv y) 0) := by
  have hd_ev : (deriv fun t : ℝ ↦ L (y t)) =ᶠ[𝓝 0] fun t ↦ L (deriv y t) :=
    ((hy.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt two_ne_zero).mono fun t ht ↦
      (L.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
  have hy'0 := (differentiableAt_deriv_of_contDiffAt hy).hasDerivAt
  exact ((L.hasFDerivAt.comp_hasDerivAt 0 hy'0).congr_of_eventuallyEq hd_ev).deriv

private lemma tendsto_norm_diff_div_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {y : ℝ → F} (hy : DifferentiableAt ℝ y 0) :
    Tendsto (fun h : ℝ ↦ ‖y h - y 0‖ / h) (𝓝[>] 0) (𝓝 ‖deriv y 0‖) := by
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (y h - y 0)) (𝓝[≠] 0) (𝓝 (deriv y 0)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hy.hasDerivAt
    rwa [show slope y 0 = fun h ↦ h⁻¹ • (y h - y 0) from
      funext fun h ↦ by simp [slope_def_module]] at hs
  have hsub : (Set.Ioi (0 : ℝ)) ⊆ {0}ᶜ := fun _ (hh : 0 < _) ↦ hh.ne'
  refine (hslope.norm.mono_left (nhdsWithin_mono 0 hsub)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), inv_mul_eq_div]

private lemma tendsto_norm_diff_div_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {y : ℝ → F} (hy : DifferentiableAt ℝ y 0) :
    Tendsto (fun h : ℝ ↦ ‖y (-h) - y 0‖ / h) (𝓝[>] 0) (𝓝 ‖deriv y 0‖) := by
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (y t - y 0)) (𝓝[≠] 0) (𝓝 (deriv y 0)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hy.hasDerivAt
    rwa [show slope y 0 = fun t ↦ t⁻¹ • (y t - y 0) from
      funext fun t ↦ by simp [slope_def_module]] at hs
  have hneg : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_neg_zero_right
      (by filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); exact neg_ne_zero.mpr hh.ne')
  refine (hslope.comp hneg).norm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [Function.comp_apply, norm_smul, inv_neg, norm_neg,
    Real.norm_of_nonneg (inv_nonneg.mpr hh.le), inv_mul_eq_div]

/-- **Second-derivative lower bound for a $C^{1,1}$ composition**: if $f : F \to \mathbb{R}$ is
differentiable on $B_r(y(0))$ with $K$-Lipschitz Fréchet derivative, $y : \mathbb{R} \to F$ and
$g : \mathbb{R} \to \mathbb{R}$ are $C^2$ at $0$, and $g = f \circ y$ near $0$, then
$g''(0) \ge D f(y(0))(y''(0)) - K \|y'(0)\|^2$. -/
theorem second_deriv_comp_ge_of_lipschitz_fderiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {y : ℝ → F} {g : ℝ → ℝ} {r : ℝ} {K : ℝ≥0}
    (hr : 0 < r)
    (hf_diff : DifferentiableOn ℝ f (ball (y 0) r))
    (hf_lip : LipschitzOnWith K (fderiv ℝ f) (ball (y 0) r))
    (hy : ContDiffAt ℝ 2 y 0) (hg : ContDiffAt ℝ 2 g 0)
    (hfg : g =ᶠ[𝓝 0] f ∘ y) :
    deriv (deriv g) 0 ≥ fderiv ℝ f (y 0) (deriv (deriv y) 0) - (K : ℝ) * ‖deriv y 0‖ ^ 2 := by
  let L : F →L[ℝ] ℝ := fderiv ℝ f (y 0)
  have hy_ball : ∀ᶠ t in 𝓝 (0 : ℝ), y t ∈ ball (y 0) r :=
    hy.continuousAt.eventually (isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hg0 : g 0 = f (y 0) := hfg.eq_of_nhds
  have hle_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (L (y h) - 2 * L (y 0) + L (y (-h))) / h ^ 2 -
        ((K : ℝ) / 2) * ((‖y h - y 0‖ / h) ^ 2 + (‖y (-h) - y 0‖ / h) ^ 2) ≤
      (g h - 2 * g 0 + g (-h)) / h ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, hy_ball.filter_mono nhdsWithin_le_nhds,
      tendsto_neg_zero_right.eventually hy_ball, hfg.filter_mono nhdsWithin_le_nhds,
      tendsto_neg_zero_right.eventually hfg] with h (hh : 0 < h) hball_p hball_m hgp hgm
    have h0_mem : y 0 ∈ ball (y 0) r := Metric.mem_ball_self hr
    have hp := c11_segment_lower_bound h0_mem hball_p hf_diff hf_lip
    have hm := c11_segment_lower_bound h0_mem hball_m hf_diff hf_lip
    simp only [sub_self, norm_zero, zero_mul, add_zero] at hp hm
    have hlin : L (y h - y 0) + L (y (-h) - y 0) = L (y h) - 2 * L (y 0) + L (y (-h)) := by
      simp only [map_sub]; ring
    have hcomb : (L (y h) - 2 * L (y 0) + L (y (-h))) -
        ((K : ℝ) / 2) * (‖y h - y 0‖ ^ 2 + ‖y (-h) - y 0‖ ^ 2) ≤ g h - 2 * g 0 + g (-h) := by
      rw [hgp, hgm, hg0]; dsimp only [Function.comp_apply, L] at *; linarith
    have hh2 : 0 < h ^ 2 := pow_pos hh 2
    have hdiv := div_le_div_of_nonneg_right hcomb hh2.le
    have hrew : ((L (y h) - 2 * L (y 0) + L (y (-h))) -
        ((K : ℝ) / 2) * (‖y h - y 0‖ ^ 2 + ‖y (-h) - y 0‖ ^ 2)) / h ^ 2 =
        (L (y h) - 2 * L (y 0) + L (y (-h))) / h ^ 2 -
          ((K : ℝ) / 2) * ((‖y h - y 0‖ / h) ^ 2 + (‖y (-h) - y 0‖ / h) ^ 2) := by
      field_simp [hh2.ne']
    linarith
  have hLy_c2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ L (y t)) 0 := L.contDiff.contDiffAt.comp 0 hy
  have htend_L : Tendsto (fun h : ℝ ↦ (L (y h) - 2 * L (y 0) + L (y (-h))) / h ^ 2) (𝓝[>] 0)
      (𝓝 (L (deriv (deriv y) 0))) := by
    simpa only [deriv_deriv_clm_comp L hy] using tendsto_symm_second_diff hLy_c2
  have htend_p := (tendsto_norm_diff_div_right (hy.differentiableAt two_ne_zero)).pow 2
  have htend_m := (tendsto_norm_diff_div_left (hy.differentiableAt two_ne_zero)).pow 2
  have htend_rhs : Tendsto (fun h : ℝ ↦
      (L (y h) - 2 * L (y 0) + L (y (-h))) / h ^ 2 -
        ((K : ℝ) / 2) * ((‖y h - y 0‖ / h) ^ 2 + (‖y (-h) - y 0‖ / h) ^ 2)) (𝓝[>] 0)
      (𝓝 (L (deriv (deriv y) 0) - (K : ℝ) * ‖deriv y 0‖ ^ 2)) := by
    convert htend_L.sub ((htend_p.add htend_m).const_mul ((K : ℝ) / 2)) using 2; ring
  exact le_of_tendsto_of_tendsto htend_rhs (tendsto_symm_second_diff hg) hle_ev

private lemma convex_subgradient_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → ℝ} (hconv : ConvexOn ℝ univ Φ) {p₀ : E} (hdiff : DifferentiableAt ℝ Φ p₀) (q : E) :
    Φ p₀ + fderiv ℝ Φ p₀ (q - p₀) ≤ Φ q := by
  have hline : HasDerivAt (fun t : ℝ ↦ p₀ + t • (q - p₀)) (q - p₀) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (q - p₀)).const_add p₀
  have hcomp : HasDerivAt (fun t : ℝ ↦ Φ (p₀ + t • (q - p₀))) (fderiv ℝ Φ p₀ (q - p₀)) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (x := 0) hline (by simp)
  have hslope : Tendsto (fun t : ℝ ↦ (Φ (p₀ + t • (q - p₀)) - Φ p₀) / t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ Φ p₀ (q - p₀))) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hcomp
    rw [show slope (fun t : ℝ ↦ Φ (p₀ + t • (q - p₀))) 0 =
        fun t ↦ (Φ (p₀ + t • (q - p₀)) - Φ p₀) / t from
      funext fun t ↦ by simp [slope_def_field]] at hs
    exact hs.mono_left (nhdsWithin_mono 0 (fun _ (ht : 0 < _) ↦ ht.ne' : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ))
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), (Φ (p₀ + t • (q - p₀)) - Φ p₀) / t ≤ Φ q - Φ p₀ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : p₀ + t • (q - p₀) = (1 - t) • p₀ + t • q := by
      simp only [sub_smul, one_smul, smul_sub]; abel
    have hcv := hconv.2 (mem_univ p₀) (mem_univ q) (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    simp only [smul_eq_mul] at hcv
    rw [hcomb, div_le_iff₀ ht.1]; linarith
  linarith [le_of_tendsto hslope hle]

private lemma rpow_convex_barrier_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {p : ℝ → E} {Lp : E →L[ℝ] ℝ} {k : ℝ}
    (hk : 1 ≤ k) (hφ0 : 0 < φ (p 0)) (hφ_fd : HasFDerivAt φ Lp (p 0))
    (hconv : ConvexOn ℝ univ (fun q ↦ φ q ^ (1 / k))) (hp : ContDiffAt ℝ 2 p 0) :
    let c₀ : ℝ := φ (p 0)
    let ψ : ℝ → ℝ := fun t ↦ c₀ * (1 + Lp (p t - p 0) / (k * c₀)) ^ k
    ψ 0 = c₀ ∧ ContDiffAt ℝ 2 ψ 0 ∧
      deriv (deriv ψ) 0 = Lp (deriv (deriv p) 0) + ((k - 1) / (k * c₀)) * (Lp (deriv p 0)) ^ 2 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ψ t ≤ φ (p t) := by
  intro c₀ ψ
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hc₀_pos : 0 < c₀ := hφ0
  let w : ℝ → ℝ := fun t ↦ 1 + Lp (p t - p 0) / (k * c₀)
  have hw0 : w 0 = 1 := by simp [w]
  have hψ0 : ψ 0 = c₀ := by simp [ψ]
  have hw_c2 : ContDiffAt ℝ 2 w 0 :=
    contDiffAt_const.add ((Lp.contDiff.contDiffAt.comp 0 (hp.sub contDiffAt_const)).div_const _)
  have hψ_c2 : ContDiffAt ℝ 2 ψ 0 :=
    contDiffAt_const.mul (hw_c2.rpow_const_of_ne (by rw [hw0]; exact one_ne_zero))
  have hw_d0 : deriv w 0 = Lp (deriv p 0) / (k * c₀) := by
    have hp0 : HasDerivAt (fun t ↦ p t - p 0) (deriv p 0) 0 :=
      (hp.differentiableAt two_ne_zero).hasDerivAt.sub_const (p 0)
    exact (((Lp.hasFDerivAt.comp_hasDerivAt 0 hp0).div_const (k * c₀)).const_add 1).deriv
  have hw_d2 : deriv (deriv w) 0 = Lp (deriv (deriv p) 0) / (k * c₀) := by
    have hev : w = fun t ↦ (1 - Lp (p 0) / (k * c₀)) + (1 / (k * c₀)) * Lp (p t) :=
      funext fun t ↦ by simp only [w, map_sub]; ring
    have hLp_c2 : ContDiffAt ℝ 2 (fun s ↦ Lp (p s)) 0 := Lp.contDiff.contDiffAt.comp 0 hp
    have h1 : deriv w =ᶠ[𝓝 0] fun t ↦ (1 / (k * c₀)) * deriv (fun s ↦ Lp (p s)) t := by
      filter_upwards [(hLp_c2.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero]
        with t ht
      rw [hev]; exact ((ht.hasDerivAt.const_mul (1 / (k * c₀))).const_add _).deriv
    have h2 : HasDerivAt (deriv (fun s ↦ Lp (p s))) (Lp (deriv (deriv p) 0)) 0 := by
      have hd := (differentiableAt_deriv_of_contDiffAt hLp_c2).hasDerivAt
      rwa [deriv_deriv_clm_comp Lp hp] at hd
    simpa [div_eq_inv_mul, mul_comm] using
      ((h2.const_mul (1 / (k * c₀))).congr_of_eventuallyEq h1).deriv
  have hψ_d2 : deriv (deriv ψ) 0 =
      Lp (deriv (deriv p) 0) + ((k - 1) / (k * c₀)) * (Lp (deriv p 0)) ^ 2 := by
    have hw_pos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < w t :=
      hw_c2.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [hw0]; exact zero_lt_one))
    have hψ_d1_ev : deriv ψ =ᶠ[𝓝 0] fun t ↦ (c₀ * k) * (w t ^ (k - 1) * deriv w t) := by
      filter_upwards [hw_pos_ev, (hw_c2.eventually (by simp)).mono fun _ h ↦
        h.differentiableAt two_ne_zero] with t hwt hdt
      have hrp := (Real.hasDerivAt_rpow_const (p := k) (Or.inl hwt.ne')).comp t hdt.hasDerivAt
      exact ((hrp.const_mul c₀).congr_deriv (by ring)).deriv
    have hpow_d0 : HasDerivAt (fun t ↦ w t ^ (k - 1)) ((k - 1) * deriv w 0) 0 := by
      have hrp : HasDerivAt (fun s : ℝ ↦ s ^ (k - 1)) ((k - 1) * (1 : ℝ) ^ (k - 1 - 1)) (w 0) := by
        rw [hw0]; exact Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
      exact (hrp.comp 0 (hw_c2.differentiableAt two_ne_zero).hasDerivAt).congr_deriv
        (by rw [Real.one_rpow, mul_one])
    have hw'_d0 : HasDerivAt (deriv w) (deriv (deriv w) 0) 0 :=
      (differentiableAt_deriv_of_contDiffAt hw_c2).hasDerivAt
    rw [(((hpow_d0.mul hw'_d0).const_mul (c₀ * k)).congr_of_eventuallyEq hψ_d1_ev).deriv,
      hw0, Real.one_rpow, one_mul, hw_d0, hw_d2]
    field_simp [hk_pos.ne', hc₀_pos.ne']; ring
  have hΦ_fd : HasFDerivAt (fun q ↦ φ q ^ (1 / k)) (((1 / k) * c₀ ^ (1 / k - 1)) • Lp) (p 0) :=
    (Real.hasDerivAt_rpow_const (p := 1 / k) (Or.inl hc₀_pos.ne')).comp_hasFDerivAt (p 0) hφ_fd
  have hψ_le : ∀ᶠ t in 𝓝 (0 : ℝ), ψ t ≤ φ (p t) := by
    have hw_pos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < w t :=
      hw_c2.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [hw0]; exact zero_lt_one))
    have hφ_pos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < φ (p t) :=
      (hφ_fd.continuousAt.comp hp.continuousAt).eventually (isOpen_Ioi.mem_nhds hc₀_pos)
    filter_upwards [hw_pos_ev, hφ_pos_ev] with t hwt hft
    have hsub := convex_subgradient_le hconv hΦ_fd.differentiableAt (p t)
    rw [hΦ_fd.fderiv] at hsub
    have hlin_id : c₀ ^ (1 / k) + (((1 / k) * c₀ ^ (1 / k - 1)) • Lp) (p t - p 0) =
        c₀ ^ (1 / k) * w t := by
      simp only [smul_apply, smul_eq_mul, w]
      rw [Real.rpow_sub_one hc₀_pos.ne' (1 / k)]
      field_simp [hk_pos.ne', hc₀_pos.ne']
    have hsub' : c₀ ^ (1 / k) * w t ≤ φ (p t) ^ (1 / k) := by
      change c₀ ^ (1 / k) + (((1 / k) * c₀ ^ (1 / k - 1)) • Lp) (p t - p 0) ≤ φ (p t) ^ (1 / k)
        at hsub
      rwa [hlin_id] at hsub
    have hpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_pos_of_pos hc₀_pos _).le hwt.le)
      hsub' hk_pos.le
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hc₀_pos _).le hwt.le,
      ← Real.rpow_mul hc₀_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one,
      ← Real.rpow_mul hft.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one] at hpow
    exact hpow
  exact ⟨hψ0, hψ_c2, hψ_d2, hψ_le⟩

private lemma max_sq_add_two_mul_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (max a b) ^ 2 + 2 * c * max a b ≤ 2 * (a ^ 2 + b ^ 2 + (a + b) * c) := by
  have hm : max a b ≤ a + b := max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)
  have hm2 : (max a b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [sq_nonneg a]
    · rw [max_eq_left h]; linarith [sq_nonneg b]
  nlinarith [sq_nonneg a, sq_nonneg b]

private lemma rpow_convex_symm_diff_ev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ × E → ℝ} {x p : ℝ → E} {z g ψ : ℝ → ℝ} {r : ℝ} {K : ℝ≥0}
    (Lxz : (E × ℝ) →L[ℝ] ℝ) (hLxz : ∀ u : E × ℝ, Lxz u = fderiv ℝ f (x 0, z 0, p 0) (u.1, u.2, 0))
    (hr : 0 < r) (hf_diff : DifferentiableOn ℝ f (ball (x 0, z 0, p 0) r))
    (hf_lip : LipschitzOnWith K (fderiv ℝ f) (ball (x 0, z 0, p 0) r))
    (hx : ContinuousAt x 0) (hz : ContinuousAt z 0) (hp : ContinuousAt p 0)
    (hfg : g =ᶠ[𝓝 0] fun t ↦ f (x t, z t, p t)) (hψ0 : ψ 0 = f (x 0, z 0, p 0))
    (hψ_le : ∀ᶠ t in 𝓝 (0 : ℝ), ψ t ≤ f (x 0, z 0, p t)) :
    let xz : ℝ → E × ℝ := fun t ↦ (x t, z t)
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (ψ h - 2 * ψ 0 + ψ (-h)) / h ^ 2 +
      (Lxz (xz h) - 2 * Lxz (xz 0) + Lxz (xz (-h))) / h ^ 2 -
      (K : ℝ) * (((1 / 2 : ℝ) * (‖xz h - xz 0‖ / h) ^ 2 +
          (‖p h - p 0‖ / h) * (‖xz h - xz 0‖ / h)) +
        ((1 / 2 : ℝ) * (‖xz (-h) - xz 0‖ / h) ^ 2 +
          (‖p (-h) - p 0‖ / h) * (‖xz (-h) - xz 0‖ / h))) ≤
      (g h - 2 * g 0 + g (-h)) / h ^ 2 := by
  intro xz
  let a₀ : E × ℝ × E := (x 0, z 0, p 0)
  have ha₀_mem : a₀ ∈ ball a₀ r := Metric.mem_ball_self hr
  have hball_a : ∀ᶠ t in 𝓝 (0 : ℝ), (x t, z t, p t) ∈ ball a₀ r :=
    (hx.prodMk (hz.prodMk hp)).eventually (isOpen_ball.mem_nhds ha₀_mem)
  have hball_b : ∀ᶠ t in 𝓝 (0 : ℝ), (x 0, z 0, p t) ∈ ball a₀ r :=
    (continuousAt_const.prodMk (continuousAt_const.prodMk hp)).eventually
      (isOpen_ball.mem_nhds ha₀_mem)
  have hg0 : g 0 = f a₀ := hfg.eq_of_nhds
  filter_upwards [self_mem_nhdsWithin,
    hfg.filter_mono nhdsWithin_le_nhds, tendsto_neg_zero_right.eventually hfg,
    hψ_le.filter_mono nhdsWithin_le_nhds, tendsto_neg_zero_right.eventually hψ_le,
    hball_a.filter_mono nhdsWithin_le_nhds, tendsto_neg_zero_right.eventually hball_a,
    hball_b.filter_mono nhdsWithin_le_nhds, tendsto_neg_zero_right.eventually hball_b]
    with h (hh : 0 < h) hgp hgm hψp hψm hap ham hbp hbm
  have hseg_p := c11_segment_lower_bound hbp hap hf_diff hf_lip
  have hseg_m := c11_segment_lower_bound hbm ham hf_diff hf_lip
  have hdiff_norm : ∀ t : ℝ, ‖(x t, z t, p t) - (x 0, z 0, p t)‖ = ‖xz t - xz 0‖ := fun t ↦ by
    rw [show (x t, z t, p t) - (x 0, z 0, p t) = (x t - x 0, z t - z 0, (0 : E)) by ext <;> simp,
      Prod.norm_def, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Prod.norm_def]; rfl
  have hbase_norm : ∀ t : ℝ, ‖(x 0, z 0, p t) - a₀‖ = ‖p t - p 0‖ := fun t ↦ by
    rw [show (x 0, z 0, p t) - a₀ = ((0 : E), (0 : ℝ), p t - p 0) by ext <;> simp [a₀],
      Prod.norm_def, Prod.norm_def, norm_zero, norm_zero,
      max_eq_right (norm_nonneg _), max_eq_right (norm_nonneg _)]
  have hL_diff : ∀ t : ℝ,
      fderiv ℝ f a₀ ((x t, z t, p t) - (x 0, z 0, p t)) = Lxz (xz t) - Lxz (xz 0) := fun t ↦ by
    rw [show (x t, z t, p t) - (x 0, z 0, p t) = (x t - x 0, z t - z 0, (0 : E)) by ext <;> simp,
      ← map_sub, hLxz]; rfl
  rw [hdiff_norm h, hbase_norm h, hL_diff h] at hseg_p
  rw [hdiff_norm (-h), hbase_norm (-h), hL_diff (-h)] at hseg_m
  have hcomb : (ψ h - 2 * ψ 0 + ψ (-h)) + (Lxz (xz h) - 2 * Lxz (xz 0) + Lxz (xz (-h))) -
      (K : ℝ) * (((1 / 2 : ℝ) * ‖xz h - xz 0‖ ^ 2 + ‖p h - p 0‖ * ‖xz h - xz 0‖) +
        ((1 / 2 : ℝ) * ‖xz (-h) - xz 0‖ ^ 2 + ‖p (-h) - p 0‖ * ‖xz (-h) - xz 0‖)) ≤
      g h - 2 * g 0 + g (-h) := by rw [hgp, hgm, hg0, hψ0]; linarith
  have hh2 : 0 < h ^ 2 := pow_pos hh 2
  have hdiv := div_le_div_of_nonneg_right hcomb hh2.le
  have hrew : ((ψ h - 2 * ψ 0 + ψ (-h)) + (Lxz (xz h) - 2 * Lxz (xz 0) + Lxz (xz (-h))) -
      (K : ℝ) * (((1 / 2 : ℝ) * ‖xz h - xz 0‖ ^ 2 + ‖p h - p 0‖ * ‖xz h - xz 0‖) +
        ((1 / 2 : ℝ) * ‖xz (-h) - xz 0‖ ^ 2 + ‖p (-h) - p 0‖ * ‖xz (-h) - xz 0‖))) / h ^ 2 =
      (ψ h - 2 * ψ 0 + ψ (-h)) / h ^ 2 +
      (Lxz (xz h) - 2 * Lxz (xz 0) + Lxz (xz (-h))) / h ^ 2 -
      (K : ℝ) * (((1 / 2 : ℝ) * (‖xz h - xz 0‖ / h) ^ 2 +
          (‖p h - p 0‖ / h) * (‖xz h - xz 0‖ / h)) +
        ((1 / 2 : ℝ) * (‖xz (-h) - xz 0‖ / h) ^ 2 +
          (‖p (-h) - p 0‖ / h) * (‖xz (-h) - xz 0‖ / h))) := by field_simp [hh2.ne']
  linarith

/-- **Second-derivative lower bound for a $C^{1,1}$ composition whose $1/k$-th power is convex in
the gradient argument**: for $f : E \times \mathbb{R} \times E \to \mathbb{R}$ positive at
$a_0 = (x(0), z(0), p(0))$, differentiable on $B_r(a_0)$ with $K$-Lipschitz Fréchet derivative,
$1 \le k$, $q \mapsto f(x(0), z(0), q)^{1/k}$ convex on $E$, and $C^2$ curves
$x, p : \mathbb{R} \to E$, $z, g : \mathbb{R} \to \mathbb{R}$ with $g(t) = f(x(t), z(t), p(t))$
near $0$,
$$g''(0) \ge D_p f(a_0)(p''(0)) + \frac{k - 1}{k\,f(a_0)}\bigl(D_p f(a_0)(p'(0))\bigr)^2
  - 2 K\bigl(\|x'(0)\|^2 + \|z'(0)\|^2 + (\|x'(0)\| + \|z'(0)\|)\|p'(0)\|\bigr)
  - \|Df(a_0)\|\bigl(\|x''(0)\| + \|z''(0)\|\bigr).$$ -/
theorem second_deriv_comp_ge_of_rpow_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ × E → ℝ} {x p : ℝ → E} {z g : ℝ → ℝ} {r k : ℝ} {K : ℝ≥0}
    (hr : 0 < r) (hk : 1 ≤ k)
    (hf_pos : 0 < f (x 0, z 0, p 0))
    (hf_diff : DifferentiableOn ℝ f (ball (x 0, z 0, p 0) r))
    (hf_lip : LipschitzOnWith K (fderiv ℝ f) (ball (x 0, z 0, p 0) r))
    (hconv : ConvexOn ℝ univ (fun q ↦ f (x 0, z 0, q) ^ (1 / k)))
    (hx : ContDiffAt ℝ 2 x 0) (hz : ContDiffAt ℝ 2 z 0)
    (hp : ContDiffAt ℝ 2 p 0) (hg : ContDiffAt ℝ 2 g 0)
    (hfg : g =ᶠ[𝓝 0] fun t ↦ f (x t, z t, p t)) :
    deriv (deriv g) 0 ≥
      fderiv ℝ f (x 0, z 0, p 0) (0, 0, deriv (deriv p) 0) +
      ((k - 1) / (k * f (x 0, z 0, p 0))) *
        (fderiv ℝ f (x 0, z 0, p 0) (0, 0, deriv p 0)) ^ 2 -
      (2 * (K : ℝ) * (‖deriv x 0‖ ^ 2 + ‖deriv z 0‖ ^ 2 +
        (‖deriv x 0‖ + ‖deriv z 0‖) * ‖deriv p 0‖) +
      ‖fderiv ℝ f (x 0, z 0, p 0)‖ * (‖deriv (deriv x) 0‖ + ‖deriv (deriv z) 0‖)) := by
  let a₀ : E × ℝ × E := (x 0, z 0, p 0)
  let L : (E × ℝ × E) →L[ℝ] ℝ := fderiv ℝ f a₀
  let c₀ : ℝ := f a₀
  let Lp : E →L[ℝ] ℝ :=
    L.comp ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)))
  let Lxz : (E × ℝ) →L[ℝ] ℝ := L.comp ((ContinuousLinearMap.fst ℝ E ℝ).prod
    ((ContinuousLinearMap.snd ℝ E ℝ).prod (0 : (E × ℝ) →L[ℝ] E)))
  have hφ_fd : HasFDerivAt (fun q : E ↦ f (x 0, z 0, q)) Lp (p 0) :=
    (hf_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).hasFDerivAt.comp
      (p 0) ((hasFDerivAt_const (x 0) (p 0)).prodMk
        ((hasFDerivAt_const (z 0) (p 0)).prodMk (hasFDerivAt_id (p 0))))
  let ψ : ℝ → ℝ := fun t ↦ c₀ * (1 + Lp (p t - p 0) / (k * c₀)) ^ k
  obtain ⟨hψ0, hψ_c2, hψ_d2, hψ_le_f_ev⟩ := rpow_convex_barrier_aux hk hf_pos hφ_fd hconv hp
  change ψ 0 = c₀ at hψ0
  change ContDiffAt ℝ 2 ψ 0 at hψ_c2
  change deriv (deriv ψ) 0 = Lp (deriv (deriv p) 0) + ((k - 1) / (k * c₀)) * (Lp (deriv p 0)) ^ 2
    at hψ_d2
  change ∀ᶠ t in 𝓝 (0 : ℝ), ψ t ≤ f (x 0, z 0, p t) at hψ_le_f_ev
  let xz : ℝ → E × ℝ := fun t ↦ (x t, z t)
  have hxz_c2 : ContDiffAt ℝ 2 xz 0 := hx.prodMk hz
  have hle_ev := rpow_convex_symm_diff_ev Lxz (fun _ ↦ rfl) hr hf_diff hf_lip
    hx.continuousAt hz.continuousAt hp.continuousAt hfg hψ0 hψ_le_f_ev
  have hxz_d1 : deriv xz 0 = (deriv x 0, deriv z 0) :=
    deriv_prodMk (hx.differentiableAt two_ne_zero) (hz.differentiableAt two_ne_zero)
  have hxz_d2 : deriv (deriv xz) 0 = (deriv (deriv x) 0, deriv (deriv z) 0) := by
    have hev : deriv xz =ᶠ[𝓝 0] fun t ↦ (deriv x t, deriv z t) := by
      filter_upwards [(hx.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero,
        (hz.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero] with t hxt hzt
      exact deriv_prodMk hxt hzt
    rw [hev.deriv_eq]
    exact deriv_prodMk (differentiableAt_deriv_of_contDiffAt hx)
      (differentiableAt_deriv_of_contDiffAt hz)
  have hLxz_c2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ Lxz (xz t)) 0 := Lxz.contDiff.contDiffAt.comp 0 hxz_c2
  have htend_Lxz : Tendsto (fun h : ℝ ↦ (Lxz (xz h) - 2 * Lxz (xz 0) + Lxz (xz (-h))) / h ^ 2)
      (𝓝[>] 0) (𝓝 (Lxz (deriv (deriv x) 0, deriv (deriv z) 0))) := by
    simpa only [deriv_deriv_clm_comp Lxz hxz_c2, hxz_d2] using tendsto_symm_second_diff hLxz_c2
  have hxz_r := tendsto_norm_diff_div_right (hxz_c2.differentiableAt two_ne_zero)
  have hxz_l := tendsto_norm_diff_div_left (hxz_c2.differentiableAt two_ne_zero)
  have hp_r := tendsto_norm_diff_div_right (hp.differentiableAt two_ne_zero)
  have hp_l := tendsto_norm_diff_div_left (hp.differentiableAt two_ne_zero)
  have htend_err : Tendsto (fun h : ℝ ↦
      (K : ℝ) * (((1 / 2 : ℝ) * (‖xz h - xz 0‖ / h) ^ 2 +
          (‖p h - p 0‖ / h) * (‖xz h - xz 0‖ / h)) +
        ((1 / 2 : ℝ) * (‖xz (-h) - xz 0‖ / h) ^ 2 +
          (‖p (-h) - p 0‖ / h) * (‖xz (-h) - xz 0‖ / h)))) (𝓝[>] 0)
      (𝓝 ((K : ℝ) * (‖deriv xz 0‖ ^ 2 + 2 * ‖deriv p 0‖ * ‖deriv xz 0‖))) := by
    convert ((((hxz_r.pow 2).const_mul (1 / 2 : ℝ)).add (hp_r.mul hxz_r)).add
      (((hxz_l.pow 2).const_mul (1 / 2 : ℝ)).add (hp_l.mul hxz_l))).const_mul (K : ℝ)
      using 2; ring
  have hlim : L (0, 0, deriv (deriv p) 0) +
      ((k - 1) / (k * c₀)) * (L (0, 0, deriv p 0)) ^ 2 +
      L (deriv (deriv x) 0, deriv (deriv z) 0, 0) -
      (K : ℝ) * (‖deriv xz 0‖ ^ 2 + 2 * ‖deriv p 0‖ * ‖deriv xz 0‖) ≤ deriv (deriv g) 0 := by
    have h := le_of_tendsto_of_tendsto
      (((tendsto_symm_second_diff hψ_c2).add htend_Lxz).sub htend_err)
      (tendsto_symm_second_diff hg) hle_ev
    rw [hψ_d2] at h; exact h
  have hLxz_bd : -(‖L‖ * (‖deriv (deriv x) 0‖ + ‖deriv (deriv z) 0‖)) ≤
      L (deriv (deriv x) 0, deriv (deriv z) 0, 0) := by
    have h1 : |L (deriv (deriv x) 0, deriv (deriv z) 0, 0)| ≤
        ‖L‖ * ‖(deriv (deriv x) 0, deriv (deriv z) 0, (0 : E))‖ := by
      simpa [Real.norm_eq_abs] using L.le_opNorm (deriv (deriv x) 0, deriv (deriv z) 0, (0 : E))
    have h2 : ‖(deriv (deriv x) 0, deriv (deriv z) 0, (0 : E))‖ ≤
        ‖deriv (deriv x) 0‖ + ‖deriv (deriv z) 0‖ := by
      rw [Prod.norm_def, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    linarith [neg_le_abs (L (deriv (deriv x) 0, deriv (deriv z) 0, 0)),
      h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg L))]
  have hK_bd : (K : ℝ) * (‖deriv xz 0‖ ^ 2 + 2 * ‖deriv p 0‖ * ‖deriv xz 0‖) ≤
      2 * (K : ℝ) * (‖deriv x 0‖ ^ 2 + ‖deriv z 0‖ ^ 2 +
        (‖deriv x 0‖ + ‖deriv z 0‖) * ‖deriv p 0‖) := by
    rw [hxz_d1, Prod.norm_def]
    linarith [mul_le_mul_of_nonneg_left
      (max_sq_add_two_mul_le (norm_nonneg (deriv x 0)) (norm_nonneg (deriv z 0))
        (norm_nonneg (deriv p 0))) K.coe_nonneg]
  dsimp only [L, c₀, a₀] at hlim hLxz_bd
  linarith

end C11SecondDifferenceBounds

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/- Non-degenerate intended-domain witness for `bcd_first_and_second_deriv`:
on $\Omega = B_{1/4}(0) \subseteq \mathbb{R}^2$, the smooth function
$u(x_0, x_1) = x_0^2 + \frac{1}{2} x_1^2 + x_0^2 x_1$ has
$D^2 u(0) = \mathrm{diag}(2, 1)$ (maximal eigenvalue multiplicity $\mu = 1 < 2$), is touched from
above by $\psi(x_0, x_1) = 2 + 2 x_1 + 8 x_0^2$, and exhibits a strictly positive off-diagonal
third-derivative contribution $2 (\partial_0 u_{01}(0))^2 / (\lambda_0 - \lambda_1) = 8 > 0$. -/
example :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 + x 0 ^ 2 * x 1
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 + 2 * x 1 + 8 * x 0 ^ 2
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 (1 / 4)
    ContDiffOn ℝ 4 u Ω ∧ ContDiffOn ℝ 2 ψ Ω ∧
      euclidHessian u 0 = Matrix.diagonal ![2, 1] ∧
      ψ 0 = (![2, 1] : Fin 2 → ℝ) 0 ∧
      (∀ x ∈ Ω, ∀ v : Fin 2 → ℝ, (∑ j : Fin 2, v j ^ 2 = 1) →
        v ⬝ᵥ (euclidHessian u x *ᵥ v) ≤ ψ x) ∧
      partialDeriv (fun y ↦ euclidHessian u y 0 1) 0 0 = 2 ∧
      partialDeriv (partialDeriv ψ 0) 0 0 ≥
        partialDeriv (fun y ↦ partialDeriv (fun z ↦ euclidHessian u z 0 0) 0 y) 0 0 +
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ 1 ≤ j.val),
            (partialDeriv (fun y ↦ euclidHessian u y 0 j) 0 0) ^ 2 /
              ((![2, 1] : Fin 2 → ℝ) 0 - (![2, 1] : Fin 2 → ℝ) j) := by
  intro u ψ Ω
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  have hp0 : ContDiff ℝ 4 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ 4 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hu_cd : ContDiff ℝ 4 u :=
    ((hp0.pow 2).add (contDiff_const.mul (hp1.pow 2))).add ((hp0.pow 2).mul hp1)
  have hu_c4 : ContDiffOn ℝ 4 u Ω := hu_cd.contDiffOn
  have hψ_c2 : ContDiffOn ℝ 2 ψ Ω :=
    ((contDiff_const.add (contDiff_const.mul (hp1.of_le (by norm_num)))).add
      (contDiff_const.mul ((hp0.of_le (by norm_num)).pow 2))).contDiffOn
  have hpd : ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2))
      (d : ℝ), DifferentiableAt ℝ f x →
      HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) d 0 →
      partialDeriv f i x = d := fun _ i _ _ hd hl ↦ (hasDerivAt_line_comp hd i).unique hl
  have hdu0 : ∀ x : EuclideanSpace ℝ (Fin 2),
      partialDeriv u 0 x = 2 * x 0 + 2 * x 0 * x 1 := fun x ↦
    hpd u 0 x _ (hu_cd.differentiable (by norm_num) x) (by
      rw [show (fun t : ℝ ↦ u (x + t • e0)) =
          fun t ↦ (x 0 + t) ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 + (x 0 + t) ^ 2 * x 1 from
        funext fun t ↦ by simp [u, e0]]
      have hsq := (((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).pow 2).congr_deriv
        (by ring : 2 * (x 0 + 0) ^ (2 - 1) * 1 = 2 * x 0)
      exact ((hsq.add_const _).add (hsq.mul_const (x 1))).congr_deriv (by ring))
  have hdu1 : ∀ x : EuclideanSpace ℝ (Fin 2), partialDeriv u 1 x = x 1 + x 0 ^ 2 := fun x ↦
    hpd u 1 x _ (hu_cd.differentiable (by norm_num) x) (by
      rw [show (fun t : ℝ ↦ u (x + t • e1)) =
          fun t ↦ x 0 ^ 2 + (1 / 2 : ℝ) * (x 1 + t) ^ 2 + x 0 ^ 2 * (x 1 + t) from
        funext fun t ↦ by simp [u, e1]]
      have hl : HasDerivAt (fun t : ℝ ↦ x 1 + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add (x 1)
      exact ((((hl.pow 2).const_mul (1 / 2 : ℝ)).const_add _).add
        (hl.const_mul (x 0 ^ 2))).congr_deriv (by ring))
  have hH00 : ∀ x : EuclideanSpace ℝ (Fin 2), euclidHessian u x 0 0 = 2 + 2 * x 1 := fun x ↦ by
    rw [hessianMatrix_apply_eq_partialDeriv,
      show partialDeriv u 0 = fun y ↦ 2 * y 0 + 2 * y 0 * y 1 from funext hdu0]
    refine hpd _ 0 x _ (((contDiff_const.mul hp0).add
      ((contDiff_const.mul hp0).mul hp1)).differentiable (by norm_num) x) ?_
    rw [show (fun t : ℝ ↦ 2 * (x + t • e0) 0 + 2 * (x + t • e0) 0 * (x + t • e0) 1) =
        fun t ↦ 2 * (x 0 + t) + 2 * (x 0 + t) * x 1 from funext fun t ↦ by simp [e0]]
    have hl : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add (x 0)
    exact ((hl.const_mul 2).add ((hl.const_mul 2).mul_const (x 1))).congr_deriv (by ring)
  have hH01 : ∀ x : EuclideanSpace ℝ (Fin 2), euclidHessian u x 0 1 = 2 * x 0 := fun x ↦ by
    rw [hessianMatrix_apply_eq_partialDeriv,
      show partialDeriv u 1 = fun y ↦ y 1 + y 0 ^ 2 from funext hdu1]
    refine hpd _ 0 x _ ((hp1.add (hp0.pow 2)).differentiable (by norm_num) x) ?_
    rw [show (fun t : ℝ ↦ (x + t • e0) 1 + (x + t • e0) 0 ^ 2) = fun t ↦ x 1 + (x 0 + t) ^ 2 from
      funext fun t ↦ by simp [e0]]
    exact ((((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).pow 2).const_add (x 1)).congr_deriv (by ring)
  have hH10 : ∀ x : EuclideanSpace ℝ (Fin 2), euclidHessian u x 1 0 = 2 * x 0 := fun x ↦ by
    rw [hessianMatrix_symm_entry isOpen_univ (mem_univ x) (hu_cd.of_le (by norm_num)).contDiffOn
      1 0, hH01]
  have hH11 : ∀ x : EuclideanSpace ℝ (Fin 2), euclidHessian u x 1 1 = 1 := fun x ↦ by
    rw [hessianMatrix_apply_eq_partialDeriv,
      show partialDeriv u 1 = fun y ↦ y 1 + y 0 ^ 2 from funext hdu1]
    refine hpd _ 1 x _ ((hp1.add (hp0.pow 2)).differentiable (by norm_num) x) ?_
    rw [show (fun t : ℝ ↦ (x + t • e1) 1 + (x + t • e1) 0 ^ 2) = fun t ↦ (x 1 + t) + x 0 ^ 2 from
      funext fun t ↦ by simp [e1]]
    exact ((hasDerivAt_id' (0 : ℝ)).const_add (x 1)).add_const (x 0 ^ 2)
  have hdiag : euclidHessian u 0 = Matrix.diagonal ![2, 1] := by
    ext a b; fin_cases a <;> fin_cases b
    · change euclidHessian u 0 0 0 = _; rw [hH00]; simp
    · change euclidHessian u 0 0 1 = _; rw [hH01]; simp
    · change euclidHessian u 0 1 0 = _; rw [hH10]; simp
    · change euclidHessian u 0 1 1 = _; rw [hH11]; simp
  have hψ0 : ψ 0 = (![2, 1] : Fin 2 → ℝ) 0 := by simp [ψ]
  have hbound : ∀ x ∈ Ω, ∀ v : Fin 2 → ℝ, (∑ j : Fin 2, v j ^ 2 = 1) →
      v ⬝ᵥ (euclidHessian u x *ᵥ v) ≤ ψ x := by
    intro x hx v hv
    have hx1 : |x 1| < 1 / 4 := lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 2))
      (by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx)
    have hx1_ge : -(1 / 4 : ℝ) ≤ x 1 := by linarith [(abs_lt.mp hx1).1]
    have hv_eq : v 0 ^ 2 + v 1 ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hv
    have hquad : v ⬝ᵥ (euclidHessian u x *ᵥ v) =
        (2 + 2 * x 1) * v 0 ^ 2 + 4 * x 0 * v 0 * v 1 + v 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hH00, hH01, hH10, hH11]; ring
    rw [hquad]; dsimp only [ψ]
    nlinarith [sq_nonneg (v 1 - 4 * x 0 * v 0), sq_nonneg (x 0), sq_nonneg (v 1)]
  have h3rd : partialDeriv (fun y ↦ euclidHessian u y 0 1) 0 0 = 2 := by
    rw [show (fun y ↦ euclidHessian u y 0 1) = fun y ↦ 2 * y 0 from funext hH01]
    refine hpd _ 0 0 _ ((contDiff_const.mul hp0).differentiable (by norm_num) 0) ?_
    rw [show (fun t : ℝ ↦ 2 * ((0 : EuclideanSpace ℝ (Fin 2)) + t • e0) 0) = fun t ↦ 2 * t from
      funext fun t ↦ by simp [e0]]
    exact ((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).congr_deriv (by ring)
  have hbcd := (bcd_first_and_second_deriv (N := 2) (by omega) isOpen_ball
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)) hu_c4 hψ_c2 hdiag (μ := 1) le_rfl
    (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    (fun j hj ↦ by fin_cases j <;> simp at hj ⊢)
    hψ0 hbound 0).2
  exact ⟨hu_c4, hψ_c2, hdiag, hψ0, hbound, h3rd, hbcd⟩

/- Non-degenerate intended-domain witness and sharpness check for
`second_deriv_comp_ge_of_rpow_convex`: for $f(x, z, p) = (1 + p)^2$, $k = 2$, $x(t) = z(t) = 0$,
and $p(t) = 1 + t$, the lower bound achieves exact equality $2 \ge 0 + 2 - 0$. -/
example :
    let f : ℝ × ℝ × ℝ → ℝ := fun w ↦ (1 + w.2.2) ^ 2
    let x : ℝ → ℝ := fun _ ↦ 0
    let z : ℝ → ℝ := fun _ ↦ 0
    let p : ℝ → ℝ := fun t ↦ 1 + t
    let g : ℝ → ℝ := fun t ↦ (2 + t) ^ 2
    0 < f (x 0, z 0, p 0) ∧
      ConvexOn ℝ univ (fun q : ℝ ↦ f (x 0, z 0, q) ^ ((1 : ℝ) / 2)) ∧
      deriv (deriv g) 0 = 2 ∧
      deriv (deriv g) 0 ≥
        fderiv ℝ f (x 0, z 0, p 0) (0, 0, deriv (deriv p) 0) +
        ((2 - 1) / (2 * f (x 0, z 0, p 0))) *
          (fderiv ℝ f (x 0, z 0, p 0) (0, 0, deriv p 0)) ^ 2 -
        (2 * ((2 : ℝ≥0) : ℝ) * (‖deriv x 0‖ ^ 2 + ‖deriv z 0‖ ^ 2 +
          (‖deriv x 0‖ + ‖deriv z 0‖) * ‖deriv p 0‖) +
        ‖fderiv ℝ f (x 0, z 0, p 0)‖ * (‖deriv (deriv x) 0‖ + ‖deriv (deriv z) 0‖)) := by
  intro f x z p g
  have hf_pos : 0 < f (x 0, z 0, p 0) := by norm_num [f, p]
  have hconv : ConvexOn ℝ univ (fun q : ℝ ↦ f (x 0, z 0, q) ^ ((1 : ℝ) / 2)) := by
    rw [show (fun q : ℝ ↦ f (x 0, z 0, q) ^ ((1 : ℝ) / 2)) = fun q ↦ |1 + q| from
      funext fun q ↦ by simp only [f, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]]
    refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
    simp only [smul_eq_mul]
    rw [show 1 + (u * a + v * b) = u * (1 + a) + v * (1 + b) by
      calc 1 + (u * a + v * b) = (u + v) * 1 + (u * a + v * b) := by rw [huv, one_mul]
        _ = u * (1 + a) + v * (1 + b) := by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])
  let π : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hf_fderiv : ∀ w : ℝ × ℝ × ℝ, HasFDerivAt f ((2 * (1 + w.2.2)) • π) w := fun w ↦ by
    have h1 : HasFDerivAt (fun v : ℝ × ℝ × ℝ ↦ 1 + π v) π w := π.hasFDerivAt.const_add (1 : ℝ)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (1 + π w)) (1 + π w) :=
      (hasDerivAt_pow 2 (1 + π w)).congr_deriv (by ring)
    exact hsq.comp_hasFDerivAt w h1
  have hf_diff : DifferentiableOn ℝ f (ball (x 0, z 0, p 0) 1) := fun w _ ↦
    (hf_fderiv w).differentiableAt.differentiableWithinAt
  have hf_lip : LipschitzOnWith 2 (fderiv ℝ f) (ball (x 0, z 0, p 0) 1) := by
    have hπ_le : ‖π‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound π zero_le_one fun w ↦ by
      rw [one_mul, Prod.norm_def, Prod.norm_def]
      exact (le_max_right ‖w.2.1‖ ‖w.2.2‖).trans (le_max_right ‖w.1‖ _)
    refine LipschitzOnWith.of_dist_le_mul fun w₁ _ w₂ _ ↦ ?_
    rw [(hf_fderiv w₁).fderiv, (hf_fderiv w₂).fderiv, dist_eq_norm,
      show (2 * (1 + w₁.2.2)) • π - (2 * (1 + w₂.2.2)) • π = (2 * (w₁.2.2 - w₂.2.2)) • π from
        ContinuousLinearMap.ext fun v ↦ by simp; ring,
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hdist : |w₁.2.2 - w₂.2.2| ≤ dist w₁ w₂ := by
      rw [dist_eq_norm, Prod.norm_def, Prod.norm_def]
      exact (le_max_right ‖w₁.2.1 - w₂.2.1‖ ‖w₁.2.2 - w₂.2.2‖).trans (le_max_right ‖w₁.1 - w₂.1‖ _)
    calc 2 * |w₁.2.2 - w₂.2.2| * ‖π‖ ≤ 2 * |w₁.2.2 - w₂.2.2| * 1 :=
          mul_le_mul_of_nonneg_left hπ_le (by positivity)
      _ ≤ 2 * dist w₁ w₂ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hdist (by norm_num)
  have hg_d2 : deriv (deriv g) 0 = 2 := by
    have h1 : deriv g = fun t ↦ 2 * (2 + t) := funext fun t ↦
      ((((hasDerivAt_id' t).const_add (2 : ℝ)).pow 2).congr_deriv (by ring)).deriv
    rw [h1]
    exact ((((hasDerivAt_id' (0 : ℝ)).const_add (2 : ℝ)).const_mul (2 : ℝ)).congr_deriv
      (by ring)).deriv
  have hg_c2 : ContDiffAt ℝ 2 g 0 := ((contDiff_const.add contDiff_id).pow 2).contDiffAt
  have hp_c2 : ContDiffAt ℝ 2 p 0 := (contDiff_const.add contDiff_id).contDiffAt
  have hge := second_deriv_comp_ge_of_rpow_convex (r := 1) (k := 2) (K := 2) (g := g) zero_lt_one
    (by norm_num) hf_pos hf_diff hf_lip hconv contDiffAt_const contDiffAt_const hp_c2 hg_c2
    (Filter.EventuallyEq.of_eq (funext fun t ↦ by simp only [f, p, g]; ring))
  exact ⟨hf_pos, hconv, hg_d2, hge⟩

end NonVacuityWitnesses

end PaperLib.PDE
