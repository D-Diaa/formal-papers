/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Harmonic.KelvinTransform
public import PaperLib.Analysis.Harmonic.Polyharmonic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Euclidean.Inversion

/-!
# Polyharmonic Kelvin Transform and Polynomial-Degree Polyharmonicity

In dimension $n = \dim_{\mathbb{R}} E$, the **polyharmonic Kelvin transform of order $m$**
($m \in \mathbb{N}$) of $u : E \to F$ is
$$\mathcal{K}_m[u](x) = \|x\|^{2m - n} \bullet u(\iota(x)) \quad (x \neq 0),
  \qquad \mathcal{K}_m[u](0) = 0,$$
where $\iota(x) = \mathrm{inversion}(0, 1)(x) = \|x\|^{-2} x$. Applying $\Delta$ once to
$\mathcal{K}_{m + 1}[u]$ yields a second-order perturbation inside $\mathcal{K}_m$ combining
$\|y\|^2 \bullet \Delta u(y)$, the Euler radial operator $\mathcal{E} u(y) = Du(y)(y)$, and a
multiple of $u(y)$. Commuting $\Delta^m$ past $\|\cdot\|^2$ and $\mathcal{E}$ cancels the radial
and zero-order terms identically, giving the Gazzola–Grunau–Sweers conformal identity
$$\Delta^m(\mathcal{K}_m[u])(x) = \|x\|^{-(2m + n)} \bullet (\Delta^m u)(\iota(x))
  \qquad (x \neq 0),$$
punctured polyharmonicity equivalences, and shifted/scaled inversion invariance. The module also
proves polynomial-degree polyharmonicity via vanishing `iteratedFDeriv` with algebraic closure laws.

## Main definitions

* `PaperLib.InnerProductSpace.polyKelvinTransform`: the polyharmonic Kelvin transform
  $\mathcal{K}_m[u]$ of order $m \in \mathbb{N}$ on a real inner product space $E$.
* `PaperLib.InnerProductSpace.eulerOp`: the Euler radial derivative operator
  $\mathcal{E} u(x) = Du(x)(x)$ on a real normed space $E$.

## Main results

* `PaperLib.InnerProductSpace.polyKelvinTransform_one`,
  `PaperLib.InnerProductSpace.polyKelvinTransform_polyKelvinTransform_of_ne_zero`,
  `PaperLib.InnerProductSpace.polyKelvinTransform_comp_linearIsometryEquiv`,
  `PaperLib.InnerProductSpace.ContDiffAt.polyKelvinTransform`: reduction at $m = 1$ to the
  classical Kelvin transform, involutivity on $E \setminus \{0\}$, orthogonal equivariance, and
  smoothness preservation.
* `PaperLib.InnerProductSpace.ContDiffAt.laplacian_eulerOp`,
  `PaperLib.InnerProductSpace.ContDiffAt.iteratedLaplacian_eulerOp`,
  `PaperLib.InnerProductSpace.ContDiffAt.laplacian_norm_sq_smul`,
  `PaperLib.InnerProductSpace.ContDiffAt.iteratedLaplacian_norm_sq_smul`: iterated-Laplacian
  commutators with the Euler radial operator and quadratic multiplier $\|\cdot\|^2$.
* `PaperLib.InnerProductSpace.laplacian_polyKelvinTransform_succ`,
  `PaperLib.InnerProductSpace.ContDiffAt.iteratedLaplacian_polyKelvinTransform`,
  `PaperLib.InnerProductSpace.polyharmonicAt_polyKelvinTransform_iff`,
  `PaperLib.InnerProductSpace.polyharmonicOnNhd_polyKelvinTransform_iff_image`,
  `PaperLib.InnerProductSpace.polyharmonicAt_shifted_polyKelvinTransform`: single-step Laplacian
  reduction, the Gazzola–Grunau–Sweers conformal Kelvin identity, punctured polyharmonicity
  equivalences, and shifted/scaled Kelvin invariance.
* `PaperLib.InnerProductSpace.polyharmonicOnNhd_of_iteratedFDeriv_eq_zero`,
  `PaperLib.InnerProductSpace.iteratedFDeriv_mul_eq_zero`,
  `PaperLib.InnerProductSpace.iteratedFDeriv_finset_prod_eq_zero`: polynomial-degree
  polyharmonicity via vanishing `iteratedFDeriv` and Leibniz product degree bounds.

## References

* F. Gazzola, H.-C. Grunau, and G. Sweers, *Polyharmonic Boundary Value Problems* (2010),
  Lecture Notes in Mathematics 1991, Springer, doi:10.1007/978-3-642-12245-3.
* S. Axler, P. Bourdon, and W. Ramey, *Harmonic Function Theory* (1992), Graduate Texts in
  Mathematics 137, Springer, doi:10.1007/978-1-4757-8137-3.
* D. H. Armitage and S. J. Gardiner, *Classical Potential Theory* (2001), Springer Monographs in
  Mathematics, Springer, doi:10.1007/978-1-4471-0233-5.
* J. Wei and X. Xu, *Classification of solutions of higher order conformally invariant equations*
  (1999), Mathematische Annalen 313(2), 207–228, doi:10.1007/s002080050258.
* C.-S. Lin, *A classification of solutions of a conformally invariant fourth order equation in
  $\mathbb{R}^n$* (1998), Commentarii Mathematici Helvetici 73(2), 206–231,
  doi:10.1007/s000140050052.

## Tags

polyharmonic function, Kelvin transform, spherical inversion, Euler operator, iterated Laplacian
-/

public section

noncomputable section

open EuclideanGeometry Filter InnerProductSpace Laplacian Metric Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace PaperLib.InnerProductSpace

/-! ### Private Smoothness Order Helpers -/

private lemma natCast_le_natCast_top {a b : ℕ} (h : a ≤ b) :
    ((a : ℕ) : WithTop ℕ∞) ≤ ((b : ℕ) : WithTop ℕ∞) := by
  exact_mod_cast h

private lemma natCast_add_le_natCast {a b c : ℕ} (h : a + b ≤ c) :
    ((a : ℕ) : WithTop ℕ∞) + ((b : ℕ) : WithTop ℕ∞) ≤ ((c : ℕ) : WithTop ℕ∞) := by
  rw [← Nat.cast_add]
  exact_mod_cast h

private lemma natCast_le_infty (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private lemma coe_natCast_ne_top_enat (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≠ (⊤ : ℕ∞) := by
  rw [← WithTop.coe_natCast]
  intro h
  exact ENat.natCast_ne_top n (WithTop.coe_inj.mp h)

/-! ### 1. Definition and Basic API of `polyKelvinTransform` -/

section PolyKelvinDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The **polyharmonic Kelvin transform of order $m$**, $\mathcal{K}_m[u] : E \to F$, on a real
inner product space $E$, sending $0$ to $0$ and $x \neq 0$ to
$\|x\|^{2m - \mathrm{finrank}_{\mathbb{R}} E} \bullet u(\mathrm{inversion}(0, 1)(x))$. -/
def polyKelvinTransform (m : ℕ) (u : E → F) (x : E) : F :=
  if ‖x‖ = 0 then 0
  else ‖x‖ ^ (2 * (m : ℝ) - (Module.finrank ℝ E : ℝ)) • u (inversion (0 : E) 1 x)

/-- Explicit defining formula for `polyKelvinTransform`. -/
theorem polyKelvinTransform_def (m : ℕ) (u : E → F) (x : E) :
    polyKelvinTransform m u x =
      if ‖x‖ = 0 then 0
      else ‖x‖ ^ (2 * (m : ℝ) - (Module.finrank ℝ E : ℝ)) • u (inversion (0 : E) 1 x) := by
  rw [polyKelvinTransform]

/-- By convention, the polyharmonic Kelvin transform vanishes at the origin. -/
@[simp, grind =]
theorem polyKelvinTransform_zero (m : ℕ) (u : E → F) : polyKelvinTransform m u (0 : E) = 0 := by
  simp [polyKelvinTransform]

/-- Away from the origin, the order-$m$ polyharmonic Kelvin transform evaluates to
$\|x\|^{2m - \dim_{\mathbb{R}} E} \bullet u(\mathrm{inversion}(0, 1)(x))$. -/
theorem polyKelvinTransform_of_ne_zero (m : ℕ) (u : E → F) {x : E} (hx : x ≠ 0) :
    polyKelvinTransform m u x =
      ‖x‖ ^ (2 * (m : ℝ) - (Module.finrank ℝ E : ℝ)) • u (inversion (0 : E) 1 x) := by
  simp [polyKelvinTransform, hx]

/-- Away from the origin, `polyKelvinTransform` has the coordinate-free radial formula
$\|x\|^{2m - \dim_{\mathbb{R}} E} \bullet u(\|x\|^{-2} x)$. -/
theorem polyKelvinTransform_eq_smul_inv_norm_sq (m : ℕ) (u : E → F) {x : E} (hx : x ≠ 0) :
    polyKelvinTransform m u x =
      ‖x‖ ^ (2 * (m : ℝ) - (Module.finrank ℝ E : ℝ)) • u ((‖x‖ ^ 2)⁻¹ • x) := by
  rw [polyKelvinTransform_of_ne_zero m u hx]
  congr 2
  simp [inversion, dist_zero_right, inv_pow]

/-- The order-$1$ polyharmonic Kelvin transform coincides with `kelvinTransform`. -/
@[simp, grind =]
theorem polyKelvinTransform_one (u : E → F) :
    polyKelvinTransform 1 u = kelvinTransform u := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  · rw [polyKelvinTransform_of_ne_zero 1 u hx, kelvinTransform_of_ne_zero u hx]; norm_num

/-- Two functions agreeing in a neighborhood of $\mathrm{inversion}(0, 1)(x)$ ($x \neq 0$) have
order-$m$ polyharmonic Kelvin transforms agreeing in a neighborhood of $x$. -/
theorem polyKelvinTransform_eventuallyEq_of_ne_zero (m : ℕ) {u v : E → F} {x : E} (hx : x ≠ 0)
    (huv : u =ᶠ[𝓝 (inversion (0 : E) 1 x)] v) :
    polyKelvinTransform m u =ᶠ[𝓝 x] polyKelvinTransform m v := by
  have hcont : ContinuousAt (inversion (0 : E) 1) x :=
    continuousAt_const.inversion continuousAt_const continuousAt_id hx
  filter_upwards [eventually_ne_nhds hx, hcont.eventually huv] with y hy hy_eq
  rw [polyKelvinTransform_of_ne_zero m u hy, polyKelvinTransform_of_ne_zero m v hy, hy_eq]

/-- Pointwise additivity of `polyKelvinTransform`. -/
@[simp, grind =]
theorem polyKelvinTransform_add (m : ℕ) (u v : E → F) :
    polyKelvinTransform m (u + v) = polyKelvinTransform m u + polyKelvinTransform m v := by
  ext x; by_cases hx : x = 0
  · subst hx; simp
  · simp [polyKelvinTransform_of_ne_zero m _ hx, smul_add]

/-- Pointwise negation symmetry of `polyKelvinTransform`. -/
@[simp, grind =]
theorem polyKelvinTransform_neg (m : ℕ) (u : E → F) :
    polyKelvinTransform m (-u) = -polyKelvinTransform m u := by
  ext x; by_cases hx : x = 0
  · subst hx; simp
  · simp [polyKelvinTransform_of_ne_zero m _ hx]

/-- Pointwise subtractivity of `polyKelvinTransform`. -/
@[simp, grind =]
theorem polyKelvinTransform_sub (m : ℕ) (u v : E → F) :
    polyKelvinTransform m (u - v) = polyKelvinTransform m u - polyKelvinTransform m v := by
  rw [sub_eq_add_neg, polyKelvinTransform_add, polyKelvinTransform_neg, ← sub_eq_add_neg]

/-- Pointwise real scalar homogeneity of `polyKelvinTransform`. -/
@[simp, grind =]
theorem polyKelvinTransform_smul (m : ℕ) (c : ℝ) (u : E → F) :
    polyKelvinTransform m (c • u) = c • polyKelvinTransform m u := by
  ext x; by_cases hx : x = 0
  · subst hx; simp
  · rw [Pi.smul_apply, polyKelvinTransform_of_ne_zero m (c • u) hx,
      polyKelvinTransform_of_ne_zero m u hx, Pi.smul_apply, smul_comm]

/-- The polyharmonic Kelvin transform of the zero function is the zero function. -/
@[simp, grind =]
theorem polyKelvinTransform_zero_fun (m : ℕ) :
    polyKelvinTransform m (0 : E → F) = 0 := by
  ext x; by_cases hx : x = 0
  · subst hx; simp
  · simp [polyKelvinTransform_of_ne_zero m _ hx]

/-- `polyKelvinTransform` commutes with post-composition by any continuous linear map
$L : F \to G$. -/
@[simp, grind =]
theorem polyKelvinTransform_comp_CLM (m : ℕ) (L : F →L[ℝ] G) (u : E → F) :
    polyKelvinTransform m (L ∘ u) = L ∘ polyKelvinTransform m u := by
  ext x; by_cases hx : x = 0
  · subst hx; simp
  · simp [polyKelvinTransform_of_ne_zero m _ hx]

/-- Every point on the unit sphere $\|x\| = 1$ is fixed pointwise in value by
`polyKelvinTransform`. -/
theorem polyKelvinTransform_of_norm_eq_one (m : ℕ) (u : E → F) {x : E} (hx : ‖x‖ = 1) :
    polyKelvinTransform m u x = u x := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have hmem : x ∈ sphere (0 : E) 1 := by simp [hx]
  rw [polyKelvinTransform_of_ne_zero m u hx0, hx, Real.one_rpow, one_smul,
    inversion_of_mem_sphere hmem]

/-- `polyKelvinTransform m u` agrees with `u` on the unit sphere $S(0, 1)$. -/
theorem eqOn_polyKelvinTransform_sphere (m : ℕ) (u : E → F) :
    EqOn (polyKelvinTransform m u) u (sphere (0 : E) 1) :=
  fun _ hx ↦ polyKelvinTransform_of_norm_eq_one m u (by simpa using hx)

/-- **Exact involution on $E \setminus \{0\}$**: applying `polyKelvinTransform m` twice recovers
$u(x)$ at every nonzero point $x \in E \setminus \{0\}$. -/
theorem polyKelvinTransform_polyKelvinTransform_of_ne_zero (m : ℕ) (u : E → F) {x : E}
    (hx : x ≠ 0) :
    polyKelvinTransform m (polyKelvinTransform m u) x = u x := by
  set p : ℝ := 2 * (m : ℝ) - (Module.finrank ℝ E : ℝ)
  have hι0 : inversion (0 : E) 1 x ≠ 0 := by simp [hx]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [polyKelvinTransform_of_ne_zero m _ hx, polyKelvinTransform_of_ne_zero m u hι0,
    norm_inversion_zero_one, inversion_inversion (0 : E) one_ne_zero x, smul_smul,
    Real.inv_rpow hxpos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hxpos p).ne', one_smul]

/-- Set-level involutivity of `polyKelvinTransform m` on the punctured space $\{0\}^c$. -/
theorem eqOn_polyKelvinTransform_polyKelvinTransform_compl_zero (m : ℕ) (u : E → F) :
    EqOn (polyKelvinTransform m (polyKelvinTransform m u)) u ({0}ᶜ : Set E) :=
  fun _ hx ↦ polyKelvinTransform_polyKelvinTransform_of_ne_zero m u hx

/-- **Orthogonal equivariance**: $\mathcal{K}_m[u \circ U] = \mathcal{K}_m[u] \circ U$ for every
linear isometric equivalence $U : E \simeq_{\ell i} E'$ between real inner product spaces. -/
theorem polyKelvinTransform_comp_linearIsometryEquiv
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (m : ℕ) (U : E ≃ₗᵢ[ℝ] E') (u : E' → F) :
    polyKelvinTransform m (u ∘ U) = polyKelvinTransform m u ∘ U := by
  ext x; by_cases hx : x = 0
  · subst hx; simp
  · have hUx : U x ≠ 0 := U.map_ne_zero_iff.mpr hx
    rw [Function.comp_apply, polyKelvinTransform_of_ne_zero m (u ∘ U) hx,
      polyKelvinTransform_of_ne_zero m u hUx, Function.comp_apply, U.norm_map,
      U.toLinearEquiv.finrank_eq, U.map_inversion_zero 1 x]

/-- **Smoothness of `polyKelvinTransform`**: if $u$ is $C^k$ (for any
$k \in \mathbb{N}_\infty^\omega$) at $\mathrm{inversion}(0, 1)(x)$ for $x \neq 0$, then
$\mathcal{K}_m[u]$ is $C^k$ at $x$. -/
theorem ContDiffAt.polyKelvinTransform {k : ℕ∞ω} {u : E → F} {x : E}
    (hu : ContDiffAt ℝ k u (inversion (0 : E) 1 x)) (m : ℕ) (hx : x ≠ 0) :
    ContDiffAt ℝ k (polyKelvinTransform m u) x := by
  have hw : ContDiffAt ℝ k (fun y : E ↦ ‖y‖ ^ (2 * (m : ℝ) - (Module.finrank ℝ E : ℝ))) x :=
    (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
  have hg : ContDiffAt ℝ k (u ∘ inversion (0 : E) 1) x := hu.comp x (contDiffAt_inversion hx)
  refine (hw.smul hg).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact polyKelvinTransform_of_ne_zero m u hy

end PolyKelvinDefs

/-! ### 2. Euler Radial Operator and Iterated-Laplacian Commutators -/

section EulerBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **Euler radial derivative operator** $\mathcal{E} u(x) = Du(x)(x)$ on a real normed space
$E$ with values in a real normed space $F$. -/
def eulerOp (u : E → F) (x : E) : F :=
  fderiv ℝ u x x

/-- Explicit defining formula for `eulerOp`. -/
theorem eulerOp_def (u : E → F) (x : E) : eulerOp u x = fderiv ℝ u x x := by
  rw [eulerOp]

/-- The Euler radial operator always vanishes at the origin. -/
@[simp, grind =]
theorem eulerOp_zero (u : E → F) : eulerOp u (0 : E) = 0 := by
  simp [eulerOp]

/-- The Euler radial operator annihilates the zero function. -/
@[simp, grind =]
theorem eulerOp_zero_fun : eulerOp (0 : E → F) = 0 := by
  ext x; simp [eulerOp]

/-- If two functions agree on a neighborhood of $x$, their Euler radial derivatives agree on a
neighborhood of $x$. -/
theorem eulerOp_congr_nhds {u v : E → F} {x : E} (h : u =ᶠ[𝓝 x] v) :
    eulerOp u =ᶠ[𝓝 x] eulerOp v := by
  filter_upwards [h.eventually_nhds] with y hy
  have hy' : u =ᶠ[𝓝 y] v := hy
  rw [eulerOp, eulerOp, hy'.fderiv_eq]

/-- Local additivity of the Euler radial operator for $C^1$ maps at $x$. -/
theorem eulerOp_add_nhds {u v : E → F} {x : E} (hu : ContDiffAt ℝ 1 u x)
    (hv : ContDiffAt ℝ 1 v x) :
    eulerOp (u + v) =ᶠ[𝓝 x] eulerOp u + eulerOp v := by
  filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y huy hvy
  rw [eulerOp, Pi.add_apply, eulerOp, eulerOp,
    fderiv_add (huy.differentiableAt one_ne_zero) (hvy.differentiableAt one_ne_zero), add_apply]

/-- Local real scalar homogeneity of the Euler radial operator for $C^1$ maps at $x$. -/
theorem eulerOp_smul_nhds (c : ℝ) {u : E → F} {x : E} (hu : ContDiffAt ℝ 1 u x) :
    eulerOp (c • u) =ᶠ[𝓝 x] c • eulerOp u := by
  filter_upwards [hu.eventually (by simp)] with y huy
  rw [eulerOp, Pi.smul_apply, eulerOp,
    fderiv_const_smul (huy.differentiableAt one_ne_zero), smul_apply]

/-- The Euler radial operator lowers local $C^n$ regularity by one order. -/
theorem ContDiffAt.eulerOp {n k : WithTop ℕ∞} {u : E → F} {x : E}
    (hu : ContDiffAt ℝ n u x) (hk : k + 1 ≤ n) :
    ContDiffAt ℝ k (eulerOp u) x :=
  (hu.fderiv_right hk).clm_apply contDiffAt_id

end EulerBasic

section Commutators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- Symmetry of the third Fréchet derivative of a $C^3$ map under cyclic shift of `(v, v, x)`. -/
private lemma fderiv_fderiv_fderiv_swap {u : E → F} {x : E} (hu : ContDiffAt ℝ 3 u x) (v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v v x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x x v v := by
  have hD1 : ContDiffAt ℝ 2 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
    (hD1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm_nhds : (fun y ↦ fderiv ℝ (fderiv ℝ u) y v x) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fderiv ℝ u) y x v := by
    filter_upwards [hu.eventually (by simp)] with y huy
    exact (huy.isSymmSndFDerivAt (by norm_num)).eq v x
  have hstep1 : fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v v x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v x v := by
    have hdiff_l : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y v) x :=
      hD2.clm_apply (differentiableAt_const v)
    have hdiff_r : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y x) x :=
      hD2.clm_apply (differentiableAt_const x)
    have h1 := congrArg (fun L : E →L[ℝ] F ↦ L v) hsymm_nhds.fderiv_eq
    rw [fderiv_clm_apply hdiff_l (differentiableAt_const x),
      fderiv_clm_apply hdiff_r (differentiableAt_const v),
      fderiv_clm_apply hD2 (differentiableAt_const v),
      fderiv_clm_apply hD2 (differentiableAt_const x)] at h1
    simpa using h1
  exact hstep1.trans (congrArg (fun L : E →L[ℝ] F ↦ L v)
    ((hD1.isSymmSndFDerivAt (by norm_num)).eq v x))

/-- **Single-Laplacian Euler commutator**: for a $C^3$ map $u$ at $x$,
$\Delta(\mathcal{E} u)(x) = \mathcal{E}(\Delta u)(x) + 2 \bullet \Delta u(x)$. -/
theorem ContDiffAt.laplacian_eulerOp {u : E → F} {x : E} (hu : ContDiffAt ℝ 3 u x) :
    Δ (InnerProductSpace.eulerOp u) x = InnerProductSpace.eulerOp (Δ u) x + (2 : ℝ) • Δ u x := by
  have hD1 : ContDiffAt ℝ 2 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  have hD2_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
    (hD1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hE2 : ContDiffAt ℝ 2 (InnerProductSpace.eulerOp u) x := ContDiffAt.eulerOp hu (by norm_num)
  have hE1_diff : DifferentiableAt ℝ (fderiv ℝ (InnerProductSpace.eulerOp u)) x :=
    (hE2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  set b := stdOrthonormalBasis ℝ E
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hE1_diff]
  have hterm : ∀ i, fderiv ℝ (fun y ↦ fderiv ℝ (InnerProductSpace.eulerOp u) y (b i)) x (b i) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x x (b i) (b i) +
        (2 : ℝ) • fderiv ℝ (fderiv ℝ u) x (b i) (b i) := by
    intro i
    have hfd : (fun y ↦ fderiv ℝ (InnerProductSpace.eulerOp u) y (b i)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (fderiv ℝ u) y (b i) y + fderiv ℝ u y (b i) := by
      filter_upwards [hu.eventually (by simp)] with y huy
      have hD1y : DifferentiableAt ℝ (fderiv ℝ u) y :=
        (huy.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      change fderiv ℝ (fun z ↦ fderiv ℝ u z z) y (b i) = _
      rw [fderiv_clm_apply hD1y differentiableAt_fun_id]
      simp [add_comm]
    rw [hfd.fderiv_eq]
    have hd1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (b i)) x :=
      hD2_diff.clm_apply (differentiableAt_const (b i))
    have hd2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (b i)) x :=
      (hD1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (b i))
    rw [fderiv_fun_add (hd1.clm_apply differentiableAt_fun_id) hd2, add_apply,
      fderiv_clm_apply hd1 differentiableAt_fun_id,
      fderiv_clm_apply hD2_diff (differentiableAt_const (b i)),
      fderiv_clm_apply (hD1.differentiableAt (by norm_num)) (differentiableAt_const (b i))]
    simp only [fderiv_fun_id, fderiv_const_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add]
    rw [fderiv_fderiv_fderiv_swap hu (b i), two_smul]
    abel
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hΔ : Δ u = fun y ↦ ∑ i, fderiv ℝ (fderiv ℝ u) y (b i) (b i) :=
    funext fun y ↦ by rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
  have hEΔ : InnerProductSpace.eulerOp (Δ u) x =
      ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x x (b i) (b i) := by
    rw [InnerProductSpace.eulerOp, hΔ, fderiv_fun_sum fun i _ ↦
      (hD2_diff.clm_apply (differentiableAt_const (b i))).clm_apply (differentiableAt_const (b i)),
      sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_clm_apply (hD2_diff.clm_apply (differentiableAt_const (b i)))
        (differentiableAt_const (b i)),
      fderiv_clm_apply hD2_diff (differentiableAt_const (b i))]
    simp
  rw [hEΔ, TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]

/-- **Iterated-Laplacian Euler commutator**: for every $k \in \mathbb{N}$ and every
$C^{2k + 1}$ map $u$ at $x$,
$\Delta^k(\mathcal{E} u)(x) = \mathcal{E}(\Delta^k u)(x) + (2k) \bullet \Delta^k u(x)$. -/
theorem ContDiffAt.iteratedLaplacian_eulerOp {k : ℕ} {u : E → F} {x : E}
    (hu : ContDiffAt ℝ (2 * k + 1 : ℕ) u x) :
    iteratedLaplacian k (InnerProductSpace.eulerOp u) x =
      InnerProductSpace.eulerOp (iteratedLaplacian k u) x +
        (2 * (k : ℝ)) • iteratedLaplacian k u x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have heq : iteratedLaplacian k (InnerProductSpace.eulerOp u) =ᶠ[𝓝 x]
        InnerProductSpace.eulerOp (iteratedLaplacian k u) +
          (2 * (k : ℝ)) • iteratedLaplacian k u := by
      filter_upwards [hu.eventually (coe_natCast_ne_top_enat _)] with y huy
      exact ih (huy.of_le (natCast_le_natCast_top (a := 2 * k + 1) (by omega)))
    have hΔk : ContDiffAt ℝ 3 (iteratedLaplacian k u) x :=
      hu.iteratedLaplacian (by
        have h := natCast_add_le_natCast (a := 3) (b := 2 * k) (c := 2 * (k + 1) + 1) (by omega)
        simpa using h)
    have hE2 : ContDiffAt ℝ 2 (InnerProductSpace.eulerOp (iteratedLaplacian k u)) x :=
      ContDiffAt.eulerOp hΔk (by norm_num)
    have hΔk2 : ContDiffAt ℝ 2 (iteratedLaplacian k u) x := hΔk.of_le (by norm_num)
    have hsmul2 : ContDiffAt ℝ 2 ((2 * (k : ℝ)) • iteratedLaplacian k u) x := hΔk2.const_smul _
    rw [iteratedLaplacian_succ, (laplacian_congr_nhds heq).eq_of_nhds, hE2.laplacian_add hsmul2,
      ContDiffAt.laplacian_eulerOp hΔk, laplacian_smul _ hΔk2, ← iteratedLaplacian_succ, add_assoc,
      ← add_smul]
    congr 2; push_cast; ring

/-- **Single-Laplacian quadratic-multiplier commutator**: for every $C^2$ map $v$ at $x$,
$\Delta(\|\cdot\|^2 \bullet v)(x) = \|x\|^2 \bullet \Delta v(x) + 4 \bullet \mathcal{E} v(x) +
  (2 \dim_{\mathbb{R}} E) \bullet v(x)$. -/
theorem ContDiffAt.laplacian_norm_sq_smul {v : E → F} {x : E} (hv : ContDiffAt ℝ 2 v x) :
    Δ (fun y ↦ ‖y‖ ^ 2 • v y) x =
      ‖x‖ ^ 2 • Δ v x + (4 : ℝ) • InnerProductSpace.eulerOp v x +
        (2 * (Module.finrank ℝ E : ℝ)) • v x := by
  have hsq : ContDiffAt ℝ 2 (fun y : E ↦ ‖y‖ ^ 2) x := (contDiff_norm_sq ℝ).contDiffAt
  have hgrad : ∇ (fun y : E ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    rw [gradient, fderiv_norm_sq]
    change (toDual ℝ E).symm (2 • innerSL ℝ x) = (2 : ℝ) • x
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul, toDual_symm_innerSL]
    norm_num
  rw [hsq.laplacian_fun_smul hv, hgrad, map_smul, smul_smul, TauCeti.laplacian_norm_sq]
  norm_num; rfl

/-- **Iterated-Laplacian quadratic-multiplier commutator**: for every $k \in \mathbb{N}$ and every
$C^{2(k + 1)}$ map $v$ at $x$,
$\Delta^{k + 1}(\|\cdot\|^2 \bullet v)(x) = \|x\|^2 \bullet \Delta^{k + 1} v(x) +
  4(k + 1) \bullet \mathcal{E}(\Delta^k v)(x) +
  2(k + 1)(\dim_{\mathbb{R}} E + 2k) \bullet \Delta^k v(x)$. -/
theorem ContDiffAt.iteratedLaplacian_norm_sq_smul {k : ℕ} {v : E → F} {x : E}
    (hv : ContDiffAt ℝ (2 * (k + 1) : ℕ) v x) :
    iteratedLaplacian (k + 1) (fun y ↦ ‖y‖ ^ 2 • v y) x =
      ‖x‖ ^ 2 • iteratedLaplacian (k + 1) v x +
        (4 * ((k : ℝ) + 1)) • InnerProductSpace.eulerOp (iteratedLaplacian k v) x +
        (2 * ((k : ℝ) + 1) * ((Module.finrank ℝ E : ℝ) + 2 * (k : ℝ))) •
          iteratedLaplacian k v x := by
  induction k generalizing x with
  | zero => simpa using ContDiffAt.laplacian_norm_sq_smul hv
  | succ k ih =>
    set n := (Module.finrank ℝ E : ℝ)
    set c₁ : ℝ := 4 * ((k : ℝ) + 1)
    set c₂ : ℝ := 2 * ((k : ℝ) + 1) * (n + 2 * (k : ℝ))
    have heq : iteratedLaplacian (k + 1) (fun y ↦ ‖y‖ ^ 2 • v y) =ᶠ[𝓝 x]
        ((fun y ↦ ‖y‖ ^ 2 • iteratedLaplacian (k + 1) v y) +
          c₁ • InnerProductSpace.eulerOp (iteratedLaplacian k v)) +
          c₂ • iteratedLaplacian k v := by
      filter_upwards [hv.eventually (coe_natCast_ne_top_enat _)] with y hvy
      exact ih (hvy.of_le (natCast_le_natCast_top (a := 2 * (k + 1)) (by omega)))
    have hΔk : ContDiffAt ℝ 4 (iteratedLaplacian k v) x :=
      hv.iteratedLaplacian (by
        have h := natCast_add_le_natCast (a := 4) (b := 2 * k) (c := 2 * (k + 1 + 1)) (by omega)
        simpa using h)
    have hΔk3 : ContDiffAt ℝ 3 (iteratedLaplacian k v) x := hΔk.of_le (by norm_num)
    have hΔk2 : ContDiffAt ℝ 2 (iteratedLaplacian k v) x := hΔk.of_le (by norm_num)
    have hΔk1 : ContDiffAt ℝ 2 (iteratedLaplacian (k + 1) v) x := by
      rw [iteratedLaplacian_succ]; exact hΔk.laplacian (by norm_num)
    have h1 : ContDiffAt ℝ 2 (fun y ↦ ‖y‖ ^ 2 • iteratedLaplacian (k + 1) v y) x :=
      (contDiff_norm_sq ℝ).contDiffAt.smul hΔk1
    have h2 : ContDiffAt ℝ 2 (InnerProductSpace.eulerOp (iteratedLaplacian k v)) x :=
      ContDiffAt.eulerOp hΔk3 (by norm_num)
    have h2s : ContDiffAt ℝ 2 (c₁ • InnerProductSpace.eulerOp (iteratedLaplacian k v)) x :=
      h2.const_smul c₁
    have h12 : ContDiffAt ℝ 2
        ((fun y ↦ ‖y‖ ^ 2 • iteratedLaplacian (k + 1) v y) +
          c₁ • InnerProductSpace.eulerOp (iteratedLaplacian k v)) x := h1.add h2s
    have h3s : ContDiffAt ℝ 2 (c₂ • iteratedLaplacian k v) x := hΔk2.const_smul c₂
    rw [iteratedLaplacian_succ (k + 1), (laplacian_congr_nhds heq).eq_of_nhds,
      h12.laplacian_add h3s, h1.laplacian_add h2s, ContDiffAt.laplacian_norm_sq_smul hΔk1,
      laplacian_smul c₁ h2, ContDiffAt.laplacian_eulerOp hΔk3, laplacian_smul c₂ hΔk2,
      ← iteratedLaplacian_succ k, ← iteratedLaplacian_succ (k + 1)]
    have hc1 : (4 : ℝ) + c₁ = 4 * (((k + 1 : ℕ) : ℝ) + 1) := by dsimp [c₁]; push_cast; ring
    have hc2 : 2 * n + c₁ * 2 + c₂ =
        2 * (((k + 1 : ℕ) : ℝ) + 1) * (n + 2 * ((k + 1 : ℕ) : ℝ)) := by
      dsimp [c₁, c₂]; push_cast; ring
    rw [← hc1, ← hc2]
    simp only [smul_add, smul_smul, add_smul]
    abel

end Commutators

/-! ### 3. Polyharmonic Conformal Kelvin Identity (Gazzola–Grunau–Sweers Lemma 6.14) -/

section PolyKelvinLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- The Euler derivative of `kelvinTransform u` away from the origin. -/
private lemma eulerOp_kelvinTransform {u : E → F} {x : E} (hx : x ≠ 0)
    (hu : DifferentiableAt ℝ u (inversion (0 : E) 1 x)) :
    fderiv ℝ (kelvinTransform u) x x =
      ((2 - (Module.finrank ℝ E : ℝ)) * ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ))) •
        u (inversion (0 : E) 1 x) -
      ‖x‖ ^ (2 - (Module.finrank ℝ E : ℝ)) • eulerOp u (inversion (0 : E) 1 x) := by
  set n := (Module.finrank ℝ E : ℝ)
  set ι := inversion (0 : E) 1
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have heq : kelvinTransform u =ᶠ[𝓝 x] fun y : E ↦ ‖y‖ ^ (2 - n) • (u ∘ ι) y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact kelvinTransform_of_ne_zero u hy
  have hw : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ (2 - n)) x :=
    (TauCeti.hasFDerivAt_norm_rpow_of_ne (2 - n) hx).differentiableAt
  have hιd : DifferentiableAt ℝ ι x :=
    (contDiffAt_inversion (R := 1) (n := (1 : WithTop ℕ∞)) hx).differentiableAt one_ne_zero
  have hιx : fderiv ℝ ι x x = -ι x := by
    rw [fderiv_inversion]
    simp [ι, inversion, dist_zero_right, div_eq_inv_mul, inv_pow,
      Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  rw [heq.fderiv_eq, fderiv_fun_smul hw (hu.comp x hιd)]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, Function.comp_apply,
    TauCeti.fderiv_norm_rpow_of_ne (2 - n) hx, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    smul_eq_mul, fderiv_comp x hu hιd, ContinuousLinearMap.comp_apply, hιx, map_neg, smul_neg]
  have hrpow : ‖x‖ ^ (2 - n - 2) * ‖x‖ ^ 2 = ‖x‖ ^ (2 - n) := by
    rw [← Real.rpow_two, ← Real.rpow_add hpos]; ring_nf
  rw [mul_assoc, hrpow, add_comm, ← sub_eq_add_neg, eulerOp]

/-- **Single-step Laplacian reduction for `polyKelvinTransform`**: for $x \neq 0$ and $u$ of class
$C^2$ at $\mathrm{inversion}(0, 1)(x)$,
$$\Delta(\mathcal{K}_{m + 1}[u])(x) = \mathcal{K}_m\Bigl(y \mapsto \|y\|^2 \bullet \Delta u(y) -
  (4m) \bullet \mathcal{E} u(y) + 2m(2(m + 1) - \dim_{\mathbb{R}} E) \bullet u(y)\Bigr)(x).$$ -/
theorem laplacian_polyKelvinTransform_succ (m : ℕ) {u : E → F} {x : E} (hx : x ≠ 0)
    (hu : ContDiffAt ℝ 2 u (inversion (0 : E) 1 x)) :
    Δ (polyKelvinTransform (m + 1) u) x =
      polyKelvinTransform m
        (fun y ↦ ‖y‖ ^ 2 • Δ u y - (4 * (m : ℝ)) • eulerOp u y +
          (2 * (m : ℝ) * (2 * ((m : ℝ) + 1) - (Module.finrank ℝ E : ℝ))) • u y) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsplit : polyKelvinTransform (m + 1) u =ᶠ[𝓝 x]
      fun y : E ↦ ‖y‖ ^ (2 * (m : ℝ)) • kelvinTransform u y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [polyKelvinTransform_of_ne_zero (m + 1) u hy, kelvinTransform_of_ne_zero u hy, smul_smul,
      ← Real.rpow_add hypos]
    congr 2; push_cast; ring
  have hf : ContDiffAt ℝ 2 (fun y : E ↦ ‖y‖ ^ (2 * (m : ℝ))) x :=
    (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
  have hK2 : ContDiffAt ℝ 2 (kelvinTransform u) x := ContDiffAt.kelvinTransform hx hu
  rw [(laplacian_congr_nhds hsplit).eq_of_nhds, hf.laplacian_fun_smul hK2,
    ContDiffAt.laplacian_kelvinTransform hx hu, gradient,
    TauCeti.fderiv_norm_rpow_of_ne (2 * (m : ℝ)) hx, map_smul, toDual_symm_innerSL, map_smul,
    eulerOp_kelvinTransform hx (hu.differentiableAt (by norm_num)),
    TauCeti.laplacian_norm_rpow_of_ne (2 * (m : ℝ)) hx, kelvinTransform_of_ne_zero u hx,
    polyKelvinTransform_of_ne_zero m _ hx, norm_inversion_zero_one]
  set n := (Module.finrank ℝ E : ℝ)
  have h1 : ‖x‖ ^ (2 * (m : ℝ)) * ‖x‖ ^ (-(n + 2)) =
      ‖x‖ ^ (2 * (m : ℝ) - n) * ‖x‖⁻¹ ^ 2 := by
    rw [inv_pow, ← Real.rpow_two, ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos,
      ← Real.rpow_add hpos]
    congr 1; ring
  have h2 : ‖x‖ ^ (2 * (m : ℝ) - 2) * ‖x‖ ^ (2 - n) = ‖x‖ ^ (2 * (m : ℝ) - n) := by
    rw [← Real.rpow_add hpos]; congr 1; ring
  have hE : 2 * (2 * (m : ℝ) * ‖x‖ ^ (2 * (m : ℝ) - 2) * ‖x‖ ^ (2 - n)) =
      ‖x‖ ^ (2 * (m : ℝ) - n) * (4 * (m : ℝ)) := by
    rw [← h2]; ring
  have hu_c :
      2 * (2 * (m : ℝ) * ‖x‖ ^ (2 * (m : ℝ) - 2) * ((2 - n) * ‖x‖ ^ (2 - n))) +
        2 * (m : ℝ) * (2 * (m : ℝ) + n - 2) * ‖x‖ ^ (2 * (m : ℝ) - 2) * ‖x‖ ^ (2 - n) =
      ‖x‖ ^ (2 * (m : ℝ) - n) * (2 * (m : ℝ) * (2 * ((m : ℝ) + 1) - n)) := by
    rw [← h2]; ring
  simp only [smul_add, smul_sub, smul_smul]
  rw [h1, hE, ← hu_c, add_smul]
  abel

/-- Exact cancellation of the inner perturbation operator under `iteratedLaplacian m`. -/
private lemma iteratedLaplacian_kelvin_inner (m : ℕ) {u : E → F} {y : E}
    (hu : ContDiffAt ℝ (2 * (m + 1) : ℕ) u y) :
    iteratedLaplacian m
      (fun z ↦ ‖z‖ ^ 2 • Δ u z - (4 * (m : ℝ)) • eulerOp u z +
        (2 * (m : ℝ) * (2 * ((m : ℝ) + 1) - (Module.finrank ℝ E : ℝ))) • u z) y =
      ‖y‖ ^ 2 • iteratedLaplacian (m + 1) u y := by
  cases m with
  | zero => simp
  | succ k =>
    set n := (Module.finrank ℝ E : ℝ)
    set c₁ : ℝ := 4 * ((k + 1 : ℕ) : ℝ)
    set c₂ : ℝ := 2 * ((k + 1 : ℕ) : ℝ) * (2 * (((k + 1 : ℕ) : ℝ) + 1) - n)
    have hΔu : ContDiffAt ℝ (2 * (k + 1) : ℕ) (Δ u) y := by
      refine hu.laplacian ?_
      have h := natCast_add_le_natCast (a := 2 * (k + 1)) (b := 2) (c := 2 * (k + 1 + 1)) (by omega)
      simpa using h
    have h1 : ContDiffAt ℝ (2 * (k + 1) : ℕ) (fun z ↦ ‖z‖ ^ 2 • Δ u z) y :=
      (contDiff_norm_sq ℝ).contDiffAt.smul hΔu
    have hu_odd : ContDiffAt ℝ (2 * (k + 1) + 1 : ℕ) u y :=
      hu.of_le (natCast_le_natCast_top (by omega))
    have hE : ContDiffAt ℝ (2 * (k + 1) : ℕ) (eulerOp u) y :=
      ContDiffAt.eulerOp hu_odd (by simp)
    have hu2 : ContDiffAt ℝ (2 * (k + 1) : ℕ) u y := hu.of_le (natCast_le_natCast_top (by omega))
    have hEs : ContDiffAt ℝ (2 * (k + 1) : ℕ) (c₁ • eulerOp u) y := hE.const_smul c₁
    have hu2s : ContDiffAt ℝ (2 * (k + 1) : ℕ) (c₂ • u) y := hu2.const_smul c₂
    have h1E : ContDiffAt ℝ (2 * (k + 1) : ℕ) ((fun z ↦ ‖z‖ ^ 2 • Δ u z) - c₁ • eulerOp u) y :=
      h1.sub hEs
    have hfun : (fun z ↦ ‖z‖ ^ 2 • Δ u z - c₁ • eulerOp u z + c₂ • u z) =
        ((fun z ↦ ‖z‖ ^ 2 • Δ u z) - c₁ • eulerOp u) + c₂ • u := rfl
    rw [hfun, (iteratedLaplacian_add_nhds h1E hu2s).eq_of_nhds, Pi.add_apply,
      (iteratedLaplacian_sub_nhds h1 hEs).eq_of_nhds, Pi.sub_apply,
      (iteratedLaplacian_smul_nhds c₁ hE).eq_of_nhds, Pi.smul_apply,
      (iteratedLaplacian_smul_nhds c₂ hu2).eq_of_nhds, Pi.smul_apply,
      ContDiffAt.iteratedLaplacian_norm_sq_smul hΔu, ContDiffAt.iteratedLaplacian_eulerOp hu_odd,
      ← iteratedLaplacian_succ' (k + 1), ← iteratedLaplacian_succ' k]
    have hE_eq : 4 * ((k : ℝ) + 1) - c₁ = 0 := by dsimp [c₁]; push_cast; ring
    have hu_cancel : 2 * ((k : ℝ) + 1) * (n + 2 * (k : ℝ)) - c₁ * (2 * ((k + 1 : ℕ) : ℝ)) +
        c₂ = 0 := by dsimp [c₁, c₂]; push_cast; ring
    have hcomb :
        ‖y‖ ^ 2 • iteratedLaplacian (k + 1 + 1) u y +
            (4 * ((k : ℝ) + 1)) • eulerOp (iteratedLaplacian (k + 1) u) y +
            (2 * ((k : ℝ) + 1) * (n + 2 * (k : ℝ))) • iteratedLaplacian (k + 1) u y -
          c₁ • (eulerOp (iteratedLaplacian (k + 1) u) y +
            (2 * ((k + 1 : ℕ) : ℝ)) • iteratedLaplacian (k + 1) u y) +
          c₂ • iteratedLaplacian (k + 1) u y =
        ‖y‖ ^ 2 • iteratedLaplacian (k + 1 + 1) u y +
          (4 * ((k : ℝ) + 1) - c₁) • eulerOp (iteratedLaplacian (k + 1) u) y +
          (2 * ((k : ℝ) + 1) * (n + 2 * (k : ℝ)) - c₁ * (2 * ((k + 1 : ℕ) : ℝ)) + c₂) •
            iteratedLaplacian (k + 1) u y := by
      simp only [smul_add, smul_smul, sub_smul, add_smul]
      abel
    rw [hcomb, hE_eq, hu_cancel, zero_smul, add_zero, zero_smul, add_zero]

/-- **Polyharmonic conformal Kelvin identity (Gazzola–Grunau–Sweers Lemma 6.14)**: for every
$m \in \mathbb{N}$, $x \neq 0$, and $u : E \to F$ of class $C^{2m}$ at
$\mathrm{inversion}(0, 1)(x)$,
$$\Delta^m\bigl(\mathcal{K}_m[u]\bigr)(x) =
  \|x\|^{-(2m + \dim_{\mathbb{R}} E)} \bullet (\Delta^m u)\bigl(\mathrm{inversion}(0, 1)(x)\bigr).$$
-/
theorem ContDiffAt.iteratedLaplacian_polyKelvinTransform {m : ℕ} {u : E → F} {x : E}
    (hu : ContDiffAt ℝ (2 * m : ℕ) u (inversion (0 : E) 1 x)) (hx : x ≠ 0) :
    iteratedLaplacian m (InnerProductSpace.polyKelvinTransform m u) x =
      ‖x‖ ^ (-(2 * (m : ℝ) + (Module.finrank ℝ E : ℝ))) •
        iteratedLaplacian m u (inversion (0 : E) 1 x) := by
  induction m generalizing u with
  | zero =>
    rw [iteratedLaplacian_zero, iteratedLaplacian_zero, polyKelvinTransform_of_ne_zero 0 u hx]
    congr 2; ring
  | succ m ih =>
    set n := (Module.finrank ℝ E : ℝ)
    set ι := inversion (0 : E) 1
    set g : E → F := fun y ↦ ‖y‖ ^ 2 • Δ u y - (4 * (m : ℝ)) • InnerProductSpace.eulerOp u y +
      (2 * (m : ℝ) * (2 * ((m : ℝ) + 1) - n)) • u y
    have hcont : ContinuousAt ι x :=
      continuousAt_const.inversion continuousAt_const continuousAt_id hx
    have hstep : Δ (InnerProductSpace.polyKelvinTransform (m + 1) u) =ᶠ[𝓝 x]
        InnerProductSpace.polyKelvinTransform m g := by
      filter_upwards [eventually_ne_nhds hx,
        hcont.eventually (hu.eventually (coe_natCast_ne_top_enat _))] with y hy huy
      exact laplacian_polyKelvinTransform_succ m hy
        (huy.of_le (by simpa using natCast_le_natCast_top (a := 2) (b := 2 * (m + 1)) (by omega)))
    have hΔu : ContDiffAt ℝ (2 * m : ℕ) (Δ u) (ι x) :=
      hu.laplacian (by simpa using
        natCast_add_le_natCast (a := 2 * m) (b := 2) (c := 2 * (m + 1)) (by omega))
    have hEu : ContDiffAt ℝ (2 * m : ℕ) (InnerProductSpace.eulerOp u) (ι x) :=
      ContDiffAt.eulerOp hu (by
        simpa using natCast_add_le_natCast (a := 2 * m) (b := 1) (c := 2 * (m + 1)) (by omega))
    have hu2m : ContDiffAt ℝ (2 * m : ℕ) u (ι x) := hu.of_le (natCast_le_natCast_top (by omega))
    have hg : ContDiffAt ℝ (2 * m : ℕ) g (ι x) :=
      (((contDiff_norm_sq ℝ).contDiffAt.smul hΔu).sub (hEu.const_smul _)).add (hu2m.const_smul _)
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [iteratedLaplacian_succ', (iteratedLaplacian_congr_nhds m hstep).eq_of_nhds,
      ih hg, iteratedLaplacian_kelvin_inner m hu, norm_inversion_zero_one, smul_smul]
    congr 1
    rw [inv_pow, ← Real.rpow_two, ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
    congr 1; push_cast; ring

/-- Forward punctured polyharmonicity preservation under `polyKelvinTransform`: if $u$ is
$m$-polyharmonic at $\mathrm{inversion}(0, 1)(x)$ ($x \neq 0$), then $\mathcal{K}_m[u]$ is
$m$-polyharmonic at $x$. -/
theorem PolyharmonicAt.polyKelvinTransform {m : ℕ} {u : E → F} {x : E}
    (hu : PolyharmonicAt m u (inversion (0 : E) 1 x)) (hx : x ≠ 0) :
    PolyharmonicAt m (polyKelvinTransform m u) x := by
  rw [polyharmonicAt_def]
  refine ⟨ContDiffAt.polyKelvinTransform hu.contDiffAt m hx, ?_⟩
  have hcont : ContinuousAt (inversion (0 : E) 1) x :=
    continuousAt_const.inversion continuousAt_const continuousAt_id hx
  filter_upwards [eventually_ne_nhds hx, hcont.eventually hu.eventually] with y hy huy
  rw [ContDiffAt.iteratedLaplacian_polyKelvinTransform huy.contDiffAt hy,
    huy.iteratedLaplacian_eq_zero, smul_zero, Pi.zero_apply]

/-- **Pointwise punctured polyharmonicity equivalence**: for every $m \in \mathbb{N}$ and
$x \neq 0$, $\mathcal{K}_m[u]$ is $m$-polyharmonic at $x$ if and only if $u$ is $m$-polyharmonic
at $\mathrm{inversion}(0, 1)(x)$. -/
theorem polyharmonicAt_polyKelvinTransform_iff {m : ℕ} {u : E → F} {x : E} (hx : x ≠ 0) :
    PolyharmonicAt m (polyKelvinTransform m u) x ↔
      PolyharmonicAt m u (inversion (0 : E) 1 x) := by
  refine ⟨fun hK ↦ ?_, fun hu ↦ PolyharmonicAt.polyKelvinTransform hu hx⟩
  have hι0 : inversion (0 : E) 1 x ≠ 0 := by simp [hx]
  have hKK : PolyharmonicAt m (polyKelvinTransform m (polyKelvinTransform m u))
      (inversion (0 : E) 1 x) := by
    refine PolyharmonicAt.polyKelvinTransform ?_ hι0
    rwa [inversion_inversion (0 : E) one_ne_zero x]
  have heq : polyKelvinTransform m (polyKelvinTransform m u) =ᶠ[𝓝 (inversion (0 : E) 1 x)] u := by
    filter_upwards [eventually_ne_nhds hι0] with y hy
    exact polyKelvinTransform_polyKelvinTransform_of_ne_zero m u hy
  exact (polyharmonicAt_congr_nhds heq).mp hKK

/-- **Set-level punctured polyharmonicity equivalence**: for any $s \subseteq E \setminus \{0\}$,
$\mathcal{K}_m[u]$ is $m$-polyharmonic on a neighborhood of $s$ if and only if $u$ is
$m$-polyharmonic on a neighborhood of $\mathrm{inversion}(0, 1)'' s$. -/
theorem polyharmonicOnNhd_polyKelvinTransform_iff_image {m : ℕ} {u : E → F} {s : Set E}
    (hs : s ⊆ ({0}ᶜ : Set E)) :
    PolyharmonicOnNhd m (polyKelvinTransform m u) s ↔
      PolyharmonicOnNhd m u (inversion (0 : E) 1 '' s) := by
  constructor
  · rintro hK _ ⟨x, hx, rfl⟩
    exact (polyharmonicAt_polyKelvinTransform_iff (hs hx)).mp (hK x hx)
  · intro hu x hx
    exact (polyharmonicAt_polyKelvinTransform_iff (hs hx)).mpr (hu _ (mem_image_of_mem _ hx))

/-- **Shifted and scaled polyharmonic Kelvin invariance**: for any center $z \in E$, nonzero scale
$R \neq 0$, and $x \neq z$, if $h$ is $m$-polyharmonic at $z + (R / \|x - z\|^2) \bullet (x - z)$,
then $y \mapsto \|y - z\|^{2m - \dim_{\mathbb{R}} E} \bullet
h(z + (R / \|y - z\|^2) \bullet (y - z))$ is $m$-polyharmonic at $x$. -/
theorem polyharmonicAt_shifted_polyKelvinTransform {m : ℕ} {h : E → F} {z x : E} {R : ℝ}
    (hR : R ≠ 0) (hx : x ≠ z)
    (hh : PolyharmonicAt m h (z + (R / ‖x - z‖ ^ 2) • (x - z))) :
    PolyharmonicAt m
      (fun y ↦ ‖y - z‖ ^ (2 * (m : ℝ) - (Module.finrank ℝ E : ℝ)) •
        h (z + (R / ‖y - z‖ ^ 2) • (y - z))) x := by
  have hxz : x - z ≠ 0 := sub_ne_zero.mpr hx
  have hinv_eq : ∀ w : E, z + (R / ‖w‖ ^ 2) • w = R • inversion (0 : E) 1 w + z := fun w ↦ by
    rw [add_comm, inversion]
    simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, dist_zero_right, smul_smul,
      div_eq_mul_inv, one_mul, inv_pow]
  let u : E → F := fun w ↦ h (R • w + z)
  have hu : PolyharmonicAt m u (inversion (0 : E) 1 (x - z)) := by
    change PolyharmonicAt m (fun w ↦ (fun t ↦ h (t + z)) (R • w)) (inversion (0 : E) 1 (x - z))
    rw [polyharmonicAt_comp_smul_right_iff (f := fun t ↦ h (t + z)) hR,
      polyharmonicAt_comp_add_right_iff, ← hinv_eq (x - z)]
    exact hh
  have hK : PolyharmonicAt m (polyKelvinTransform m u) (x + -z) := by
    simpa [sub_eq_add_neg] using PolyharmonicAt.polyKelvinTransform hu hxz
  have hshift : PolyharmonicAt m (fun y ↦ polyKelvinTransform m u (y + -z)) x :=
    polyharmonicAt_comp_add_right_iff.mpr hK
  refine (polyharmonicAt_congr_nhds ?_).mp hshift
  filter_upwards [eventually_ne_nhds hx] with y hy
  have hyz : y - z ≠ 0 := sub_ne_zero.mpr hy
  rw [← sub_eq_add_neg, polyKelvinTransform_of_ne_zero m u hyz]
  dsimp [u]
  rw [hinv_eq (y - z)]

end PolyKelvinLaplacian

/-! ### 4. Polynomial-Degree Polyharmonicity via Vanishing `iteratedFDeriv` -/

section IteratedFDerivZero

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Monotonicity of vanishing `iteratedFDeriv`: if the $d_1$-th iterated derivative of $f$
vanishes identically and $d_1 \le d_2$, then the $d_2$-th iterated derivative also vanishes. -/
theorem iteratedFDeriv_eq_zero_of_le {f : E → F} {d₁ d₂ : ℕ}
    (hf : iteratedFDeriv ℝ d₁ f = 0) (hd : d₁ ≤ d₂) :
    iteratedFDeriv ℝ d₂ f = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [← Nat.add_assoc, iteratedFDeriv_succ_eq_comp_left, ih]
    ext x m; simp

/-- Every constant function has vanishing $d$-th iterated derivative for all $d \ge 1$. -/
theorem iteratedFDeriv_const_eq_zero (c : F) {d : ℕ} (hd : 1 ≤ d) :
    iteratedFDeriv ℝ d (fun _ : E ↦ c) = 0 :=
  iteratedFDeriv_const_of_ne (Nat.one_le_iff_ne_zero.mp hd) c

/-- Every continuous $\mathbb{R}$-linear map has vanishing $d$-th iterated derivative for all
$d \ge 2$. -/
theorem iteratedFDeriv_clm_eq_zero (L : E →L[ℝ] F) {d : ℕ} (hd : 2 ≤ d) :
    iteratedFDeriv ℝ d (⇑L) = 0 := by
  refine iteratedFDeriv_eq_zero_of_le ?_ hd
  ext x m
  rw [iteratedFDeriv_two_apply, show fderiv ℝ (⇑L) = fun _ ↦ L from funext fun _ ↦ L.fderiv,
    fderiv_const_apply]
  simp

/-- Sums of smooth maps annihilated by `iteratedFDeriv ℝ d` are annihilated by
`iteratedFDeriv ℝ d`. -/
theorem iteratedFDeriv_add_eq_zero {d : ℕ} {f g : E → F} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hf0 : iteratedFDeriv ℝ d f = 0) (hg0 : iteratedFDeriv ℝ d g = 0) :
    iteratedFDeriv ℝ d (f + g) = 0 := by
  rw [iteratedFDeriv_add (hf.of_le (natCast_le_infty d)) (hg.of_le (natCast_le_infty d)),
    hf0, hg0, add_zero]

/-- Differences of smooth maps annihilated by `iteratedFDeriv ℝ d` are annihilated by
`iteratedFDeriv ℝ d`. -/
theorem iteratedFDeriv_sub_eq_zero {d : ℕ} {f g : E → F} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hf0 : iteratedFDeriv ℝ d f = 0) (hg0 : iteratedFDeriv ℝ d g = 0) :
    iteratedFDeriv ℝ d (f - g) = 0 := by
  rw [iteratedFDeriv_sub (hf.of_le (natCast_le_infty d)) (hg.of_le (natCast_le_infty d)),
    hf0, hg0, sub_zero]

/-- Scalar multiples of smooth maps annihilated by `iteratedFDeriv ℝ d` are annihilated by
`iteratedFDeriv ℝ d`. -/
theorem iteratedFDeriv_smul_eq_zero {d : ℕ} (c : ℝ) {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hf0 : iteratedFDeriv ℝ d f = 0) :
    iteratedFDeriv ℝ d (c • f) = 0 := by
  ext x m
  rw [iteratedFDeriv_const_smul_apply (hf.of_le (natCast_le_infty d)).contDiffAt, hf0]
  simp

/-- **Leibniz degree bound for vanishing `iteratedFDeriv`**: if $f$ and $g$ are smooth with
`iteratedFDeriv ℝ a f = 0` ($1 \le a$) and `iteratedFDeriv ℝ b g = 0` ($1 \le b$), then
`iteratedFDeriv ℝ (a + b - 1) (f * g) = 0`. -/
theorem iteratedFDeriv_mul_eq_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {a b : ℕ} {f g : E → A} (ha : 1 ≤ a) (hb : 1 ≤ b) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hf0 : iteratedFDeriv ℝ a f = 0) (hg0 : iteratedFDeriv ℝ b g = 0) :
    iteratedFDeriv ℝ (a + b - 1) (f * g) = 0 := by
  funext x
  rw [Pi.zero_apply, ← norm_le_zero_iff]
  refine (norm_iteratedFDeriv_mul_le hf hg x (natCast_le_infty _)).trans ?_
  have hsum : ∑ i ∈ Finset.range (a + b - 1 + 1),
      ((a + b - 1).choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (a + b - 1 - i) g x‖ = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : a ≤ i
    · have h0 := congrFun (iteratedFDeriv_eq_zero_of_le hf0 hi) x
      simp [h0]
    · have hle : b ≤ a + b - 1 - i := by
        have hi' : i + 1 ≤ a := Nat.lt_of_not_ge hi
        have hsum_le : b + i ≤ a + b - 1 := by
          have := Nat.add_le_add_right hi' b
          omega
        exact Nat.le_sub_of_add_le hsum_le
      have h0 := congrFun (iteratedFDeriv_eq_zero_of_le hg0 hle) x
      simp [h0]
  exact hsum.le

/-- **Finite product of quadratic-degree smooth factors**: a product of `s.card` smooth functions
each annihilated by `iteratedFDeriv ℝ 3` is annihilated by `iteratedFDeriv ℝ (2 * s.card + 1)`. -/
theorem iteratedFDeriv_finset_prod_eq_zero {ι : Type*} {A : Type*}
    [NormedCommRing A] [NormedAlgebra ℝ A] {s : Finset ι} {f : ι → E → A}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (hf0 : ∀ i ∈ s, iteratedFDeriv ℝ 3 (f i) = 0) :
    iteratedFDeriv ℝ (2 * s.card + 1) (fun x ↦ ∏ i ∈ s, f i x) = 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty]
    exact iteratedFDeriv_const_of_ne one_ne_zero (1 : A)
  | @insert a t ha ih =>
    have hfa : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, ContDiff ℝ ∞ (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa0 : iteratedFDeriv ℝ 3 (f a) = 0 := hf0 a (Finset.mem_insert_self a t)
    have hft0 : ∀ i ∈ t, iteratedFDeriv ℝ 3 (f i) = 0 :=
      fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hmul := iteratedFDeriv_mul_eq_zero (a := 3) (b := 2 * t.card + 1)
      (by omega) (by omega) hfa (contDiff_prod hft) hfa0 (ih hft hft0)
    have hdeg : 2 * (insert a t).card + 1 = 3 + (2 * t.card + 1) - 1 := by
      rw [Finset.card_insert_of_notMem ha]; omega
    have hfun : (fun x ↦ ∏ i ∈ insert a t, f i x) = f a * (fun x ↦ ∏ i ∈ t, f i x) := by
      funext x; rw [Finset.prod_insert ha, Pi.mul_apply]
    rw [hdeg, hfun]; exact hmul

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every real inner-product functional `x ↦ ⟪a, x⟫_ℝ` has vanishing $d$-th iterated derivative
for all $d \ge 2$. -/
theorem iteratedFDeriv_inner_left_eq_zero (a : E) {d : ℕ} (hd : 2 ≤ d) :
    iteratedFDeriv ℝ d (fun x : E ↦ ⟪a, x⟫_ℝ) = 0 :=
  iteratedFDeriv_clm_eq_zero (innerSL ℝ a) hd

/-- The squared norm `x ↦ ‖x‖ ^ 2` has vanishing $d$-th iterated derivative for all $d \ge 3$. -/
theorem iteratedFDeriv_norm_sq_eq_zero {d : ℕ} (hd : 3 ≤ d) :
    iteratedFDeriv ℝ d (fun x : E ↦ ‖x‖ ^ 2) = 0 := by
  refine iteratedFDeriv_eq_zero_of_le ?_ hd
  funext x
  rw [Pi.zero_apply, ← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, fderiv_norm_sq]
  have hclm : ((2 : ℕ) • ⇑(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) =
      ⇑((2 : ℕ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) := rfl
  rw [hclm, iteratedFDeriv_clm_eq_zero _ le_rfl]
  simp

end InnerProduct

section PolyharmonicDegree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Applying the Laplacian reduces the vanishing order of `iteratedFDeriv` by two. -/
private lemma iteratedFDeriv_laplacian_eq_zero {d : ℕ} {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hf0 : iteratedFDeriv ℝ (d + 2) f = 0) :
    iteratedFDeriv ℝ d (Δ f) = 0 := by
  have hD2_cd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hΔ : Δ f = TauCeti.traceL ∘ fderiv ℝ (fderiv ℝ f) := funext (TauCeti.laplacian_eq_traceL f)
  funext x
  have h0 : iteratedFDeriv ℝ d (fderiv ℝ (fderiv ℝ f)) x = 0 := by
    rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv, hf0]
    simp
  rw [Pi.zero_apply, hΔ,
    TauCeti.traceL.iteratedFDeriv_comp_left (hD2_cd.of_le (natCast_le_infty d)).contDiffAt le_rfl,
    h0]
  ext m; simp

/-- **Polynomial-degree polyharmonicity**: every smooth map $f : E \to F$ whose $(2m)$-th iterated
Fréchet derivative vanishes identically is globally $m$-polyharmonic on $E$. -/
theorem polyharmonicOnNhd_of_iteratedFDeriv_eq_zero {m : ℕ} {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hf0 : iteratedFDeriv ℝ (2 * m) f = 0) :
    PolyharmonicOnNhd m f Set.univ := by
  have hlap : ∀ (k : ℕ) (g : E → F), ContDiff ℝ ∞ g → iteratedFDeriv ℝ (2 * k) g = 0 →
      iteratedLaplacian k g = 0 := by
    intro k
    induction k with
    | zero =>
      intro g _ hg0
      funext x
      rw [iteratedLaplacian_zero, Pi.zero_apply, ← norm_eq_zero,
        ← norm_iteratedFDeriv_zero (𝕜 := ℝ), hg0]
      simp
    | succ k ih =>
      intro g hg hg0
      have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2] at hg0
      rw [iteratedLaplacian_succ']
      exact ih (Δ g) (hg.laplacian (by simp)) (iteratedFDeriv_laplacian_eq_zero hg hg0)
  intro x _
  rw [polyharmonicAt_def]
  exact ⟨(hf.of_le (natCast_le_infty (2 * m))).contDiffAt, EventuallyEq.of_eq (hlap m f hf hf0)⟩

end PolyharmonicDegree

end IteratedFDerivZero

/-! ### 5. Non-Vacuity and Separation Witnesses on Three-Dimensional Euclidean Space -/

section Witnesses

/-- **Positive non-vacuity witness on $\mathbb{R}^3$**: the order-$2$ polyharmonic Kelvin transform
of the constant function $1$ on `EuclideanSpace ℝ (Fin 3)` equals $\|x\|$ away from the origin, is
biharmonic ($2$-polyharmonic) on $\{0\}^c$, and is nonconstant. -/
theorem exists_nonconst_polyharmonicOnNhd_two_polyKelvinTransform_compl_zero :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      PolyharmonicOnNhd 2 (polyKelvinTransform 2 u) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ∃ x y : EuclideanSpace ℝ (Fin 3), x ≠ 0 ∧ y ≠ 0 ∧
        polyKelvinTransform 2 u x ≠ polyKelvinTransform 2 u y := by
  refine ⟨fun _ ↦ 1, ?_, EuclideanSpace.single 0 1, EuclideanSpace.single 0 2, ?_, ?_, ?_⟩
  · rw [polyharmonicOnNhd_polyKelvinTransform_iff_image Subset.rfl]
    exact polyharmonicOnNhd_const (by norm_num) 1
  · intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    norm_num at this
  · intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    norm_num at this
  · have he1 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simp [PiLp.norm_single]
    have he2 : ‖(EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 2 := by
      simp [PiLp.norm_single]
    have hne2 : (EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [he2]; norm_num)
    rw [polyKelvinTransform_of_norm_eq_one 2 _ he1, polyKelvinTransform_of_ne_zero 2 _ hne2, he2,
      finrank_euclideanSpace_fin]
    norm_num

/-- **Negative separation witness on $\mathbb{R}^3$**: the smooth radial quartic $u(x) = \|x\|^4$
on `EuclideanSpace ℝ (Fin 3)` satisfies $\Delta^2 u = 120 \neq 0$ everywhere, so at every nonzero
point $x \in \mathbb{R}^3 \setminus \{0\}$ neither $u$ nor $\mathcal{K}_2[u]$ is biharmonic. -/
theorem exists_contDiff_not_polyharmonicAt_two_and_not_polyKelvinTransform :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ u ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
        ¬ PolyharmonicAt 2 u x ∧ ¬ PolyharmonicAt 2 (polyKelvinTransform 2 u) x := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 4) = fun x ↦ (‖x‖ ^ 2) ^ 2 := by
    funext x; ring
  have hcd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 4) := by
    rw [hfun]; exact (contDiff_norm_sq ℝ).pow 2
  have hΔ1 : Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 4) =
      fun y : EuclideanSpace ℝ (Fin 3) ↦ 20 * ‖y‖ ^ 2 := by
    funext y
    have hρ : ContDiff ℝ 2 (fun t : ℝ ↦ t ^ 2) := contDiff_id.pow 2
    have hd1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t := funext fun t ↦ by simp
    have hd2 : deriv (deriv (fun t : ℝ ↦ t ^ 2)) = fun _ ↦ (2 : ℝ) := by
      rw [hd1]; exact funext fun t ↦ by simp
    rw [hfun, show (fun z : EuclideanSpace ℝ (Fin 3) ↦ (‖z‖ ^ 2) ^ 2) =
      fun z ↦ (fun t : ℝ ↦ t ^ 2) (‖z‖ ^ 2) from rfl, hρ.laplacian_comp_norm_sq, hd2, hd1,
      finrank_euclideanSpace_fin]
    norm_num; ring
  have hΔ2 : iteratedLaplacian 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 4) =
      fun _ ↦ (120 : ℝ) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedLaplacian_succ', hΔ1, iteratedLaplacian_one]
    funext y
    have hsmul : (fun z : EuclideanSpace ℝ (Fin 3) ↦ 20 * ‖z‖ ^ 2) =
        (20 : ℝ) • (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2) := rfl
    rw [hsmul, laplacian_smul (20 : ℝ) (contDiff_norm_sq ℝ).contDiffAt, TauCeti.laplacian_norm_sq,
      finrank_euclideanSpace_fin]
    norm_num
  refine ⟨fun x ↦ ‖x‖ ^ 4, hcd, fun x hx ↦ ?_⟩
  have hnot : ∀ z : EuclideanSpace ℝ (Fin 3), ¬ PolyharmonicAt 2 (fun y ↦ ‖y‖ ^ 4) z := by
    intro z hz
    have h0 : iteratedLaplacian 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 4) z = 0 :=
      hz.iteratedLaplacian_eq_zero
    rw [hΔ2] at h0; norm_num at h0
  exact ⟨hnot x, fun hK ↦ hnot _ ((polyharmonicAt_polyKelvinTransform_iff hx).mp hK)⟩

end Witnesses

end PaperLib.InnerProductSpace
