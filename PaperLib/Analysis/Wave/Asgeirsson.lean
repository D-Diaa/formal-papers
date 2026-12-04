module

public import PaperLib.Analysis.Wave.SphericalMean
public import PaperLib.MeasureTheory.Integral.SphereSlice

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Geometry.Euclidean.Circle
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Asgeirsson's Mean Value Theorem on Two-Plane Pairs

This module proves Asgeirsson's mean value theorem for ultrahyperbolic equations
`Δ_x u(x, y) = Δ_y u(x, y)` on product inner product spaces `E₁ × E₂`:

1. **Iterated spherical means and 3D Asgeirsson theorem** (`PDE.iteratedSphericalMean`,
   `PDE.sphericalMean_fst_eq_snd_of_finrank_three`): when `dim_ℝ V₁ = 3` and `dim_ℝ V₂ = 3`,
   the rescaled iterated mean `N(r, s) := (r * s) • iteratedSphericalMean u r s x y` solves
   the 1D wave equation `∂_r² N = ∂_s² N` by the 3D Darboux factorization; integrating
   `τ ↦ (∂_r N + ∂_s N)(R - τ, τ)` from `0` to `R` yields `M₁(R) = M₂(R)` for all `R : ℝ`.
2. **Cylinder lift and 3D-to-2D Abel identity** (`PDE.laplacian_comp_euclideanDropLast`,
   `PDE.smul_sphericalMean_comp_euclideanDropLast`): lifting `2`-dimensional functions to
   `EuclideanSpace ℝ (Fin 3)` via `MeasureTheory.euclideanDropLast 2` preserves the Laplacian
   unconditionally and transforms the 3D spherical mean into an Abel integral of the 2D
   spherical mean.
3. **Abel integral uniqueness and 2D Asgeirsson theorem**
   (`PDE.eq_zero_of_abel_integral_eq_zero`,
   `PDE.sphericalMean_fst_eq_snd_of_finrank_two`): inverting the Abel transform via
   Bochner Fubini on `0 < ρ < r < t` and the fundamental theorem of calculus proves Asgeirsson's
   theorem on arbitrary `2`-dimensional real inner product spaces `E₁, E₂`.
4. **Circle interval-integral representation and 4D coordinate Asgeirsson theorem**
   (`PDE.sphericalMean_finTwo_eq_intervalIntegral`,
   `PDE.intervalIntegral_asgeirsson_finFour`): bridging `volume.toSphere` on `ℝ²` to
   `[0, 2π]` via `TauCeti.circleSphereHomeomorph` and `AddCircle.haarAddCircle` yields the
   classical coordinate circle-average theorem for `u_{00} + u_{11} - u_{22} - u_{33} = 0`,
   verified with quadratic positive and non-ultrahyperbolic sharpness witnesses.

## Main declarations

* `PDE.iteratedSphericalMean`, `PDE.iteratedSphericalMean_def`,
  `PDE.iteratedSphericalMean_zero_left`, `PDE.iteratedSphericalMean_zero_right`
* `PDE.sphericalMean_fst_eq_snd_of_finrank_three`
* `PDE.laplacian_comp_euclideanDropLast`, `PDE.smul_sphericalMean_comp_euclideanDropLast`
* `PDE.eq_zero_of_abel_integral_eq_zero`, `PDE.sphericalMean_fst_eq_snd_of_finrank_two`
* `PDE.sphericalMean_finTwo_eq_intervalIntegral`, `PDE.intervalIntegral_asgeirsson_finFour`
* `PDE.asgeirsson_witness_finFour_quad`, `PDE.asgeirsson_counterexample_non_ultrahyperbolic`
-/

@[expose] public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology TauCeti
open scoped ContDiff ENNReal Real

namespace PDE

/-! ### Iterated spherical means and the 3D Asgeirsson theorem -/

section IteratedMean

variable {E₁ E₂ F : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **iterated spherical mean** of `u : E₁ × E₂ → F` at radii `(r, s)` centered at
`(x, y) : E₁ × E₂`: first averaging in the second variable over `sphere (0 : E₂) 1` at radius
`s`, then averaging the resulting function of `z : E₁` over `sphere (0 : E₁) 1` at radius `r`. -/
def iteratedSphericalMean (u : E₁ × E₂ → F) (r s : ℝ) (x : E₁) (y : E₂) : F :=
  sphericalMean (fun z ↦ sphericalMean (fun w ↦ u (z, w)) s y) r x

/-- Definitional unfolding of `PDE.iteratedSphericalMean`. -/
theorem iteratedSphericalMean_def (u : E₁ × E₂ → F) (r s : ℝ) (x : E₁) (y : E₂) :
    iteratedSphericalMean u r s x y =
      sphericalMean (fun z ↦ sphericalMean (fun w ↦ u (z, w)) s y) r x := by
  rfl

/-- Evaluating `iteratedSphericalMean` at left radius `0` collapses to the inner spherical mean in
the second variable. -/
@[simp, grind =]
theorem iteratedSphericalMean_zero_left [Nontrivial E₁] [CompleteSpace F]
    (u : E₁ × E₂ → F) (s : ℝ) (x : E₁) (y : E₂) :
    iteratedSphericalMean u 0 s x y = sphericalMean (fun w ↦ u (x, w)) s y := by
  rw [iteratedSphericalMean_def, sphericalMean_zero_radius]

/-- Evaluating `iteratedSphericalMean` at right radius `0` collapses to the outer spherical mean in
the first variable. -/
@[simp, grind =]
theorem iteratedSphericalMean_zero_right [Nontrivial E₂] [CompleteSpace F]
    (u : E₁ × E₂ → F) (r : ℝ) (x : E₁) (y : E₂) :
    iteratedSphericalMean u r 0 x y = sphericalMean (fun z ↦ u (z, y)) r x := by
  simp only [iteratedSphericalMean_def, sphericalMean_zero_radius]

end IteratedMean

section ThreeDimAsgeirsson

variable {V₁ V₂ F : Type*}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [MeasurableSpace V₁] [BorelSpace V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [MeasurableSpace V₂] [BorelSpace V₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
private lemma integrable_sphere_prod {u : V₁ × V₂ → F} (hu : Continuous u)
    (r s : ℝ) (x : V₁) (y : V₂) :
    Integrable (fun q : sphere (0 : V₁) 1 × sphere (0 : V₂) 1 ↦
        u (x + r • (q.1 : V₁), y + s • (q.2 : V₂)))
      ((volume : Measure V₁).toSphere.prod (volume : Measure V₂).toSphere) :=
  (hu.comp ((continuous_const.add (continuous_const.smul
    (continuous_subtype_val.comp continuous_fst))).prodMk
    (continuous_const.add (continuous_const.smul
      (continuous_subtype_val.comp continuous_snd))))).integrable_of_hasCompactSupport
    (.of_compactSpace _)

private lemma iteratedSphericalMean_eq_prod_integral_of_continuous {u : V₁ × V₂ → F}
    (hu : Continuous u) (r s : ℝ) (x : V₁) (y : V₂) :
    iteratedSphericalMean u r s x y =
      (((volume : Measure V₁).toSphere.real univ)⁻¹ *
          ((volume : Measure V₂).toSphere.real univ)⁻¹) •
        ∫ q : sphere (0 : V₁) 1 × sphere (0 : V₂) 1,
          u (x + r • (q.1 : V₁), y + s • (q.2 : V₂))
          ∂((volume : Measure V₁).toSphere.prod (volume : Measure V₂).toSphere) := by
  rw [iteratedSphericalMean_def, sphericalMean_eq_integral]
  simp_rw [sphericalMean_eq_integral, MeasureTheory.integral_smul]
  rw [smul_smul, integral_prod _ (integrable_sphere_prod hu r s x y)]

private lemma iteratedSphericalMean_swap_of_continuous {u : V₁ × V₂ → F} (hu : Continuous u)
    (r s : ℝ) (x : V₁) (y : V₂) :
    iteratedSphericalMean u r s x y =
      sphericalMean (fun w ↦ sphericalMean (fun z ↦ u (z, w)) r x) s y := by
  rw [iteratedSphericalMean_eq_prod_integral_of_continuous hu,
    integral_prod_symm _ (integrable_sphere_prod hu r s x y), sphericalMean_eq_integral]
  simp_rw [sphericalMean_eq_integral, MeasureTheory.integral_smul]
  rw [smul_smul, mul_comm]

private lemma contDiff_iteratedSphericalMean_radii {k : ℕ∞} {u : V₁ × V₂ → F}
    (hu : ContDiff ℝ k u) (x : V₁) (y : V₂) :
    ContDiff ℝ k (fun p : ℝ × ℝ ↦ iteratedSphericalMean u p.1 p.2 x y) := by
  have hF : ContDiffOn ℝ k (fun q : (ℝ × ℝ) × (V₁ × V₂) ↦
      u (x + q.1.1 • q.2.1, y + q.1.2 • q.2.2)) univ :=
    (hu.comp ((contDiff_const.add ((contDiff_fst.comp contDiff_fst).smul
      (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_const.add ((contDiff_snd.comp contDiff_fst).smul
        (contDiff_snd.comp contDiff_snd))))).contDiffOn
  have hint := contDiffOn_integral_smul_of_contDiffOn (n := k)
    (μ := (volume : Measure V₁).toSphere.prod (volume : Measure V₂).toSphere)
    (g := fun _ ↦ (1 : ℝ))
    (ι := fun q : sphere (0 : V₁) 1 × sphere (0 : V₂) 1 ↦ ((q.1 : V₁), (q.2 : V₂)))
    (integrable_const (1 : ℝ))
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
    isOpen_univ hF (U := univ) (fun _ _ _ ↦ mem_univ _)
  have hfun : (fun p : ℝ × ℝ ↦ iteratedSphericalMean u p.1 p.2 x y) =
      (((volume : Measure V₁).toSphere.real univ)⁻¹ *
          ((volume : Measure V₂).toSphere.real univ)⁻¹) •
        fun p : ℝ × ℝ ↦ ∫ q : sphere (0 : V₁) 1 × sphere (0 : V₂) 1,
          (1 : ℝ) • u (x + p.1 • (q.1 : V₁), y + p.2 • (q.2 : V₂))
          ∂((volume : Measure V₁).toSphere.prod (volume : Measure V₂).toSphere) :=
    funext fun p ↦ by
      simp only [one_smul]
      exact iteratedSphericalMean_eq_prod_integral_of_continuous hu.continuous p.1 p.2 x y
  rw [hfun]
  exact (contDiffOn_univ.mp hint).const_smul _

omit [FiniteDimensional ℝ V₁] [MeasurableSpace V₁] [BorelSpace V₁] in
private lemma contDiff_sphericalMean_snd_slice {u : V₁ × V₂ → F} (hu : ContDiff ℝ 2 u)
    (s : ℝ) (y : V₂) :
    ContDiff ℝ 2 (fun z : V₁ ↦ sphericalMean (fun w ↦ u (z, w)) s y) := by
  have hF : ContDiffOn ℝ 2 (fun q : V₁ × V₂ ↦ u (q.1, y + s • q.2)) univ :=
    (hu.comp (contDiff_fst.prodMk
      (contDiff_const.add (contDiff_const.smul contDiff_snd)))).contDiffOn
  have hint := contDiffOn_integral_smul_of_contDiffOn (n := 2)
    (μ := (volume : Measure V₂).toSphere) (g := fun _ ↦ (1 : ℝ))
    (ι := (Subtype.val : sphere (0 : V₂) 1 → V₂)) (integrable_const (1 : ℝ))
    continuous_subtype_val isOpen_univ hF (U := univ) (fun _ _ _ ↦ mem_univ _)
  have hfun : (fun z : V₁ ↦ sphericalMean (fun w ↦ u (z, w)) s y) =
      ((volume : Measure V₂).toSphere.real univ)⁻¹ •
        fun z : V₁ ↦ ∫ θ : sphere (0 : V₂) 1, (1 : ℝ) • u (z, y + s • (θ : V₂))
          ∂(volume : Measure V₂).toSphere :=
    funext fun z ↦ by simp [sphericalMean_eq_integral]
  rw [hfun]
  exact (contDiffOn_univ.mp hint).const_smul _

omit [MeasurableSpace V₁] [BorelSpace V₁] in
private lemma laplacian_sphericalMean_snd_slice [CompleteSpace F] {u : V₁ × V₂ → F}
    (hu : ContDiff ℝ 2 u) (s : ℝ) (y : V₂) (z : V₁) :
    Δ (fun z' ↦ sphericalMean (fun w ↦ u (z', w)) s y) z =
      sphericalMean (fun w ↦ Δ (fun z' ↦ u (z', w)) z) s y := by
  have hF : ContDiffOn ℝ 2 (fun q : V₁ × V₂ ↦ u (q.1, y + s • q.2)) univ :=
    (hu.comp (contDiff_fst.prodMk
      (contDiff_const.add (contDiff_const.smul contDiff_snd)))).contDiffOn
  have hc2 : ContDiff ℝ 2 (fun z' : V₁ ↦ ∫ θ : sphere (0 : V₂) 1, (1 : ℝ) • u (z', y + s • (θ : V₂))
      ∂(volume : Measure V₂).toSphere) :=
    contDiffOn_univ.mp (contDiffOn_integral_smul_of_contDiffOn (n := 2)
      (μ := (volume : Measure V₂).toSphere) (g := fun _ ↦ (1 : ℝ))
      (ι := (Subtype.val : sphere (0 : V₂) 1 → V₂)) (integrable_const (1 : ℝ))
      continuous_subtype_val isOpen_univ hF (U := univ) (fun _ _ _ ↦ mem_univ _))
  have hfun : (fun z' : V₁ ↦ sphericalMean (fun w ↦ u (z', w)) s y) =
      ((volume : Measure V₂).toSphere.real univ)⁻¹ •
        fun z' : V₁ ↦ ∫ θ : sphere (0 : V₂) 1, (1 : ℝ) • u (z', y + s • (θ : V₂))
          ∂(volume : Measure V₂).toSphere :=
    funext fun z' ↦ by simp [sphericalMean_eq_integral]
  rw [hfun, laplacian_smul _ hc2.contDiffAt,
    laplacian_integral_smul_of_contDiffOn (μ := (volume : Measure V₂).toSphere)
      (g := fun _ ↦ (1 : ℝ)) (ι := (Subtype.val : sphere (0 : V₂) 1 → V₂))
      (integrable_const (1 : ℝ)) continuous_subtype_val isOpen_univ hF (fun _ ↦ mem_univ _),
    sphericalMean_eq_integral]
  simp only [one_smul]

omit [MeasurableSpace V₁] [BorelSpace V₁]
  [FiniteDimensional ℝ V₂] [MeasurableSpace V₂] [BorelSpace V₂] in
private lemma continuous_laplacian_fst_slice {u : V₁ × V₂ → F} (hu : ContDiff ℝ 2 u) :
    Continuous (fun p : V₁ × V₂ ↦ Δ (fun z ↦ u (z, p.2)) p.1) := by
  have hsum : (fun p : V₁ × V₂ ↦ Δ (fun z ↦ u (z, p.2)) p.1) =
      fun p : V₁ × V₂ ↦ ∑ i, fderiv ℝ (fderiv ℝ u) p
        (stdOrthonormalBasis ℝ V₁ i, 0) (stdOrthonormalBasis ℝ V₁ i, 0) := by
    ext p
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : fderiv ℝ (fun z ↦ u (z, p.2)) =
        fun z ↦ (fderiv ℝ u (z, p.2)).comp (.inl ℝ V₁ V₂) :=
      funext fun z ↦ fderiv_slice_left (hu.differentiable (by norm_num) (z, p.2))
    have hD : DifferentiableAt ℝ (fderiv ℝ u) p :=
      (hu.fderiv_right (m := 1) one_add_one_eq_two.le).differentiable one_ne_zero p
    have h2 : fderiv ℝ (fderiv ℝ (fun z ↦ u (z, p.2))) p.1 =
        (ContinuousLinearMap.precomp F (.inl ℝ V₁ V₂)).comp
          ((fderiv ℝ (fderiv ℝ u) p).comp (.inl ℝ V₁ V₂)) := by
      rw [h1]
      exact ((ContinuousLinearMap.precomp F (.inl ℝ V₁ V₂)).hasFDerivAt.comp p.1
        (hD.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2))).fderiv
    rw [iteratedFDeriv_two_apply, h2]
    simp
  rw [hsum]
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 1) one_add_one_eq_two.le).continuous_fderiv one_ne_zero
  fun_prop

/-- **Asgeirsson's mean value theorem in dimension `3`.** Let `V₁` and `V₂` be three-dimensional
real inner product spaces, `F` a real Banach space, and `u : V₁ × V₂ → F` a `C²` solution of the
ultrahyperbolic equation `Δ_x u(x, y) = Δ_y u(x, y)` on `V₁ × V₂`. Then for every radius
`r : ℝ` and center `(x, y) : V₁ × V₂`, the spherical mean of `z ↦ u(z, y)` of radius `r` at `x`
equals the spherical mean of `w ↦ u(x, w)` of radius `r` at `y`. -/
theorem sphericalMean_fst_eq_snd_of_finrank_three [CompleteSpace F]
    (hdim₁ : Module.finrank ℝ V₁ = 3) (hdim₂ : Module.finrank ℝ V₂ = 3)
    {u : V₁ × V₂ → F} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x y, Δ (fun z ↦ u (z, y)) x = Δ (fun w ↦ u (x, w)) y)
    (r : ℝ) (x : V₁) (y : V₂) :
    sphericalMean (fun z ↦ u (z, y)) r x = sphericalMean (fun w ↦ u (x, w)) r y := by
  have : Nontrivial V₁ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nontrivial V₂ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  by_cases hr : r = 0
  · subst hr; simp only [sphericalMean_zero_radius]
  let I : ℝ × ℝ → F := fun p ↦ iteratedSphericalMean u p.1 p.2 x y
  let N : ℝ × ℝ → F := fun p ↦ (p.1 * p.2) • I p
  have hI : ContDiff ℝ 2 I := contDiff_iteratedSphericalMean_radii hu x y
  have hN : ContDiff ℝ 2 N := (contDiff_fst.mul contDiff_snd).smul hI
  have hD1 : ContDiff ℝ 1 (fderiv ℝ N) := hN.fderiv_right one_add_one_eq_two.le
  have hD1_diff : Differentiable ℝ (fderiv ℝ N) := hD1.differentiable one_ne_zero
  have hN_wave : ∀ a b : ℝ,
      fderiv ℝ (fderiv ℝ N) (a, b) (1, 0) (1, 0) =
        fderiv ℝ (fderiv ℝ N) (a, b) (0, 1) (0, 1) := by
    intro a b
    have hL_eq : fderiv ℝ (fderiv ℝ N) (a, b) (1, 0) (1, 0) =
        deriv (fun t ↦ deriv (fun c ↦ N (c, b)) t) a := by
      rw [show (fun t ↦ deriv (fun c ↦ N (c, b)) t) = fun t ↦ fderiv ℝ N (t, b) (1, 0) from
        funext fun t ↦ (hasDerivAt_slice_left (hN.differentiable (by norm_num) (t, b))).deriv]
      exact (hasDerivAt_fderiv_apply_fst (hD1_diff (a, b)) (1, 0)).deriv.symm
    have hR_eq : fderiv ℝ (fderiv ℝ N) (a, b) (0, 1) (0, 1) =
        deriv (fun t ↦ deriv (fun c ↦ N (a, c)) t) b := by
      rw [show (fun t ↦ deriv (fun c ↦ N (a, c)) t) = fun t ↦ fderiv ℝ N (a, t) (0, 1) from
        funext fun t ↦ (hasDerivAt_slice_right (hN.differentiable (by norm_num) (a, t))).deriv]
      exact (hasDerivAt_fderiv_apply_snd (hD1_diff (a, b)) (0, 1)).deriv.symm
    let f₁ : V₁ → F := fun z ↦ sphericalMean (fun w ↦ u (z, w)) b y
    have hf₁ : ContDiff ℝ 2 f₁ := contDiff_sphericalMean_snd_slice hu b y
    have hN1_d1 : (fun t ↦ deriv (fun c ↦ N (c, b)) t) =
        b • fun t ↦ deriv (fun c ↦ c • sphericalMean f₁ c x) t := funext fun t ↦ by
      rw [show (fun c ↦ N (c, b)) = fun c ↦ b • (c • sphericalMean f₁ c x) from funext fun c ↦ by
        simp only [N, I, iteratedSphericalMean_def, f₁]; rw [mul_comm c b, mul_smul]]
      exact ((differentiableAt_id.smul (((contDiff_sphericalMean hf₁).comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) t)).hasDerivAt.const_smul
        b).deriv
    have hN1_val : deriv (fun t ↦ deriv (fun c ↦ N (c, b)) t) a =
        (a * b) • sphericalMean (Δ f₁) a x := by
      rw [hN1_d1, ((hasDerivAt_deriv_mul_sphericalMean_three hdim₁ hf₁ x a).const_smul b).deriv,
        smul_smul, mul_comm b a]
    let u' : V₂ × V₁ → F := fun p ↦ u p.swap
    have hu' : ContDiff ℝ 2 u' := hu.comp (contDiff_snd.prodMk contDiff_fst)
    let g₁ : V₂ → F := fun w ↦ sphericalMean (fun z ↦ u' (w, z)) a x
    have hg₁ : ContDiff ℝ 2 g₁ := contDiff_sphericalMean_snd_slice hu' a x
    have hN2_d1 : (fun t ↦ deriv (fun c ↦ N (a, c)) t) =
        a • fun t ↦ deriv (fun c ↦ c • sphericalMean g₁ c y) t := funext fun t ↦ by
      rw [show (fun c ↦ N (a, c)) = fun c ↦ a • (c • sphericalMean g₁ c y) from funext fun c ↦ by
        simp only [N, I, g₁, u']
        rw [iteratedSphericalMean_swap_of_continuous hu.continuous, mul_smul]; rfl]
      exact ((differentiableAt_id.smul (((contDiff_sphericalMean hg₁).comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) t)).hasDerivAt.const_smul
        a).deriv
    have hN2_val : deriv (fun t ↦ deriv (fun c ↦ N (a, c)) t) b =
        (a * b) • sphericalMean (Δ g₁) b y := by
      rw [hN2_d1, ((hasDerivAt_deriv_mul_sphericalMean_three hdim₂ hg₁ y b).const_smul a).deriv,
        smul_smul]
    have hΔ_eq : sphericalMean (Δ f₁) a x = sphericalMean (Δ g₁) b y := by
      have hΔf₁ : Δ f₁ = fun z ↦ sphericalMean (fun w ↦ Δ (fun z' ↦ u (z', w)) z) b y :=
        funext (laplacian_sphericalMean_snd_slice hu b y)
      have hΔg₁ : Δ g₁ = fun w ↦ sphericalMean (fun z ↦ Δ (fun z' ↦ u (z', w)) z) a x := by
        ext w; rw [laplacian_sphericalMean_snd_slice hu' a x]; congr 1; funext z
        exact (hpde z w).symm
      rw [hΔf₁, hΔg₁]
      exact iteratedSphericalMean_swap_of_continuous (continuous_laplacian_fst_slice hu) a b x y
    rw [hL_eq, hR_eq, hN1_val, hN2_val, hΔ_eq]
  let φ : ℝ → F := fun τ ↦ fderiv ℝ N (r - τ, τ) (1, 1)
  have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ 0 τ := fun τ ↦ by
    have hd := hasDerivAt_fderiv_apply_line (p := (r, (0 : ℝ))) (q := ((-1 : ℝ), (1 : ℝ)))
      (s := τ) (by simpa [sub_eq_add_neg] using hD1_diff (r - τ, τ)) ((1 : ℝ), (1 : ℝ))
    have hd' : HasDerivAt φ (fderiv ℝ (fderiv ℝ N) (r - τ, τ) (-1, 1) (1, 1)) τ := by
      simpa [φ, sub_eq_add_neg] using hd
    refine hd'.congr_deriv ?_
    have he1 : ((-1, 1) : ℝ × ℝ) = (0, 1) - (1, 0) := by ext <;> norm_num
    have he2 : ((1, 1) : ℝ × ℝ) = (0, 1) + (1, 0) := by ext <;> norm_num
    have hsymm := (hN.contDiffAt (x := (r - τ, τ))).isSymmSndFDerivAt (by simp) (0, 1) (1, 0)
    rw [he1, he2, map_sub, map_add]
    simp only [sub_apply]
    rw [hN_wave (r - τ) τ, hsymm]
    abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r)
    (fun τ _ ↦ hφ_deriv τ) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftc
  have hφ_eq : φ r = φ 0 := sub_eq_zero.mp hftc.symm
  have hsplit : ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) := by ext <;> simp
  have hφ0 : φ 0 = r • sphericalMean (fun z ↦ u (z, y)) r x := by
    have h1 : fderiv ℝ N (r, 0) (1, 0) = 0 := by
      have hs := (hasDerivAt_slice_left (hN.differentiable (by norm_num) (r, 0))).deriv
      rw [show (fun a : ℝ ↦ N (a, 0)) = 0 from funext fun a ↦ by simp [N], Pi.zero_def,
        deriv_const] at hs
      exact hs.symm
    have h2 : fderiv ℝ N (r, 0) (0, 1) = r • sphericalMean (fun z ↦ u (z, y)) r x := by
      have hsr := (hasDerivAt_slice_right (hN.differentiable (by norm_num) (r, 0))).deriv
      have hIdiff : DifferentiableAt ℝ (fun b ↦ r • I (r, b)) 0 :=
        ((hI.differentiable (by norm_num) (r, 0)).comp (0 : ℝ)
          ((differentiableAt_const r).prodMk differentiableAt_id)).const_smul r
      have hprod : HasDerivAt (fun b ↦ N (r, b)) (r • I (r, 0)) 0 := by
        change HasDerivAt (fun b ↦ (r * b) • I (r, b)) (r • I (r, 0)) 0
        have hfun : (fun b ↦ (r * b) • I (r, b)) = (id : ℝ → ℝ) • fun b ↦ r • I (r, b) :=
          funext fun b ↦ by change (r * b) • I (r, b) = b • r • I (r, b); rw [smul_smul, mul_comm]
        rw [hfun]
        simpa [one_smul, zero_smul, add_zero] using (hasDerivAt_id (0 : ℝ)).smul hIdiff.hasDerivAt
      rw [← hsr, hprod.deriv]
      exact congrArg (r • ·) (iteratedSphericalMean_zero_right u r x y)
    rw [show φ 0 = fderiv ℝ N (r, 0) (1, 1) by simp [φ], hsplit, map_add, h1, h2, zero_add]
  have hφr : φ r = r • sphericalMean (fun w ↦ u (x, w)) r y := by
    have h1 : fderiv ℝ N (0, r) (0, 1) = 0 := by
      have hs := (hasDerivAt_slice_right (hN.differentiable (by norm_num) (0, r))).deriv
      rw [show (fun b : ℝ ↦ N (0, b)) = 0 from funext fun b ↦ by simp [N], Pi.zero_def,
        deriv_const] at hs
      exact hs.symm
    have h2 : fderiv ℝ N (0, r) (1, 0) = r • sphericalMean (fun w ↦ u (x, w)) r y := by
      have hsl := (hasDerivAt_slice_left (hN.differentiable (by norm_num) (0, r))).deriv
      have hIdiff : DifferentiableAt ℝ (fun a ↦ r • I (a, r)) 0 :=
        ((hI.differentiable (by norm_num) (0, r)).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).differentiableAt.prodMk
            (differentiableAt_const r))).const_smul r
      have hprod : HasDerivAt (fun a ↦ N (a, r)) (r • I (0, r)) 0 := by
        change HasDerivAt (fun a ↦ (a * r) • I (a, r)) (r • I (0, r)) 0
        have hfun : (fun a ↦ (a * r) • I (a, r)) = (id : ℝ → ℝ) • fun a ↦ r • I (a, r) :=
          funext fun a ↦ by change (a * r) • I (a, r) = a • r • I (a, r); rw [smul_smul]
        rw [hfun]
        simpa [one_smul, zero_smul, add_zero] using (hasDerivAt_id (0 : ℝ)).smul hIdiff.hasDerivAt
      rw [← hsl, hprod.deriv]
      exact congrArg (r • ·) (iteratedSphericalMean_zero_left u r x y)
    rw [show φ r = fderiv ℝ N (0, r) (1, 1) by simp [φ, sub_self], hsplit, map_add, h1, h2,
      add_zero]
  exact smul_right_injective F hr (hφ0.symm.trans (hφ_eq.symm.trans hφr))

end ThreeDimAsgeirsson

/-! ### Cylinder lift and 3D-to-2D Abel identity -/

section CylinderAbel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def euclideanDropLastCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := euclideanDropLast d
  map_add' x y := by ext i; simp [euclideanDropLast_apply]
  map_smul' c x := by ext i; simp [euclideanDropLast_apply]
  cont := continuous_euclideanDropLast d

private lemma coe_euclideanDropLastCLM (d : ℕ) :
    ⇑(euclideanDropLastCLM d) = euclideanDropLast d := rfl

private def euclideanEmbedInitCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (euclideanSpaceSuccEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
      ℝ).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0))

private lemma euclideanDropLastCLM_comp_embedInit (d : ℕ) :
    (euclideanDropLastCLM d).comp (euclideanEmbedInitCLM d) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext x i
  simp [euclideanDropLastCLM, euclideanEmbedInitCLM, euclideanDropLast_apply]

private lemma fderiv_comp_right_of_rightInverse {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (pMap : E₁ →L[ℝ] E₂) (ι : E₂ →L[ℝ] E₁) (hπι : pMap.comp ι = ContinuousLinearMap.id ℝ E₂)
    (h : E₂ → G) (y : E₁) :
    fderiv ℝ (h ∘ pMap) y = (fderiv ℝ h (pMap y)).comp pMap := by
  by_cases hd : DifferentiableAt ℝ h (pMap y)
  · exact (hd.hasFDerivAt.comp y pMap.hasFDerivAt).fderiv
  · have hnd : ¬ DifferentiableAt ℝ (h ∘ pMap) y := by
      intro hd'
      have hcomp_eq : h = (h ∘ pMap) ∘ fun z ↦ y + ι (z - pMap y) := funext fun z ↦ by
        have hπz : pMap (y + ι (z - pMap y)) = z := by
          rw [map_add, ← ContinuousLinearMap.comp_apply, hπι, ContinuousLinearMap.id_apply,
            add_sub_cancel]
        dsimp only [Function.comp_apply]
        rw [hπz]
      have haff : HasFDerivAt (fun z ↦ y + ι (z - pMap y)) ι (pMap y) := by
        simpa using (ι.hasFDerivAt.comp (pMap y)
          ((hasFDerivAt_id (pMap y)).sub_const (pMap y))).const_add y
      have hd'' : DifferentiableAt ℝ (h ∘ pMap) (y + ι (pMap y - pMap y)) := by
        simpa using hd'
      exact hd (hcomp_eq ▸ hd''.comp (pMap y) haff.differentiableAt)
    simp [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]

private lemma fderiv_comp_left_of_leftInverse {E₁ G₁ G₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (L : G₁ →L[ℝ] G₂) (K : G₂ →L[ℝ] G₁) (hKL : K.comp L = ContinuousLinearMap.id ℝ G₁)
    (g : E₁ → G₁) (x : E₁) :
    fderiv ℝ (L ∘ g) x = L.comp (fderiv ℝ g x) := by
  by_cases hd : DifferentiableAt ℝ g x
  · exact (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  · have hnd : ¬ DifferentiableAt ℝ (L ∘ g) x := by
      intro hd'
      have hcomp_eq : g = K ∘ (L ∘ g) := funext fun z ↦ by
        simp [Function.comp_apply, ← ContinuousLinearMap.comp_apply, hKL]
      exact hd (hcomp_eq ▸ K.differentiableAt.comp x hd')
    simp [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]

/-- **Laplacian invariance under coordinate cylinder lift.** For every `d : ℕ`, every
`f : EuclideanSpace ℝ (Fin d) → F`, and every `w : EuclideanSpace ℝ (Fin (d + 1))`, lifting `f`
along `MeasureTheory.euclideanDropLast d` satisfies
`Δ (f ∘ euclideanDropLast d) w = Δ f (euclideanDropLast d w)` unconditionally. -/
theorem laplacian_comp_euclideanDropLast {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → F)
    (w : EuclideanSpace ℝ (Fin (d + 1))) :
    Δ (f ∘ euclideanDropLast d) w = Δ f (euclideanDropLast d w) := by
  let pMap := euclideanDropLastCLM d
  let ι := euclideanEmbedInitCLM d
  have hπι := euclideanDropLastCLM_comp_embedInit d
  let P : (EuclideanSpace ℝ (Fin d) →L[ℝ] F) →L[ℝ]
      (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] F) := ContinuousLinearMap.precomp F pMap
  let Q : (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] F) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] F) := ContinuousLinearMap.precomp F ι
  have hQP : Q.comp P = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] F) := by
    ext L v
    change (L.comp (euclideanDropLastCLM d)) (euclideanEmbedInitCLM d v) = L v
    rw [ContinuousLinearMap.comp_apply,
      show euclideanDropLastCLM d (euclideanEmbedInitCLM d v) = v from DFunLike.congr_fun hπι v]
  have hf1 : fderiv ℝ (f ∘ pMap) = (⇑P ∘ fderiv ℝ f) ∘ pMap := funext fun y ↦
    fderiv_comp_right_of_rightInverse pMap ι hπι f y
  have hf2 : fderiv ℝ (fderiv ℝ (f ∘ pMap)) w =
      (P.comp (fderiv ℝ (fderiv ℝ f) (pMap w))).comp pMap := by
    rw [hf1, fderiv_comp_right_of_rightInverse pMap ι hπι (⇑P ∘ fderiv ℝ f) w,
      fderiv_comp_left_of_leftInverse P Q hQP (fderiv ℝ f) (pMap w)]
  have hf2_apply : ∀ v : EuclideanSpace ℝ (Fin (d + 1)),
      fderiv ℝ (fderiv ℝ (f ∘ pMap)) w v v =
        fderiv ℝ (fderiv ℝ f) (pMap w) (pMap v) (pMap v) := fun v ↦ by rw [hf2]; rfl
  rw [show f ∘ euclideanDropLast d = f ∘ pMap by rw [coe_euclideanDropLastCLM],
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin (d + 1)) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hf2_apply,
    Fin.sum_univ_castSucc]
  have hlast : pMap (EuclideanSpace.basisFun (Fin (d + 1)) ℝ (Fin.last d)) = 0 := by
    ext i; rw [coe_euclideanDropLastCLM, euclideanDropLast_apply]
    simp [EuclideanSpace.basisFun_apply, Fin.castSucc_ne_last i]
  have hcast : ∀ i : Fin d, pMap (EuclideanSpace.basisFun (Fin (d + 1)) ℝ i.castSucc) =
      EuclideanSpace.basisFun (Fin d) ℝ i := fun i ↦ by
    ext j; rw [coe_euclideanDropLastCLM, euclideanDropLast_apply]
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.castSucc_inj]
  simp only [hlast, map_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcast i, coe_euclideanDropLastCLM]

private lemma abel_sin_cos_integrand_eq {h : ℝ → F} {r : ℝ} (hr : 0 < r)
    {s : ℝ} (hs : s ∈ Ioo 0 (Real.pi / 2)) :
    (-r * Real.sin s) •
        ((r * Real.cos s / Real.sqrt (r ^ 2 - (r * Real.cos s) ^ 2)) • h (r * Real.cos s)) =
      -((r * Real.cos s) • h (r * Real.cos s)) := by
  have hsin_pos : 0 < Real.sin s :=
    Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (by linarith [Real.pi_pos]))
  have hsq : r ^ 2 - (r * Real.cos s) ^ 2 = (r * Real.sin s) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq s]
  rw [hsq, Real.sqrt_sq (by positivity), smul_smul, ← neg_smul]
  congr 1
  field_simp [(mul_pos hr hsin_pos).ne']

/-- **3D-to-2D Abel spherical-mean identity.** For continuous `f : EuclideanSpace ℝ (Fin 2) → F`,
positive radius `r > 0`, and center `w : EuclideanSpace ℝ (Fin 3)`,
`r • sphericalMean (f ∘ euclideanDropLast 2) r w` equals
`∫ ρ in (0 : ℝ)..r, (ρ / Real.sqrt (r ^ 2 - ρ ^ 2)) • sphericalMean f ρ (euclideanDropLast 2 w)`.
-/
theorem smul_sphericalMean_comp_euclideanDropLast {f : EuclideanSpace ℝ (Fin 2) → F}
    (hf : Continuous f) {r : ℝ} (hr : 0 < r) (w : EuclideanSpace ℝ (Fin 3)) :
    r • sphericalMean (f ∘ euclideanDropLast 2) r w =
      ∫ ρ in (0 : ℝ)..r,
        (ρ / Real.sqrt (r ^ 2 - ρ ^ 2)) • sphericalMean f ρ (euclideanDropLast 2 w) := by
  by_cases hF : CompleteSpace F; swap
  · simp [sphericalMean_eq_integral, intervalIntegral,
      MeasureTheory.integral_of_not_completeSpace hF]
  let x := euclideanDropLast 2 w
  let M : ℝ → F := fun ρ ↦ sphericalMean f ρ x
  have hM_cont : Continuous M :=
    (contDiff_sphericalMean (k := 0) (contDiff_zero.mpr hf)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have h_drop_add : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      euclideanDropLast 2 (w + r • (u : EuclideanSpace ℝ (Fin 3))) =
        x + r • euclideanDropLast 2 (u : EuclideanSpace ℝ (Fin 3)) := fun u ↦ by
    ext i; simp [x, euclideanDropLast_apply]
  have h_g_cont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      f (euclideanDropLast 2 (w + r • (u : EuclideanSpace ℝ (Fin 3))))) :=
    hf.comp ((continuous_euclideanDropLast 2).comp
      (continuous_const.add ((continuous_const (y := r)).smul continuous_subtype_val)))
  have hstep1 : r • sphericalMean (f ∘ euclideanDropLast 2) r w =
      ∫ s in (0 : ℝ)..(Real.pi / 2), (r * Real.cos s) • M (r * Real.cos s) := by
    rw [sphericalMean_eq_integral, toSphere_real_univ_fin_three]
    change r • (4 * Real.pi)⁻¹ •
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        f (euclideanDropLast 2 (w + r • (u : EuclideanSpace ℝ (Fin 3))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = _
    rw [integral_toSphere_fin_succ_of_continuous 1 h_g_cont]
    have hinner : ∀ s : ℝ,
        (Real.cos s ^ 1 •
          ∫ η : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            f (euclideanDropLast 2 (w + r • (sphereSlice η s : EuclideanSpace ℝ (Fin 3))))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) =
          (2 * Real.pi) • (Real.cos s • M (r * Real.cos s)) := fun s ↦ by
      have h_arg : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          euclideanDropLast 2 (w + r • (sphereSlice η s : EuclideanSpace ℝ (Fin 3))) =
            x + (r * Real.cos s) • (η : EuclideanSpace ℝ (Fin 2)) := fun η ↦ by
        rw [h_drop_add, euclideanDropLast_sphereSlice, smul_smul]
      simp_rw [h_arg]
      have hM_s : ∫ η : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          f (x + (r * Real.cos s) • (η : EuclideanSpace ℝ (Fin 2)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
          (2 * Real.pi) • M (r * Real.cos s) := by
        have hsm := sphericalMean_eq_integral f (r * Real.cos s) x
        rw [toSphere_real_univ_fin_two] at hsm
        dsimp only [M]
        rw [hsm, smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
      rw [hM_s, pow_one, smul_comm]
    simp_rw [hinner, intervalIntegral.integral_smul, smul_smul]
    rw [show r * ((4 * Real.pi)⁻¹ * (2 * Real.pi)) = r * (2 : ℝ)⁻¹ by
      field_simp [Real.pi_ne_zero]; norm_num]
    have h_even_cont : Continuous (fun s : ℝ ↦ Real.cos s • M (r * Real.cos s)) :=
      Real.continuous_cos.smul (hM_cont.comp (continuous_const.mul Real.continuous_cos))
    have hsplit : (∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s • M (r * Real.cos s)) =
        (∫ s in (-Real.pi / 2)..0, Real.cos s • M (r * Real.cos s)) +
          ∫ s in (0 : ℝ)..(Real.pi / 2), Real.cos s • M (r * Real.cos s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (h_even_cont.intervalIntegrable _ _) (h_even_cont.intervalIntegrable _ _)).symm
    have hneg : (∫ s in (-Real.pi / 2)..0, Real.cos s • M (r * Real.cos s)) =
        ∫ s in (0 : ℝ)..(Real.pi / 2), Real.cos s • M (r * Real.cos s) := by
      have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi / 2)
        (fun s ↦ Real.cos s • M (r * Real.cos s))
      simp only [neg_zero, Real.cos_neg, ← neg_div] at hc
      exact hc.symm
    rw [hsplit, hneg, ← two_smul ℝ, smul_smul, show r * (2 : ℝ)⁻¹ * 2 = r by ring,
      ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [smul_smul]
  rw [hstep1]
  let g : ℝ → F := fun ρ ↦ (ρ / Real.sqrt (r ^ 2 - ρ ^ 2)) • M ρ
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (a := (0 : ℝ)) (b := Real.pi / 2)
    (f := fun s ↦ r * Real.cos s) (f' := fun s ↦ -r * Real.sin s) (g := g)
    (continuous_const.mul Real.continuous_cos).continuousOn
    (fun s _ ↦ ((Real.hasDerivAt_cos s).const_mul r).congr_deriv (by ring))
    (fun s hs ↦ by
      rw [min_eq_left (by positivity : (0 : ℝ) ≤ Real.pi / 2),
        max_eq_right (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hs
      nlinarith [(Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (by linarith [Real.pi_pos]))).le])
  simp only [Real.cos_zero, mul_one, Real.cos_pi_div_two, mul_zero] at hsub
  rw [← neg_inj, ← intervalIntegral.integral_symm 0 r]
  dsimp only [g, M] at hsub ⊢
  rw [← hsub, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr_Ioo_of_le (by positivity) fun s hs ↦
    (abel_sin_cos_integrand_eq (h := M) hr hs).symm

private lemma intervalIntegrable_abel_smul {h : ℝ → F} (hh : Continuous h) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (fun ρ ↦ (ρ / Real.sqrt (r ^ 2 - ρ ^ 2)) • h ρ) volume 0 r := by
  let g : ℝ → F := fun ρ ↦ (ρ / Real.sqrt (r ^ 2 - ρ ^ 2)) • h ρ
  have hiff := intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonpos
    (a := (0 : ℝ)) (b := Real.pi / 2)
    (f := fun s ↦ r * Real.cos s) (f' := fun s ↦ -r * Real.sin s) (g := g)
    (continuous_const.mul Real.continuous_cos).continuousOn
    (fun s _ ↦ ((Real.hasDerivAt_cos s).const_mul r).congr_deriv (by ring))
    (fun s hs ↦ by
      rw [min_eq_left (by positivity : (0 : ℝ) ≤ Real.pi / 2),
        max_eq_right (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hs
      nlinarith [(Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (by linarith [Real.pi_pos]))).le])
  simp only [Real.cos_zero, mul_one, Real.cos_pi_div_two, mul_zero] at hiff
  have hcont_rhs : IntervalIntegrable (fun s : ℝ ↦ -((r * Real.cos s) • h (r * Real.cos s)))
      volume 0 (Real.pi / 2) :=
    (((continuous_const.mul Real.continuous_cos).smul
      (hh.comp (continuous_const.mul Real.continuous_cos))).neg).intervalIntegrable 0 (Real.pi / 2)
  have hcongr : IntervalIntegrable (fun s ↦ (-r * Real.sin s) • (g ∘ fun s ↦ r * Real.cos s) s)
      volume 0 (Real.pi / 2) :=
    hcont_rhs.congr_uIoo fun s hs ↦ by
      rw [uIoo_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hs
      exact (abel_sin_cos_integrand_eq hr hs).symm
  exact (hiff.mp hcongr).symm

end CylinderAbel

/-! ### Abel integral uniqueness and the general 2D Asgeirsson theorem -/

section TwoDimAsgeirsson

private lemma integrableOn_and_integral_abel_kernel {ρ t : ℝ} (hρ : 0 < ρ) (hρt : ρ < t) :
    IntegrableOn (fun r : ℝ ↦ r / (Real.sqrt (t ^ 2 - r ^ 2) * Real.sqrt (r ^ 2 - ρ ^ 2)))
      (Ioc ρ t) ∧
      (∫ r in Ioc ρ t, r / (Real.sqrt (t ^ 2 - r ^ 2) * Real.sqrt (r ^ 2 - ρ ^ 2))) =
        Real.pi / 2 := by
  let g : ℝ → ℝ := fun r ↦ r / (Real.sqrt (t ^ 2 - r ^ 2) * Real.sqrt (r ^ 2 - ρ ^ 2))
  let φ : ℝ → ℝ := fun s ↦ Real.sqrt (ρ ^ 2 + (t ^ 2 - ρ ^ 2) * Real.sin s ^ 2)
  let φ' : ℝ → ℝ := fun s ↦ (t ^ 2 - ρ ^ 2) * Real.sin s * Real.cos s / φ s
  have htdiff : 0 < t ^ 2 - ρ ^ 2 := by nlinarith
  have hpos : ∀ s : ℝ, 0 < ρ ^ 2 + (t ^ 2 - ρ ^ 2) * Real.sin s ^ 2 := fun s ↦ by
    nlinarith [sq_pos_of_pos hρ, sq_nonneg (Real.sin s)]
  have hφ_cont : Continuous φ :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul
      (Real.continuous_sin.pow 2)))
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
    have hinner : HasDerivAt (fun x : ℝ ↦ ρ ^ 2 + (t ^ 2 - ρ ^ 2) * Real.sin x ^ 2)
        (2 * (t ^ 2 - ρ ^ 2) * Real.sin s * Real.cos s) s :=
      (((Real.hasDerivAt_sin s).pow 2).const_mul (t ^ 2 - ρ ^ 2) |>.const_add
        (ρ ^ 2)).congr_deriv (by ring)
    refine (hinner.sqrt (hpos s).ne').congr_deriv ?_
    dsimp only [φ', φ]
    have hφ_pos : 0 < Real.sqrt (ρ ^ 2 + (t ^ 2 - ρ ^ 2) * Real.sin s ^ 2) :=
      Real.sqrt_pos.mpr (hpos s)
    field_simp [hφ_pos.ne']
  have hφ_deriv_nn : ∀ s ∈ Ioo 0 (Real.pi / 2), 0 ≤ φ' s := fun s hs ↦
    div_nonneg (mul_nonneg (mul_nonneg htdiff.le
      (Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (by linarith [Real.pi_pos]))).le)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩).le) (Real.sqrt_nonneg _)
  have hφ0 : φ 0 = ρ := by simp [φ, Real.sqrt_sq hρ.le]
  have hφpi : φ (Real.pi / 2) = t := by simp [φ, Real.sqrt_sq (hρ.le.trans hρt.le)]
  have h_eq_one : ∀ s ∈ Ioo 0 (Real.pi / 2), g (φ s) * φ' s = 1 := fun s hs ↦ by
    have hsin_pos : 0 < Real.sin s :=
      Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (by linarith [Real.pi_pos]))
    have hcos_pos : 0 < Real.cos s :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    have hφ_pos : 0 < φ s := Real.sqrt_pos.mpr (hpos s)
    have hφ_sq : φ s ^ 2 = ρ ^ 2 + (t ^ 2 - ρ ^ 2) * Real.sin s ^ 2 := Real.sq_sqrt (hpos s).le
    have h1 : Real.sqrt (φ s ^ 2 - ρ ^ 2) = Real.sqrt (t ^ 2 - ρ ^ 2) * Real.sin s := by
      rw [hφ_sq, add_sub_cancel_left, Real.sqrt_mul htdiff.le, Real.sqrt_sq hsin_pos.le]
    have h2 : Real.sqrt (t ^ 2 - φ s ^ 2) = Real.sqrt (t ^ 2 - ρ ^ 2) * Real.cos s := by
      rw [show t ^ 2 - φ s ^ 2 = (t ^ 2 - ρ ^ 2) * Real.cos s ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq s], Real.sqrt_mul htdiff.le, Real.sqrt_sq hcos_pos.le]
    dsimp only [g, φ']
    rw [h1, h2]
    have hrt_pos : 0 < Real.sqrt (t ^ 2 - ρ ^ 2) := Real.sqrt_pos.mpr htdiff
    field_simp [hφ_pos.ne', hrt_pos.ne', hsin_pos.ne', hcos_pos.ne']
    rw [Real.sq_sqrt htdiff.le]
  have hcomp_int : IntervalIntegrable (fun s ↦ (g ∘ φ) s * φ' s) volume 0 (Real.pi / 2) :=
    (intervalIntegrable_const (c := (1 : ℝ))).congr_uIoo fun s hs ↦ by
      rw [uIoo_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hs
      exact (h_eq_one s hs).symm
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (a := 0) (b := Real.pi / 2) (f := φ) (f' := φ') (g := g)
    hφ_cont.continuousOn (fun s _ ↦ hφ_deriv s) (fun s hs ↦ by
      rw [min_eq_left (by positivity : (0 : ℝ) ≤ Real.pi / 2),
        max_eq_right (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hs
      exact hφ_deriv_nn s hs)
  rw [hφ0, hφpi] at hiff
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hρt.le).mp (hiff.mp hcomp_int), ?_⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := Real.pi / 2) (f := φ) (f' := φ') (g := g)
    hφ_cont.continuousOn (fun s _ ↦ hφ_deriv s) (fun s hs ↦ by
      rw [min_eq_left (by positivity : (0 : ℝ) ≤ Real.pi / 2),
        max_eq_right (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hs
      exact hφ_deriv_nn s hs)
  rw [hφ0, hφpi] at hsub
  dsimp only [Function.comp_def] at hsub
  rw [← intervalIntegral.integral_of_le hρt.le, ← hsub,
    intervalIntegral.integral_congr_Ioo_of_le (by positivity) h_eq_one,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

/-- **Abel integral uniqueness.** Let `F` be a real Banach space and let `h : ℝ → F` be continuous.
If `∫ ρ in (0 : ℝ)..r, (ρ / Real.sqrt (r ^ 2 - ρ ^ 2)) • h ρ = 0` for every `r > 0`, then
`h t = 0` for every `t > 0`. -/
theorem eq_zero_of_abel_integral_eq_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {h : ℝ → F}
    (hh : Continuous h)
    (habel : ∀ r > 0, ∫ ρ in (0 : ℝ)..r, (ρ / Real.sqrt (r ^ 2 - ρ ^ 2)) • h ρ = 0)
    {t : ℝ} (ht : 0 < t) :
    h t = 0 := by
  have hmoment : ∀ s > 0, ∫ ρ in (0 : ℝ)..s, ρ • h ρ = 0 := by
    intro s hs
    let μ₀ : Measure ℝ := volume.restrict (Ioo 0 s)
    let K₀ : ℝ → ℝ → ℝ := fun r ρ ↦
      (r / Real.sqrt (s ^ 2 - r ^ 2)) * (ρ / Real.sqrt (r ^ 2 - ρ ^ 2))
    let K : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then K₀ p.1 p.2 else 0
    let Φ : ℝ × ℝ → F := fun p ↦ K p • h p.2
    have hK_meas : Measurable K :=
      Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop) measurable_const
    have hK_nn : ∀ p ∈ Ioo 0 s ×ˢ Ioo 0 s, 0 ≤ K p := fun p hp ↦ by
      dsimp only [K, K₀]; split_ifs
      · exact mul_nonneg (div_nonneg hp.1.1.le (Real.sqrt_nonneg _))
          (div_nonneg hp.2.1.le (Real.sqrt_nonneg _))
      · exact le_rfl
    have hmem_prod : ∀ᵐ p ∂(μ₀.prod μ₀), p ∈ Ioo 0 s ×ˢ Ioo 0 s := by
      dsimp only [μ₀]
      rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
      exact ae_of_all _ fun _ h ↦ h
    have hK_int_slice : ∀ ρ ∈ Ioo 0 s,
        IntegrableOn (fun r ↦ K₀ r ρ) (Ioo ρ s) ∧
          (∫ r in Ioo ρ s, K₀ r ρ) = (Real.pi / 2) * ρ := fun ρ hρ ↦ by
      obtain ⟨hint_raw, heq_raw⟩ := integrableOn_and_integral_abel_kernel hρ.1 hρ.2
      have hfun : (fun r ↦ K₀ r ρ) =
          fun r ↦ ρ * (r / (Real.sqrt (s ^ 2 - r ^ 2) * Real.sqrt (r ^ 2 - ρ ^ 2))) :=
        funext fun r ↦ by dsimp only [K₀]; ring
      rw [hfun, ← integrableOn_Ioc_iff_integrableOn_Ioo, ← integral_Ioc_eq_integral_Ioo]
      exact ⟨hint_raw.const_mul ρ, by rw [integral_const_mul, heq_raw, mul_comm]⟩
    have hK_prod_int : Integrable K (μ₀.prod μ₀) := by
      refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      have h_enorm : (fun p : ℝ × ℝ ↦ ENNReal.ofReal ‖K p‖) =ᵐ[μ₀.prod μ₀]
          fun p ↦ ENNReal.ofReal (K p) := by
        filter_upwards [hmem_prod] with p hp
        rw [Real.norm_of_nonneg (hK_nn p hp)]
      rw [lintegral_congr_ae h_enorm,
        lintegral_prod_symm _ (hK_meas.ennreal_ofReal).aemeasurable]
      have h_outer_le : ∀ ρ ∈ Ioo 0 s,
          (∫⁻ r, ENNReal.ofReal (K (r, ρ)) ∂μ₀) ≤ ENNReal.ofReal ((Real.pi / 2) * s) := by
        intro ρ hρ
        obtain ⟨hint_sl, heq_sl⟩ := hK_int_slice ρ hρ
        have h_ind : (fun r ↦ ENNReal.ofReal (K (r, ρ))) =ᵐ[μ₀]
            fun r ↦ (Ioo ρ s).indicator (fun r ↦ ENNReal.ofReal (K₀ r ρ)) r := by
          refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
          by_cases hρr : ρ < r <;> simp [K, hρr, mem_Ioo, hr.2]
        have hK0_nn : ∀ r ∈ Ioo ρ s, 0 ≤ K₀ r ρ := fun r hr ↦
          mul_nonneg (div_nonneg (hρ.1.trans hr.1).le (Real.sqrt_nonneg _))
            (div_nonneg hρ.1.le (Real.sqrt_nonneg _))
        rw [lintegral_congr_ae h_ind, lintegral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_self_of_subset_left (Ioo_subset_Ioo hρ.1.le le_rfl),
          ← ofReal_integral_eq_lintegral_ofReal hint_sl
            (ae_restrict_of_forall_mem measurableSet_Ioo hK0_nn), heq_sl]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hρ.2.le (by positivity))
      calc (∫⁻ ρ, ∫⁻ r, ENNReal.ofReal (K (r, ρ)) ∂μ₀ ∂μ₀)
          ≤ ∫⁻ _, ENNReal.ofReal ((Real.pi / 2) * s) ∂μ₀ :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono h_outer_le)
        _ = ENNReal.ofReal ((Real.pi / 2) * s) * μ₀ univ := lintegral_const _
        _ < ⊤ := by
            rw [Measure.restrict_apply_univ, Real.volume_Ioo]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hh.continuousOn : ContinuousOn h (Icc 0 s))
    have hΦ_int : Integrable Φ (μ₀.prod μ₀) := by
      refine (hK_prod_int.const_mul M).mono'
        (hK_meas.stronglyMeasurable.smul
          (hh.comp continuous_snd).stronglyMeasurable).aestronglyMeasurable ?_
      filter_upwards [hmem_prod] with p hp
      rw [norm_smul, Real.norm_of_nonneg (hK_nn p hp), mul_comm (K p)]
      exact mul_le_mul_of_nonneg_right (hM p.2 (Ioo_subset_Icc_self hp.2)) (hK_nn p hp)
    have hswap := integral_integral_swap (f := fun r ρ ↦ Φ (r, ρ)) hΦ_int
    have hlhs : (∫ r, (∫ ρ, Φ (r, ρ) ∂μ₀) ∂μ₀) = 0 := by
      refine integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
      dsimp only [Pi.zero_apply]
      have h_ind : (fun ρ ↦ Φ (r, ρ)) =ᵐ[μ₀] fun ρ ↦ (Ioo 0 r).indicator
          (fun ρ ↦ (r / Real.sqrt (s ^ 2 - r ^ 2)) •
            ((ρ / Real.sqrt (r ^ 2 - ρ ^ 2)) • h ρ)) ρ := by
        refine (ae_restrict_mem measurableSet_Ioo).mono fun ρ hρ ↦ ?_
        by_cases hρr : ρ < r
        · simp [Φ, K, K₀, hρr, mem_Ioo.mpr ⟨hρ.1, hρr⟩, smul_smul]
        · simp [Φ, K, hρr, mem_Ioo]
      rw [integral_congr_ae h_ind, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo le_rfl hr.2.le),
        MeasureTheory.integral_smul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr.1.le, habel r hr.1, smul_zero]
    have hrhs : (∫ ρ, (∫ r, Φ (r, ρ) ∂μ₀) ∂μ₀) = (Real.pi / 2) • ∫ ρ in (0 : ℝ)..s, ρ • h ρ := by
      have h_inner : ∀ᵐ ρ ∂μ₀, (∫ r, Φ (r, ρ) ∂μ₀) = ((Real.pi / 2) * ρ) • h ρ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
        have h_ind : (fun r ↦ Φ (r, ρ)) =ᵐ[μ₀]
            fun r ↦ (Ioo ρ s).indicator (fun r ↦ K₀ r ρ • h ρ) r := by
          refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
          by_cases hρr : ρ < r <;> simp [Φ, K, hρr, mem_Ioo, hr.2]
        rw [integral_congr_ae h_ind, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_self_of_subset_left (Ioo_subset_Ioo hρ.1.le le_rfl),
          _root_.integral_smul_const, (hK_int_slice ρ hρ).2]
      rw [integral_congr_ae h_inner]
      simp_rw [mul_smul]
      rw [MeasureTheory.integral_smul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hs.le]
    exact (smul_eq_zero.mp (show (Real.pi / 2) • ∫ ρ in (0 : ℝ)..s, ρ • h ρ = 0 by
      rw [← hrhs, ← hswap, hlhs])).resolve_left (by positivity)
  have hcont_smul : Continuous (fun ρ : ℝ ↦ ρ • h ρ) := continuous_id.smul hh
  have hd : HasDerivAt (fun s : ℝ ↦ ∫ ρ in (0 : ℝ)..s, ρ • h ρ) (t • h t) t :=
    (hcont_smul.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hev : (0 : ℝ → F) =ᶠ[𝓝 t] fun s : ℝ ↦ ∫ ρ in (0 : ℝ)..s, ρ • h ρ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hmoment s hs).symm
  have hzero : t • h t = 0 := (hd.congr_of_eventuallyEq hev).unique (hasDerivAt_const t (0 : F))
  exact (smul_eq_zero.mp hzero).resolve_left ht.ne'

private lemma sphericalMean_fst_eq_snd_euclideanFinTwo {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → F} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x y, Δ (fun z ↦ u (z, y)) x = Δ (fun w ↦ u (x, w)) y)
    (r : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    sphericalMean (fun z ↦ u (z, y)) r x = sphericalMean (fun w ↦ u (x, w)) r y := by
  have hpos : ∀ s : ℝ, 0 < s →
      sphericalMean (fun z ↦ u (z, y)) s x = sphericalMean (fun w ↦ u (x, w)) s y := by
    intro s hs
    let U : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → F :=
      fun p ↦ u (euclideanDropLast 2 p.1, euclideanDropLast 2 p.2)
    have hU : ContDiff ℝ 2 U :=
      hu.comp ((euclideanDropLastCLM 2).contDiff.comp contDiff_fst |>.prodMk
        ((euclideanDropLastCLM 2).contDiff.comp contDiff_snd))
    have hU_pde : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3),
        Δ (fun z₁ ↦ U (z₁, w₂)) w₁ = Δ (fun z₂ ↦ U (w₁, z₂)) w₂ := fun w₁ w₂ ↦ by
      have hL : (fun z₁ ↦ U (z₁, w₂)) = (fun z ↦ u (z, euclideanDropLast 2 w₂)) ∘
          euclideanDropLast 2 := rfl
      have hR : (fun z₂ ↦ U (w₁, z₂)) = (fun w ↦ u (euclideanDropLast 2 w₁, w)) ∘
          euclideanDropLast 2 := rfl
      rw [hL, hR, laplacian_comp_euclideanDropLast, laplacian_comp_euclideanDropLast,
        hpde (euclideanDropLast 2 w₁) (euclideanDropLast 2 w₂)]
    let w₁ : EuclideanSpace ℝ (Fin 3) := euclideanEmbedInitCLM 2 x
    let w₂ : EuclideanSpace ℝ (Fin 3) := euclideanEmbedInitCLM 2 y
    have hw₁ : euclideanDropLast 2 w₁ = x := by
      rw [← coe_euclideanDropLastCLM]
      exact DFunLike.congr_fun (euclideanDropLastCLM_comp_embedInit 2) x
    have hw₂ : euclideanDropLast 2 w₂ = y := by
      rw [← coe_euclideanDropLastCLM]
      exact DFunLike.congr_fun (euclideanDropLastCLM_comp_embedInit 2) y
    let M₁ : ℝ → F := fun ρ ↦ sphericalMean (fun z ↦ u (z, y)) ρ x
    let M₂ : ℝ → F := fun ρ ↦ sphericalMean (fun w ↦ u (x, w)) ρ y
    have hM₁_cont : Continuous M₁ :=
      (contDiff_sphericalMean (k := 0) (contDiff_zero.mpr (hu.continuous.comp
        (continuous_id.prodMk continuous_const)))).continuous.comp
        (continuous_id.prodMk continuous_const)
    have hM₂_cont : Continuous M₂ :=
      (contDiff_sphericalMean (k := 0) (contDiff_zero.mpr (hu.continuous.comp
        (continuous_const.prodMk continuous_id)))).continuous.comp
        (continuous_id.prodMk continuous_const)
    have habel_diff : ∀ q > 0,
        ∫ ρ in (0 : ℝ)..q, (ρ / Real.sqrt (q ^ 2 - ρ ^ 2)) • (M₁ ρ - M₂ ρ) = 0 := by
      intro q hq
      have h3d := sphericalMean_fst_eq_snd_of_finrank_three
        (finrank_euclideanSpace_fin (n := 3)) (finrank_euclideanSpace_fin (n := 3))
        hU hU_pde q w₁ w₂
      have hL_abel := smul_sphericalMean_comp_euclideanDropLast
        (hu.continuous.comp (continuous_id.prodMk continuous_const) :
          Continuous fun z ↦ u (z, y)) hq w₁
      have hR_abel := smul_sphericalMean_comp_euclideanDropLast
        (hu.continuous.comp (continuous_const.prodMk continuous_id) :
          Continuous fun w ↦ u (x, w)) hq w₂
      rw [hw₁] at hL_abel; rw [hw₂] at hR_abel
      have hL_eq : sphericalMean ((fun z ↦ u (z, y)) ∘ euclideanDropLast 2) q w₁ =
          sphericalMean (fun z₁ ↦ U (z₁, w₂)) q w₁ := by simp only [U, hw₂]; rfl
      have hR_eq : sphericalMean ((fun w ↦ u (x, w)) ∘ euclideanDropLast 2) q w₂ =
          sphericalMean (fun z₂ ↦ U (w₁, z₂)) q w₂ := by simp only [U, hw₁]; rfl
      have h_int_eq : (∫ ρ in (0 : ℝ)..q, (ρ / Real.sqrt (q ^ 2 - ρ ^ 2)) • M₁ ρ) =
          ∫ ρ in (0 : ℝ)..q, (ρ / Real.sqrt (q ^ 2 - ρ ^ 2)) • M₂ ρ := by
        change q • sphericalMean ((fun z ↦ u (z, y)) ∘ euclideanDropLast 2) q w₁ =
          ∫ ρ in (0 : ℝ)..q, (ρ / Real.sqrt (q ^ 2 - ρ ^ 2)) • M₁ ρ at hL_abel
        change q • sphericalMean ((fun w ↦ u (x, w)) ∘ euclideanDropLast 2) q w₂ =
          ∫ ρ in (0 : ℝ)..q, (ρ / Real.sqrt (q ^ 2 - ρ ^ 2)) • M₂ ρ at hR_abel
        rw [← hL_abel, hL_eq, h3d, ← hR_eq, hR_abel]
      simp_rw [smul_sub]
      rw [intervalIntegral.integral_sub
        (intervalIntegrable_abel_smul hM₁_cont hq)
        (intervalIntegrable_abel_smul hM₂_cont hq), h_int_eq, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_abel_integral_eq_zero (hM₁_cont.sub hM₂_cont) habel_diff hs)
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · calc sphericalMean (fun z ↦ u (z, y)) r x
        = sphericalMean (fun z ↦ u (z, y)) (-(-r)) x := by rw [neg_neg]
      _ = sphericalMean (fun z ↦ u (z, y)) (-r) x := sphericalMean_neg_radius _ _ _
      _ = sphericalMean (fun w ↦ u (x, w)) (-r) y := hpos (-r) (neg_pos.mpr hr)
      _ = sphericalMean (fun w ↦ u (x, w)) (-(-r)) y := (sphericalMean_neg_radius _ _ _).symm
      _ = sphericalMean (fun w ↦ u (x, w)) r y := by rw [neg_neg]
  · simp only [sphericalMean_zero_radius]
  · exact hpos r hr

/-- **Asgeirsson's mean value theorem in dimension `2`.** Let `E₁` and `E₂` be arbitrary
two-dimensional real inner product spaces, `F` a real Banach space, and `u : E₁ × E₂ → F` a `C²`
solution of `Δ_x u(x, y) = Δ_y u(x, y)` on `E₁ × E₂`. Then for every radius `r : ℝ` and center
`(x, y) : E₁ × E₂`, `sphericalMean (fun z ↦ u (z, y)) r x = sphericalMean (fun w ↦ u (x, w)) r y`.
-/
theorem sphericalMean_fst_eq_snd_of_finrank_two {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hdim₁ : Module.finrank ℝ E₁ = 2) (hdim₂ : Module.finrank ℝ E₂ = 2)
    {u : E₁ × E₂ → F} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x y, Δ (fun z ↦ u (z, y)) x = Δ (fun w ↦ u (x, w)) y)
    (r : ℝ) (x : E₁) (y : E₂) :
    sphericalMean (fun z ↦ u (z, y)) r x = sphericalMean (fun w ↦ u (x, w)) r y := by
  let T₁ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] E₁ :=
    ((stdOrthonormalBasis ℝ E₁).reindex (finCongr hdim₁)).repr.symm
  let T₂ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] E₂ :=
    ((stdOrthonormalBasis ℝ E₂).reindex (finCongr hdim₂)).repr.symm
  let u' : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → F :=
    fun p ↦ u (T₁ p.1, T₂ p.2)
  have hu' : ContDiff ℝ 2 u' :=
    hu.comp ((T₁.toContinuousLinearEquiv.contDiff.comp contDiff_fst).prodMk
      (T₂.toContinuousLinearEquiv.contDiff.comp contDiff_snd))
  have hpde' : ∀ p q : EuclideanSpace ℝ (Fin 2),
      Δ (fun z ↦ u' (z, q)) p = Δ (fun w ↦ u' (p, w)) q := fun p q ↦ by
    have hL : (fun z ↦ u' (z, q)) = (fun z ↦ u (z, T₂ q)) ∘ T₁ := rfl
    have hR : (fun w ↦ u' (p, w)) = (fun w ↦ u (T₁ p, w)) ∘ T₂ := rfl
    rw [hL, hR, laplacian_comp_linearIsometryEquiv_right T₁,
      laplacian_comp_linearIsometryEquiv_right T₂]
    exact hpde (T₁ p) (T₂ q)
  have h2d := sphericalMean_fst_eq_snd_euclideanFinTwo hu' hpde' r (T₁.symm x) (T₂.symm y)
  have hL_mean : sphericalMean (fun z ↦ u' (z, T₂.symm y)) r (T₁.symm x) =
      sphericalMean (fun z ↦ u (z, y)) r x := by
    have hcomp : (fun z ↦ u' (z, T₂.symm y)) = (fun z ↦ u (z, y)) ∘ T₁ := funext fun z ↦ by
      simp [u']
    rw [hcomp, sphericalMean_comp_linearIsometryEquiv, LinearIsometryEquiv.apply_symm_apply]
  have hR_mean : sphericalMean (fun w ↦ u' (T₁.symm x, w)) r (T₂.symm y) =
      sphericalMean (fun w ↦ u (x, w)) r y := by
    have hcomp : (fun w ↦ u' (T₁.symm x, w)) = (fun w ↦ u (x, w)) ∘ T₂ := funext fun w ↦ by
      simp [u']
    rw [hcomp, sphericalMean_comp_linearIsometryEquiv, LinearIsometryEquiv.apply_symm_apply]
  rw [← hL_mean, ← hR_mean, h2d]

end TwoDimAsgeirsson

/-! ### Circle interval-integral bridge and 4D coordinate Asgeirsson theorem -/

section CircleFinFour

/-- **Circle interval-integral formula for `2`-dimensional spherical means.** For continuous
`f : EuclideanSpace ℝ (Fin 2) → F`, radius `r : ℝ`, and center `x : EuclideanSpace ℝ (Fin 2)`,
`sphericalMean f r x` equals
`(2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),`
`f (x + r • WithLp.toLp 2 ![Real.cos θ, Real.sin θ])`. -/
theorem sphericalMean_finTwo_eq_intervalIntegral {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin 2) → F}
    (hf : Continuous f) (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sphericalMean f r x =
      (2 * Real.pi)⁻¹ •
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f (x + r • WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) := by
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let g : sphere (0 : E₂) 1 → F := fun u ↦ f (x + r • (u : E₂))
  have hg_cont : Continuous g :=
    hf.comp (continuous_const.add ((continuous_const (y := r)).smul continuous_subtype_val))
  have h_unif : (volume : Measure E₂).toSphere univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
    norm_num [Real.Gamma_one]
  have h_mean_unif : sphericalMean f r x =
      ∫ u : sphere (0 : E₂) 1, g u ∂(TauCeti.Probability.uniformSphereMeasure E₂) := by
    rw [sphericalMean_eq_integral, TauCeti.Probability.uniformSphereMeasure_def,
      integral_smul_measure, measureReal_def, h_unif, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal Real.two_pi_pos.le]
  rw [h_mean_unif, ← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
    integral_map circleSphereHomeomorph.measurable.aemeasurable
      hg_cont.aestronglyMeasurable, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0]
  simp only [zero_add]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  dsimp only [g]
  rw [circleSphereHomeomorph_coe]

private def finFourCLE :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Fin 4 → ℝ) where
  toFun p := ![p.1 0, p.1 1, p.2 0, p.2 1]
  invFun x := (WithLp.toLp 2 ![x 0, x 1], WithLp.toLp 2 ![x 2, x 3])
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  left_inv p := by ext i <;> fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  continuous_toFun := continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  continuous_invFun :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i <;> fun_prop)).prodMk
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i <;> fun_prop))

private lemma finFourCLE_apply (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    finFourCLE p = ![p.1 0, p.1 1, p.2 0, p.2 1] := rfl

private lemma finFourCLE_single_left (i : Fin 2) :
    finFourCLE (EuclideanSpace.basisFun (Fin 2) ℝ i, 0) =
      Pi.single (⟨i.1, by omega⟩ : Fin 4) (1 : ℝ) := by
  rw [finFourCLE_apply]
  ext j
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply]

private lemma finFourCLE_single_right (i : Fin 2) :
    finFourCLE (0, EuclideanSpace.basisFun (Fin 2) ℝ i) =
      Pi.single (⟨i.1 + 2, by omega⟩ : Fin 4) (1 : ℝ) := by
  rw [finFourCLE_apply]
  ext j
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply]

private lemma laplacian_translate_comp_clm {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 4 → ℝ))
    (c : Fin 4 → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun z ↦ u (ι z + c)) p =
      fderiv ℝ (fderiv ℝ u) (ι p + c)
          (ι (EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (ι (EuclideanSpace.basisFun (Fin 2) ℝ 0)) +
        fderiv ℝ (fderiv ℝ u) (ι p + c)
          (ι (EuclideanSpace.basisFun (Fin 2) ℝ 1))
          (ι (EuclideanSpace.basisFun (Fin 2) ℝ 1)) := by
  let v : (Fin 4 → ℝ) → ℝ := fun y ↦ u (y + c)
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_id.add contDiff_const)
  have hv2 : fderiv ℝ (fderiv ℝ v) (ι p) = fderiv ℝ (fderiv ℝ u) (ι p + c) := by
    have h1 : fderiv ℝ v = fun y ↦ fderiv ℝ u (y + c) := funext fun y ↦
      ((hu.differentiable (by norm_num) (y + c)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).add_const c)).fderiv
    rw [h1]
    have hD := ((hu.fderiv_right (m := 1) one_add_one_eq_two.le).differentiable one_ne_zero
      (ι p + c)).hasFDerivAt
    exact (hD.comp (ι p) ((hasFDerivAt_id (ι p)).add_const c)).fderiv
  have hcomp : (fun z ↦ u (ι z + c)) = v ∘ ι := rfl
  rw [hcomp,
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  dsimp only
  rw [Fin.sum_univ_two]
  have h0 := ι.iteratedFDeriv_comp_right hv p le_rfl
  simp only [h0, ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hv2]

/-- **Coordinate circle-average Asgeirsson theorem in `ℝ⁴`.** If `u : (Fin 4 → ℝ) → ℝ` is `C²`
and solves `u_{00} + u_{11} - u_{22} - u_{33} = 0` everywhere, then for all `(a, b, c, d)` and
`r : ℝ`,
`∫ θ in (0 : ℝ)..(2 * Real.pi), u ![a + r * Real.cos θ, b + r * Real.sin θ, c, d]` equals
`∫ θ in (0 : ℝ)..(2 * Real.pi), u ![a, b, c + r * Real.cos θ, d + r * Real.sin θ]`. -/
theorem intervalIntegral_asgeirsson_finFour {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x : Fin 4 → ℝ,
      fderiv ℝ (fderiv ℝ u) x (Pi.single 0 1) (Pi.single 0 1) +
        fderiv ℝ (fderiv ℝ u) x (Pi.single 1 1) (Pi.single 1 1) -
        fderiv ℝ (fderiv ℝ u) x (Pi.single 2 1) (Pi.single 2 1) -
        fderiv ℝ (fderiv ℝ u) x (Pi.single 3 1) (Pi.single 3 1) = 0)
    (a b c d r : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), u ![a + r * Real.cos θ, b + r * Real.sin θ, c, d] =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), u ![a, b, c + r * Real.cos θ, d + r * Real.sin θ] := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let u' : E₂ × E₂ → ℝ := fun p ↦ u (finFourCLE p)
  have hu' : ContDiff ℝ 2 u' := hu.comp finFourCLE.contDiff
  let ι₁ : E₂ →L[ℝ] (Fin 4 → ℝ) := finFourCLE.toContinuousLinearMap.comp (.inl ℝ E₂ E₂)
  let ι₂ : E₂ →L[ℝ] (Fin 4 → ℝ) := finFourCLE.toContinuousLinearMap.comp (.inr ℝ E₂ E₂)
  have hΔ₁ : ∀ p q : E₂, Δ (fun z ↦ u' (z, q)) p =
      fderiv ℝ (fderiv ℝ u) (finFourCLE (p, q)) (Pi.single 0 1) (Pi.single 0 1) +
        fderiv ℝ (fderiv ℝ u) (finFourCLE (p, q)) (Pi.single 1 1) (Pi.single 1 1) := by
    intro p q
    have hcomp : (fun z ↦ u' (z, q)) = fun z ↦ u (ι₁ z + finFourCLE (0, q)) := funext fun z ↦ by
      simp [u', ι₁, ← map_add]
    have hadd : ι₁ p + finFourCLE (0, q) = finFourCLE (p, q) := by simp [ι₁, ← map_add]
    rw [hcomp, laplacian_translate_comp_clm hu ι₁ (finFourCLE (0, q)) p, hadd,
      show ι₁ (EuclideanSpace.basisFun (Fin 2) ℝ 0) = Pi.single 0 1 from finFourCLE_single_left 0,
      show ι₁ (EuclideanSpace.basisFun (Fin 2) ℝ 1) = Pi.single 1 1 from finFourCLE_single_left 1]
  have hΔ₂ : ∀ p q : E₂, Δ (fun w ↦ u' (p, w)) q =
      fderiv ℝ (fderiv ℝ u) (finFourCLE (p, q)) (Pi.single 2 1) (Pi.single 2 1) +
        fderiv ℝ (fderiv ℝ u) (finFourCLE (p, q)) (Pi.single 3 1) (Pi.single 3 1) := by
    intro p q
    have hcomp : (fun w ↦ u' (p, w)) = fun w ↦ u (ι₂ w + finFourCLE (p, 0)) := funext fun w ↦ by
      simp [u', ι₂, ← map_add]
    have hadd : ι₂ q + finFourCLE (p, 0) = finFourCLE (p, q) := by simp [ι₂, ← map_add]
    rw [hcomp, laplacian_translate_comp_clm hu ι₂ (finFourCLE (p, 0)) q, hadd,
      show ι₂ (EuclideanSpace.basisFun (Fin 2) ℝ 0) = Pi.single 2 1 from finFourCLE_single_right 0,
      show ι₂ (EuclideanSpace.basisFun (Fin 2) ℝ 1) = Pi.single 3 1 from finFourCLE_single_right 1]
  have hpde' : ∀ p q : E₂, Δ (fun z ↦ u' (z, q)) p = Δ (fun w ↦ u' (p, w)) q := fun p q ↦ by
    rw [hΔ₁, hΔ₂]
    linarith [hpde (finFourCLE (p, q))]
  let p₀ : E₂ := WithLp.toLp 2 ![a, b]
  let q₀ : E₂ := WithLp.toLp 2 ![c, d]
  have hasg := sphericalMean_fst_eq_snd_of_finrank_two
    (finrank_euclideanSpace_fin (n := 2)) (finrank_euclideanSpace_fin (n := 2))
    hu' hpde' r p₀ q₀
  have hL := sphericalMean_finTwo_eq_intervalIntegral
    (f := fun z ↦ u' (z, q₀)) (hu'.continuous.comp (continuous_id.prodMk continuous_const)) r p₀
  have hR := sphericalMean_finTwo_eq_intervalIntegral
    (f := fun w ↦ u' (p₀, w)) (hu'.continuous.comp (continuous_const.prodMk continuous_id)) r q₀
  rw [hL, hR] at hasg
  have hasg_int := smul_right_injective ℝ (inv_ne_zero Real.two_pi_pos.ne') hasg
  have harg₁ : ∀ θ : ℝ,
      u' (p₀ + r • WithLp.toLp 2 ![Real.cos θ, Real.sin θ], q₀) =
        u ![a + r * Real.cos θ, b + r * Real.sin θ, c, d] := fun θ ↦ by
    dsimp only [u']; congr 1
  have harg₂ : ∀ θ : ℝ,
      u' (p₀, q₀ + r • WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) =
        u ![a, b, c + r * Real.cos θ, d + r * Real.sin θ] := fun θ ↦ by
    dsimp only [u']; congr 1
  simpa only [harg₁, harg₂] using hasg_int

end CircleFinFour

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma contDiff_coord_sq (j : Fin 4) :
    ContDiff ℝ 2 (fun x : Fin 4 → ℝ ↦ x j ^ 2) :=
  (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) j).pow 2

private lemma hasFDerivAt_coord_sq (j : Fin 4) (x : Fin 4 → ℝ) :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ y j ^ 2)
      ((2 * x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j) x := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j).hasFDerivAt
    (x := x)).pow 2
  simpa [mul_comm, smul_apply] using h

private lemma fderiv_fderiv_coord_sq (j k : Fin 4) (x : Fin 4 → ℝ) :
    fderiv ℝ (fderiv ℝ (fun y : Fin 4 → ℝ ↦ y j ^ 2)) x (Pi.single k 1) (Pi.single k 1) =
      if j = k then 2 else 0 := by
  let projJ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j
  let L : ℝ →L[ℝ] ((Fin 4 → ℝ) →L[ℝ] ℝ) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) projJ
  let Lf : (Fin 4 → ℝ) →L[ℝ] ((Fin 4 → ℝ) →L[ℝ] ℝ) := L.comp ((2 : ℝ) • projJ)
  have h1' : fderiv ℝ (fun y : Fin 4 → ℝ ↦ y j ^ 2) = ⇑Lf := funext fun y ↦ by
    rw [(hasFDerivAt_coord_sq j y).fderiv]; ext v
    simp [Lf, L, projJ, two_mul]; ring
  rw [h1', Lf.hasFDerivAt.fderiv]
  by_cases hjk : j = k
  · subst hjk; simp [Lf, L, projJ]
  · simp [Lf, L, projJ, hjk]

/-- **Positive non-vacuity witness for the 4D coordinate Asgeirsson theorem**: the quadratic
ultrahyperbolic polynomial `u x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2` is `C²`, satisfies
`u_{00} + u_{11} - u_{22} - u_{33} = 0`, and both circle integrals in
`PDE.intervalIntegral_asgeirsson_finFour` equal
`2 * Real.pi * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + r ^ 2)`. -/
theorem asgeirsson_witness_finFour_quad (a b c d r : ℝ) :
    let u : (Fin 4 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
    ContDiff ℝ 2 u ∧
      (∀ x : Fin 4 → ℝ,
        fderiv ℝ (fderiv ℝ u) x (Pi.single 0 1) (Pi.single 0 1) +
          fderiv ℝ (fderiv ℝ u) x (Pi.single 1 1) (Pi.single 1 1) -
          fderiv ℝ (fderiv ℝ u) x (Pi.single 2 1) (Pi.single 2 1) -
          fderiv ℝ (fderiv ℝ u) x (Pi.single 3 1) (Pi.single 3 1) = 0) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), u ![a + r * Real.cos θ, b + r * Real.sin θ, c, d] =
        2 * Real.pi * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + r ^ 2)) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), u ![a, b, c + r * Real.cos θ, d + r * Real.sin θ] =
        2 * Real.pi * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + r ^ 2)) := by
  intro u
  have hu : ContDiff ℝ 2 u :=
    (((contDiff_coord_sq 0).add (contDiff_coord_sq 1)).add (contDiff_coord_sq 2)).add
      (contDiff_coord_sq 3)
  have hpde : ∀ x : Fin 4 → ℝ,
      fderiv ℝ (fderiv ℝ u) x (Pi.single 0 1) (Pi.single 0 1) +
        fderiv ℝ (fderiv ℝ u) x (Pi.single 1 1) (Pi.single 1 1) -
        fderiv ℝ (fderiv ℝ u) x (Pi.single 2 1) (Pi.single 2 1) -
        fderiv ℝ (fderiv ℝ u) x (Pi.single 3 1) (Pi.single 3 1) = 0 := by
    intro x
    have hD1 : fderiv ℝ u = fderiv ℝ (fun z : Fin 4 → ℝ ↦ z 0 ^ 2) +
        fderiv ℝ (fun z : Fin 4 → ℝ ↦ z 1 ^ 2) + fderiv ℝ (fun z : Fin 4 → ℝ ↦ z 2 ^ 2) +
        fderiv ℝ (fun z : Fin 4 → ℝ ↦ z 3 ^ 2) := funext fun y ↦ by
      have hd : ∀ j : Fin 4, DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ z j ^ 2) y := fun j ↦
        (hasFDerivAt_coord_sq j y).differentiableAt
      change fderiv ℝ ((fun z : Fin 4 → ℝ ↦ z 0 ^ 2) + (fun z ↦ z 1 ^ 2) +
        (fun z ↦ z 2 ^ 2) + (fun z ↦ z 3 ^ 2)) y = _
      rw [fderiv_add (((hd 0).add (hd 1)).add (hd 2)) (hd 3),
        fderiv_add ((hd 0).add (hd 1)) (hd 2), fderiv_add (hd 0) (hd 1)]
      rfl
    have hD2 : ∀ k : Fin 4, fderiv ℝ (fderiv ℝ u) x (Pi.single k 1) (Pi.single k 1) = 2 := by
      intro k
      have hd2 : ∀ j : Fin 4, DifferentiableAt ℝ (fderiv ℝ (fun z : Fin 4 → ℝ ↦ z j ^ 2)) x :=
        fun j ↦ ((contDiff_coord_sq j).fderiv_right one_add_one_eq_two.le).differentiable
          one_ne_zero x
      rw [hD1, fderiv_add (((hd2 0).add (hd2 1)).add (hd2 2)) (hd2 3),
        fderiv_add ((hd2 0).add (hd2 1)) (hd2 2), fderiv_add (hd2 0) (hd2 1)]
      simp only [add_apply, fderiv_fderiv_coord_sq]
      fin_cases k <;> norm_num
    rw [hD2 0, hD2 1, hD2 2, hD2 3]; ring
  have hlhs : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      u ![a + r * Real.cos θ, b + r * Real.sin θ, c, d] =
      2 * Real.pi * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + r ^ 2) := by
    have hexpand : ∀ θ : ℝ, u ![a + r * Real.cos θ, b + r * Real.sin θ, c, d] =
        ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + r ^ 2) + (2 * a * r) * Real.cos θ) +
          (2 * b * r) * Real.sin θ := fun θ ↦ by
      have hcs := Real.cos_sq_add_sin_sq θ
      dsimp only [u]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
    simp_rw [hexpand]
    rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos, integral_sin]
    simp [Real.sin_two_pi, Real.cos_two_pi]
  exact ⟨hu, hpde, hlhs, (intervalIntegral_asgeirsson_finFour hu hpde a b c d r).symm.trans hlhs⟩

/-- **Sharpness witness (failure of Asgeirsson's equality for non-ultrahyperbolic operators)**:
`u x = x 0 ^ 2 + x 1 ^ 2` is smooth (`C²`), violates the ultrahyperbolic equation everywhere
(`u_{00} + u_{11} - u_{22} - u_{33} = 4 ≠ 0`), and at `(a, b, c, d, r) = (0, 0, 0, 0, 1)` its two
circle integrals are `2π ≠ 0`. -/
theorem asgeirsson_counterexample_non_ultrahyperbolic :
    ∃ (u : (Fin 4 → ℝ) → ℝ) (a b c d r : ℝ), ContDiff ℝ 2 u ∧
      (∀ x : Fin 4 → ℝ,
        fderiv ℝ (fderiv ℝ u) x (Pi.single 0 1) (Pi.single 0 1) +
          fderiv ℝ (fderiv ℝ u) x (Pi.single 1 1) (Pi.single 1 1) -
          fderiv ℝ (fderiv ℝ u) x (Pi.single 2 1) (Pi.single 2 1) -
          fderiv ℝ (fderiv ℝ u) x (Pi.single 3 1) (Pi.single 3 1) ≠ 0) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), u ![a + r * Real.cos θ, b + r * Real.sin θ, c, d]) ≠
        ∫ θ in (0 : ℝ)..(2 * Real.pi), u ![a, b, c + r * Real.cos θ, d + r * Real.sin θ] := by
  let u : (Fin 4 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
  refine ⟨u, 0, 0, 0, 0, 1, (contDiff_coord_sq 0).add (contDiff_coord_sq 1), ?_, ?_⟩
  · intro x
    have hD1 : fderiv ℝ u =
        fderiv ℝ (fun z : Fin 4 → ℝ ↦ z 0 ^ 2) + fderiv ℝ (fun z : Fin 4 → ℝ ↦ z 1 ^ 2) :=
      funext fun y ↦ fderiv_add (hasFDerivAt_coord_sq 0 y).differentiableAt
        (hasFDerivAt_coord_sq 1 y).differentiableAt
    have hd2 : ∀ j : Fin 4, DifferentiableAt ℝ (fderiv ℝ (fun z : Fin 4 → ℝ ↦ z j ^ 2)) x :=
      fun j ↦ ((contDiff_coord_sq j).fderiv_right one_add_one_eq_two.le).differentiable
        one_ne_zero x
    have hD2 : ∀ k : Fin 4, fderiv ℝ (fderiv ℝ u) x (Pi.single k 1) (Pi.single k 1) =
        (if (0 : Fin 4) = k then 2 else 0) + (if (1 : Fin 4) = k then 2 else 0) := fun k ↦ by
      rw [hD1, fderiv_add (hd2 0) (hd2 1)]
      simp only [add_apply, fderiv_fderiv_coord_sq]
    rw [hD2 0, hD2 1, hD2 2, hD2 3]; norm_num
  · have hlhs : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        u ![0 + 1 * Real.cos θ, 0 + 1 * Real.sin θ, 0, 0]) = 2 * Real.pi := by
      have hcon : (fun θ : ℝ ↦ u ![0 + 1 * Real.cos θ, 0 + 1 * Real.sin θ, 0, 0]) =
          fun _ ↦ (1 : ℝ) := funext fun θ ↦ by simp [u, Real.cos_sq_add_sin_sq]
      rw [hcon, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    have hrhs : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        u ![0, 0, 0 + 1 * Real.cos θ, 0 + 1 * Real.sin θ]) = 0 := by
      have hcon : (fun θ : ℝ ↦ u ![0, 0, 0 + 1 * Real.cos θ, 0 + 1 * Real.sin θ]) =
          fun _ ↦ (0 : ℝ) := funext fun θ ↦ by simp [u]
      rw [hcon, intervalIntegral.integral_zero]
    rw [hlhs, hrhs]; exact Real.two_pi_pos.ne'

end Witnesses

end PDE

end
