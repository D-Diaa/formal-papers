/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import PaperLib.Geometry.Finsler.Isoparametric
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.Analytic.Polynomial
import PaperLib.Geometry.Riemannian.SphereLaplacian
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Beltrami Differential Parameters, Spherical Gradient Calculus, and Cartan–Münzner Equations

Classical Beltrami differential parameters `Δ₁ f = ‖grad f‖²` and `Δ₂ f = Δ f` on smooth
Riemannian manifolds, the global Cartan–Beltrami isoparametric predicate with its bridge to local
Riemannian isoparametricity on regular open sets, extrinsic-to-intrinsic spherical gradient and
Laplace–Beltrami formulas for ambient and positively homogeneous functions on the round unit sphere
`S^d ⊂ E`, and the Cartan–Münzner differential equations for smooth homogeneous functions and
homogeneous multivariate polynomials. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Isoparametric.beltramiFirst`, `PaperLib.Isoparametric.beltramiSecond`: classical first
  and second Beltrami differential parameters on a finite-dimensional Riemannian manifold.
* `PaperLib.Isoparametric.IsBeltramiIsoparametric`: global Cartan–Beltrami isoparametric functions
  on a smooth Riemannian manifold.
* `PaperLib.Isoparametric.IsCartanMunznerFun`, `PaperLib.Isoparametric.IsCartanMunznerPoly`:
  Cartan–Münzner differential equations on finite-dimensional real inner product spaces and for
  homogeneous multivariate polynomials.

## Main results

* `PaperLib.Isoparametric.IsBeltramiIsoparametric.isRiemannianIsoparametricOn`: bridge from global
  Beltrami isoparametricity to `IsRiemannianIsoparametricOn` on sets where the first Beltrami
  parameter is strictly positive.
* `PaperLib.Isoparametric.mvfderiv_coe_mgradient_comp_coe_sphere`,
  `PaperLib.Isoparametric.norm_sq_mgradient_comp_coe_sphere`: extrinsic-to-intrinsic spherical
  gradient formulas for ambient functions differentiable at a point of `S^d`.
* `PaperLib.Isoparametric.mvfderiv_coe_mgradient_comp_coe_sphere_of_homogeneous`,
  `PaperLib.Isoparametric.norm_sq_mgradient_comp_coe_sphere_of_homogeneous`,
  `PaperLib.Isoparametric.laplaceBeltrami_comp_coe_sphere_of_homogeneous_sub`: spherical gradient
  and Laplace–Beltrami formulas for positively homogeneous functions of degree `g`.
* `PaperLib.Isoparametric.IsCartanMunznerPoly.isCartanMunznerFun`,
  `PaperLib.Isoparametric.beltramiFirst_sphere_of_isCartanMunznerFun`,
  `PaperLib.Isoparametric.beltramiSecond_sphere_of_isCartanMunznerFun`,
  `PaperLib.Isoparametric.isBeltramiIsoparametric_of_isCartanMunznerFun`,
  `PaperLib.Isoparametric.exists_ne_of_isCartanMunznerFun_of_abs_lt`,
  `PaperLib.Isoparametric.isBeltramiIsoparametric_of_isCartanMunznerFun_of_abs_lt`: spherical
  Cartan–Münzner equations and automatic non-constancy / Beltrami isoparametricity on `S^d`.
* `PaperLib.Isoparametric.isCartanMunznerFun_height`,
  `PaperLib.Isoparametric.isBeltramiIsoparametric_height`: the `g = 1, c = 0` family given by
  unit linear height functions `z ↦ ⟪z, a⟫`.

## References

* É. Cartan, *Familles de surfaces isoparamétriques dans les espaces à courbure constante*,
  Ann. Mat. Pura Appl. **17** (1938), 177–191. doi:10.1007/bf02410700.
* H. F. Münzner, *Isoparametrische Hyperflächen in Sphären*,
  Math. Ann. **251** (1980), 57–71. doi:10.1007/bf01420281.
* G. Thorbergsson, *A Survey on Isoparametric Hypersurfaces and Their Generalizations*,
  Handbook of Differential Geometry, Vol. I (2000), 963–995. doi:10.1016/s1874-5741(00)80013-8.
* T. E. Cecil and P. J. Ryan, *Geometry of Hypersurfaces*,
  Springer Monographs in Mathematics, Springer (2015). doi:10.1007/978-1-4939-3246-7.

## Tags

isoparametric function, Beltrami differential parameter, Cartan–Münzner, Laplace–Beltrami, sphere
-/

public section

open TauCeti TauCeti.Manifold
open Bundle Manifold Metric Module
open scoped ContDiff InnerProductSpace Laplacian Manifold

noncomputable section

namespace PaperLib.Isoparametric

/-! ### 1. Classical Beltrami Differential Parameters and Isoparametric Functions -/

section BeltramiFirst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **First Beltrami differential parameter**: the squared Riemannian gradient norm
`Δ₁ f(x) = ‖grad f(x)‖²`. -/
def beltramiFirst (f : M → ℝ) (x : M) : ℝ :=
  ‖mgradient I f x‖ ^ 2

/-- Definitional formula for the first Beltrami differential parameter. -/
theorem beltramiFirst_def (f : M → ℝ) (x : M) :
    beltramiFirst I f x = ‖mgradient I f x‖ ^ 2 := by
  rw [beltramiFirst]

/-- The first Beltrami differential parameter vanishes on constant functions. -/
@[simp]
theorem beltramiFirst_const (c : ℝ) (x : M) :
    beltramiFirst I (fun _ : M ↦ c) x = 0 := by
  rw [beltramiFirst_def, mgradient_const, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]

/-- The first Beltrami differential parameter vanishes on the zero function. -/
@[simp, grind =]
theorem beltramiFirst_zero (x : M) :
    beltramiFirst I (0 : M → ℝ) x = 0 :=
  beltramiFirst_const I 0 x

/-- Negation invariance of the first Beltrami differential parameter. -/
@[simp, grind =]
theorem beltramiFirst_neg (f : M → ℝ) (x : M) :
    beltramiFirst I (-f) x = beltramiFirst I f x := by
  rw [beltramiFirst_def, beltramiFirst_def, mgradient_neg, norm_neg]

/-- Quadratic scaling of the first Beltrami differential parameter under scalar multiplication. -/
@[simp, grind =]
theorem beltramiFirst_smul (c : ℝ) (f : M → ℝ) (x : M) :
    beltramiFirst I (c • f) x = c ^ 2 * beltramiFirst I f x := by
  rw [beltramiFirst_def, beltramiFirst_def, mgradient_smul, Pi.smul_apply, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]

/-- The first Beltrami differential parameter is always nonnegative. -/
theorem beltramiFirst_nonneg (f : M → ℝ) (x : M) :
    0 ≤ beltramiFirst I f x := by
  rw [beltramiFirst_def]
  exact sq_nonneg _

end BeltramiFirst

section BeltramiSecond

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Second Beltrami differential parameter**: the Laplace–Beltrami operator
`Δ₂ f(x) = Δ f(x)`. -/
def beltramiSecond (f : M → ℝ) (x : M) : ℝ :=
  laplaceBeltrami I f x

/-- Definitional formula for the second Beltrami differential parameter. -/
theorem beltramiSecond_def (f : M → ℝ) (x : M) :
    beltramiSecond I f x = laplaceBeltrami I f x := by
  rw [beltramiSecond]

/-- The second Beltrami differential parameter vanishes on constant functions. -/
@[simp]
theorem beltramiSecond_const (c : ℝ) (x : M) :
    beltramiSecond I (fun _ : M ↦ c) x = 0 := by
  rw [beltramiSecond_def, laplaceBeltrami_const]

/-- The second Beltrami differential parameter vanishes on the zero function. -/
@[simp, grind =]
theorem beltramiSecond_zero (x : M) :
    beltramiSecond I (0 : M → ℝ) x = 0 :=
  beltramiSecond_const I 0 x

/-- Additivity of the second Beltrami differential parameter on `C²` functions. -/
theorem beltramiSecond_add {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g) (x : M) :
    beltramiSecond I (f + g) x = beltramiSecond I f x + beltramiSecond I g x := by
  rw [beltramiSecond_def, beltramiSecond_def, beltramiSecond_def, laplaceBeltrami_add I hf hg]

/-- Real scalar homogeneity of the second Beltrami differential parameter on `C²` functions. -/
theorem beltramiSecond_smul (c : ℝ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    beltramiSecond I (c • f) x = c * beltramiSecond I f x := by
  rw [beltramiSecond_def, beltramiSecond_def, laplaceBeltrami_smul I c hf]

/-- Negation law for the second Beltrami differential parameter on `C²` functions. -/
theorem beltramiSecond_neg {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    beltramiSecond I (-f) x = -beltramiSecond I f x := by
  rw [beltramiSecond_def, beltramiSecond_def, laplaceBeltrami_neg I hf]

/-- **Global Cartan–Beltrami isoparametric function**: a non-constant smooth function `f : M → ℝ`
whose first and second Beltrami differential parameters factor through smooth scalar profiles
`φ₁, φ₂ : ℝ → ℝ`, i.e., `Δ₁ f = φ₁ ∘ f` and `Δ₂ f = φ₂ ∘ f`. -/
def IsBeltramiIsoparametric (f : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ f ∧ (∃ x y, f x ≠ f y) ∧
    ∃ φ₁ φ₂ : ℝ → ℝ, ContDiff ℝ ∞ φ₁ ∧ ContDiff ℝ ∞ φ₂ ∧
      (∀ x, beltramiFirst I f x = φ₁ (f x)) ∧ (∀ x, beltramiSecond I f x = φ₂ (f x))

/-- Characterization of global Cartan–Beltrami isoparametricity. -/
@[grind =]
theorem isBeltramiIsoparametric_iff (f : M → ℝ) :
    IsBeltramiIsoparametric I f ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ (∃ x y, f x ≠ f y) ∧
        ∃ φ₁ φ₂ : ℝ → ℝ, ContDiff ℝ ∞ φ₁ ∧ ContDiff ℝ ∞ φ₂ ∧
          (∀ x, beltramiFirst I f x = φ₁ (f x)) ∧ (∀ x, beltramiSecond I f x = φ₂ (f x)) := by
  rw [IsBeltramiIsoparametric]

/-- **Bridge from Beltrami profile equations to local Riemannian isoparametricity**: if `f`
satisfies `Δ₁ f = φ₁ ∘ f` and `Δ₂ f = φ₂ ∘ f` globally and `0 < φ₁ (f x)` on a set `U`, then `f`
is Riemannian isoparametric on `U` with profiles `(√(φ₁ ·), φ₂)`. -/
theorem isRiemannianIsoparametricOn_of_beltrami {f : M → ℝ} {U : Set M}
    {φ₁ φ₂ : ℝ → ℝ}
    (h1 : ∀ x, beltramiFirst I f x = φ₁ (f x))
    (h2 : ∀ x, beltramiSecond I f x = φ₂ (f x))
    (hpos : ∀ x ∈ U, 0 < φ₁ (f x)) :
    IsRiemannianIsoparametricOn I U f (fun t ↦ Real.sqrt (φ₁ t)) φ₂ := by
  rw [isRiemannianIsoparametricOn_iff, isRiemannianTransnormalOn_iff_norm_mgradient]
  refine ⟨fun x hx ↦ ?_, fun x _ ↦ by simpa only [beltramiSecond_def] using h2 x⟩
  have hsq : ‖mgradient I f x‖ ^ 2 = φ₁ (f x) := by
    simpa only [beltramiFirst_def] using h1 x
  refine ⟨Real.sqrt_pos.2 (hpos x hx), ?_⟩
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Bridge from `IsBeltramiIsoparametric` to `IsRiemannianIsoparametricOn`**: if `f` is globally
Beltrami isoparametric, then on any set `U` where `0 < beltramiFirst I f x` (equivalently
`mgradient I f x ≠ 0`), there exist profiles `a, b : ℝ → ℝ` with `a` smooth at every `f x`
(`x ∈ U`) and `b` globally smooth such that `IsRiemannianIsoparametricOn I U f a b`. -/
theorem IsBeltramiIsoparametric.isRiemannianIsoparametricOn {f : M → ℝ} {U : Set M}
    (hf : IsBeltramiIsoparametric I f) (hpos : ∀ x ∈ U, 0 < beltramiFirst I f x) :
    ∃ a b : ℝ → ℝ, (∀ x ∈ U, ContDiffAt ℝ ∞ a (f x)) ∧ ContDiff ℝ ∞ b ∧
      IsRiemannianIsoparametricOn I U f a b := by
  obtain ⟨_, _, φ₁, φ₂, hφ₁, hφ₂, h1, h2⟩ := (isBeltramiIsoparametric_iff I f).1 hf
  have hφ₁_pos : ∀ x ∈ U, 0 < φ₁ (f x) := fun x hx ↦ by
    rw [← h1 x]
    exact hpos x hx
  refine ⟨fun t ↦ Real.sqrt (φ₁ t), φ₂, fun x hx ↦ ?_, hφ₂,
    isRiemannianIsoparametricOn_of_beltrami I h1 h2 hφ₁_pos⟩
  exact hφ₁.contDiffAt.sqrt (hφ₁_pos x hx).ne'

end BeltramiSecond

/-! ### 2. Spherical Gradient and Laplace–Beltrami Formulas on `S^d ⊂ E` -/

section SphericalCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} [Fact (finrank ℝ E = d + 1)]

local notation "ι" => ((↑) : sphere (0 : E) 1 → E)

/-- **Extrinsic-to-intrinsic spherical gradient formula.** For an ambient function `F : E → ℝ`
differentiable at a point `p` of the unit round sphere `S^d ⊂ E`, the spherical gradient of the
restriction `F ∘ (↑)`, read in `E` via the differential of the inclusion, is the tangential
projection `∇ F(p) - ⟪∇ F(p), p⟫ · p`. -/
theorem mvfderiv_coe_mgradient_comp_coe_sphere {F : E → ℝ} {p : sphere (0 : E) 1}
    (hF : DifferentiableAt ℝ F (p : E)) :
    mvfderiv (𝓡 d) ι p (mgradient (𝓡 d) (F ∘ ι) p) =
      gradient F (p : E) - inner ℝ (gradient F (p : E)) (p : E) • (p : E) := by
  have hι : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) ι p :=
    (contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero
  have hgrad_eq : mgradient (𝓡 d) (F ∘ ι) p =
      mgradient (𝓡 d) (fun q : sphere (0 : E) 1 ↦ inner ℝ (gradient F (p : E)) (q : E)) p := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_mgradient, inner_mgradient,
      mvfderiv_comp_apply_of_differentiableAt hF hι v,
      TauCeti.mvfderiv_inner_coe_sphere, inner_gradient_left]
  rw [hgrad_eq, TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere]

/-- **Spherical squared gradient norm formula.** For an ambient function `F : E → ℝ` differentiable
at a point `p` of the unit round sphere `S^d ⊂ E`,
`‖grad_{S^d}(F ∘ ι)(p)‖² = ‖∇ F(p)‖² - (DF(p)(p))²`. -/
theorem norm_sq_mgradient_comp_coe_sphere {F : E → ℝ} {p : sphere (0 : E) 1}
    (hF : DifferentiableAt ℝ F (p : E)) :
    ‖mgradient (𝓡 d) (F ∘ ι) p‖ ^ 2 =
      ‖gradient F (p : E)‖ ^ 2 - (fderiv ℝ F (p : E) (p : E)) ^ 2 := by
  rw [TauCeti.norm_tangentSpace_sphere, mvfderiv_coe_mgradient_comp_coe_sphere hF,
    norm_sub_sq_real, norm_smul, mem_sphere_zero_iff_norm.1 p.2, real_inner_smul_right,
    Real.norm_eq_abs, mul_one, sq_abs, inner_gradient_left]
  ring

/-- **Homogeneous spherical gradient vector formula.** If `F : E → ℝ` is differentiable at
`p ∈ S^d` and positively homogeneous of degree `g : ℕ` along the ray through `p`, then
`dι_p(grad_{S^d}(F ∘ ι)(p)) = ∇ F(p) - (g · F(p)) • p`. -/
theorem mvfderiv_coe_mgradient_comp_coe_sphere_of_homogeneous {F : E → ℝ}
    {p : sphere (0 : E) 1} {g : ℕ} (hF : DifferentiableAt ℝ F (p : E))
    (hhom : ∀ t : ℝ, 0 < t → F (t • (p : E)) = t ^ g * F (p : E)) :
    mvfderiv (𝓡 d) ι p (mgradient (𝓡 d) (F ∘ ι) p) =
      gradient F (p : E) - ((g : ℝ) * F (p : E)) • (p : E) := by
  rw [mvfderiv_coe_mgradient_comp_coe_sphere hF, inner_gradient_left,
    TauCeti.fderiv_apply_self_of_homogeneous hF hhom]

/-- **Homogeneous spherical gradient norm formula.** If `F : E → ℝ` is differentiable at `p ∈ S^d`
and positively homogeneous of degree `g : ℕ` along the ray through `p`, then
`‖grad_{S^d}(F ∘ ι)(p)‖² = ‖∇ F(p)‖² - g² · F(p)²`. -/
theorem norm_sq_mgradient_comp_coe_sphere_of_homogeneous {F : E → ℝ}
    {p : sphere (0 : E) 1} {g : ℕ} (hF : DifferentiableAt ℝ F (p : E))
    (hhom : ∀ t : ℝ, 0 < t → F (t • (p : E)) = t ^ g * F (p : E)) :
    ‖mgradient (𝓡 d) (F ∘ ι) p‖ ^ 2 =
      ‖gradient F (p : E)‖ ^ 2 - (g : ℝ) ^ 2 * (F (p : E)) ^ 2 := by
  rw [norm_sq_mgradient_comp_coe_sphere hF,
    TauCeti.fderiv_apply_self_of_homogeneous hF hhom, mul_pow]

/-- **Homogeneous spherical Laplace–Beltrami formula (expanded form).** If `F : E → ℝ` is `C²` at
`p ∈ S^d` and positively homogeneous of degree `g : ℕ` along the ray through `p`, then
`Δ_{S^d}(F ∘ ι)(p) = Δ_E F(p) - g (g - 1) F(p) - g d F(p)`. -/
theorem laplaceBeltrami_comp_coe_sphere_of_homogeneous_sub {F : E → ℝ}
    {p : sphere (0 : E) 1} {g : ℕ} (hF : ContDiffAt ℝ 2 F (p : E))
    (hhom : ∀ t : ℝ, 0 < t → F (t • (p : E)) = t ^ g * F (p : E)) :
    laplaceBeltrami (𝓡 d) (F ∘ ι) p =
      Δ F (p : E) - (g : ℝ) * ((g : ℝ) - 1) * F (p : E) - (g : ℝ) * (d : ℝ) * F (p : E) := by
  rw [TauCeti.laplaceBeltrami_comp_coe_sphere_of_homogeneous hF hhom]
  ring

end SphericalCalculus

/-! ### 3. Cartan–Münzner Differential Equations and Polynomial Predicate -/

section CartanMunzner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Cartan–Münzner function**: a smooth (`C^∞`) homogeneous function `F : E → ℝ` of degree
`g ≥ 1` satisfying the two Cartan–Münzner differential equations
`‖∇ F(x)‖² = g² ‖x‖^{2g - 2}` and `Δ F(x) = c ‖x‖^{g - 2}` on `E`. -/
def IsCartanMunznerFun (g : ℕ) (c : ℝ) (F : E → ℝ) : Prop :=
  1 ≤ g ∧ ContDiff ℝ ∞ F ∧ (∀ t : ℝ, ∀ x : E, F (t • x) = t ^ g * F x) ∧
    (∀ x : E, ‖gradient F x‖ ^ 2 = (g : ℝ) ^ 2 * ‖x‖ ^ (2 * g - 2)) ∧
    (∀ x : E, Δ F x = c * ‖x‖ ^ (g - 2))

/-- Characterization of a Cartan–Münzner function. -/
@[grind =]
theorem isCartanMunznerFun_iff (g : ℕ) (c : ℝ) (F : E → ℝ) :
    IsCartanMunznerFun g c F ↔
      1 ≤ g ∧ ContDiff ℝ ∞ F ∧ (∀ t : ℝ, ∀ x : E, F (t • x) = t ^ g * F x) ∧
        (∀ x : E, ‖gradient F x‖ ^ 2 = (g : ℝ) ^ 2 * ‖x‖ ^ (2 * g - 2)) ∧
        (∀ x : E, Δ F x = c * ‖x‖ ^ (g - 2)) := by
  rw [IsCartanMunznerFun]

/-- **Cartan–Münzner polynomial**: a homogeneous multivariate polynomial `P ∈ ℝ[X₁, …, X_d]` of
degree `g ≥ 1` whose evaluation on `EuclideanSpace ℝ (Fin d)` satisfies the two Cartan–Münzner
differential equations `‖∇ P(x)‖² = g² ‖x‖^{2g - 2}` and `Δ P(x) = c ‖x‖^{g - 2}`. -/
def IsCartanMunznerPoly {d : ℕ} (g : ℕ) (c : ℝ) (P : MvPolynomial (Fin d) ℝ) : Prop :=
  1 ≤ g ∧ P.IsHomogeneous g ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      ‖gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y P) x‖ ^ 2 =
        (g : ℝ) ^ 2 * ‖x‖ ^ (2 * g - 2)) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y P) x = c * ‖x‖ ^ (g - 2))

/-- Characterization of a Cartan–Münzner polynomial. -/
@[grind =]
theorem isCartanMunznerPoly_iff {d : ℕ} (g : ℕ) (c : ℝ) (P : MvPolynomial (Fin d) ℝ) :
    IsCartanMunznerPoly g c P ↔
      1 ≤ g ∧ P.IsHomogeneous g ∧
        (∀ x : EuclideanSpace ℝ (Fin d),
          ‖gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y P) x‖ ^ 2 =
            (g : ℝ) ^ 2 * ‖x‖ ^ (2 * g - 2)) ∧
        (∀ x : EuclideanSpace ℝ (Fin d),
          Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y P) x = c * ‖x‖ ^ (g - 2)) := by
  rw [IsCartanMunznerPoly]

/-- Every Cartan–Münzner polynomial evaluates to a Cartan–Münzner smooth function on
`EuclideanSpace ℝ (Fin d)`. -/
theorem IsCartanMunznerPoly.isCartanMunznerFun {d g : ℕ} {c : ℝ}
    {P : MvPolynomial (Fin d) ℝ} (hP : IsCartanMunznerPoly g c P) :
    IsCartanMunznerFun g c (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y P) := by
  obtain ⟨hg, hhom, hgrad, hlap⟩ := (isCartanMunznerPoly_iff g c P).1 hP
  rw [isCartanMunznerFun_iff]
  refine ⟨hg, ?_, ?_, hgrad, hlap⟩
  · exact (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap P).contDiff
  · intro t x
    change MvPolynomial.eval (t • fun i ↦ x i) P = t ^ g * MvPolynomial.eval (fun i ↦ x i) P
    simpa only [smul_eq_mul] using hhom.eval_smul t (fun i ↦ x i)

end CartanMunzner

section SphericalCartanMunzner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} [Fact (finrank ℝ E = d + 1)]

local notation "ι" => ((↑) : sphere (0 : E) 1 → E)

/-- **First spherical Cartan–Münzner equation**: if `F : E → ℝ` is a Cartan–Münzner function of
degree `g` and constant `c`, then its restriction `V = F ∘ (↑)` to the unit sphere `S^d ⊂ E`
satisfies `Δ₁ V(p) = g² (1 - V(p)²)`. -/
theorem beltramiFirst_sphere_of_isCartanMunznerFun {g : ℕ} {c : ℝ} {F : E → ℝ}
    (hF : IsCartanMunznerFun g c F) (p : sphere (0 : E) 1) :
    beltramiFirst (𝓡 d) (F ∘ ι) p = (g : ℝ) ^ 2 * (1 - ((F ∘ ι) p) ^ 2) := by
  obtain ⟨_, hsmooth, hhom, hgrad, _⟩ := (isCartanMunznerFun_iff g c F).1 hF
  have hdiff : DifferentiableAt ℝ F (p : E) := (hsmooth.differentiable (by simp)).differentiableAt
  rw [beltramiFirst_def,
    norm_sq_mgradient_comp_coe_sphere_of_homogeneous hdiff (fun t _ ↦ hhom t (p : E)),
    hgrad (p : E), mem_sphere_zero_iff_norm.1 p.2, one_pow, mul_one, Function.comp_apply]
  ring

/-- **Second spherical Cartan–Münzner equation**: if `F : E → ℝ` is a Cartan–Münzner function of
degree `g` and constant `c`, then its restriction `V = F ∘ (↑)` to the unit sphere `S^d ⊂ E`
satisfies `Δ₂ V(p) = c - g (d - 1 + g) V(p)`. -/
theorem beltramiSecond_sphere_of_isCartanMunznerFun {g : ℕ} {c : ℝ} {F : E → ℝ}
    (hF : IsCartanMunznerFun g c F) (p : sphere (0 : E) 1) :
    beltramiSecond (𝓡 d) (F ∘ ι) p = c - (g : ℝ) * ((d : ℝ) - 1 + (g : ℝ)) * (F ∘ ι) p := by
  obtain ⟨_, hsmooth, hhom, _, hlap⟩ := (isCartanMunznerFun_iff g c F).1 hF
  have hC2 : ContDiffAt ℝ 2 F (p : E) := (hsmooth.of_le (by simp)).contDiffAt
  rw [beltramiSecond_def,
    laplaceBeltrami_comp_coe_sphere_of_homogeneous_sub hC2 (fun t _ ↦ hhom t (p : E)),
    hlap (p : E), mem_sphere_zero_iff_norm.1 p.2, one_pow, mul_one, Function.comp_apply]
  ring

/-- **Cartan–Münzner functions restrict to Beltrami isoparametric functions on `S^d`**: if
`IsCartanMunznerFun g c F` and the restriction `V = F ∘ (↑)` is non-constant on `S^d`, then
`IsBeltramiIsoparametric (𝓡 d) V`. -/
theorem isBeltramiIsoparametric_of_isCartanMunznerFun {g : ℕ} {c : ℝ} {F : E → ℝ}
    (hF : IsCartanMunznerFun g c F) (hne : ∃ p q : sphere (0 : E) 1, (F ∘ ι) p ≠ (F ∘ ι) q) :
    IsBeltramiIsoparametric (𝓡 d) (F ∘ ι) := by
  obtain ⟨_, hsmooth, _, _, _⟩ := (isCartanMunznerFun_iff g c F).1 hF
  rw [isBeltramiIsoparametric_iff]
  refine ⟨hsmooth.contMDiff.comp (contMDiff_coe_sphere.of_le le_top), hne,
    fun t ↦ (g : ℝ) ^ 2 * (1 - t ^ 2), fun t ↦ c - (g : ℝ) * ((d : ℝ) - 1 + (g : ℝ)) * t,
    ?_, ?_, beltramiFirst_sphere_of_isCartanMunznerFun hF,
    beltramiSecond_sphere_of_isCartanMunznerFun hF⟩
  · exact contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2))
  · exact contDiff_const.sub (contDiff_const.mul contDiff_id)

/-- **Automatic non-constancy on `S^d`**: if `IsCartanMunznerFun g c F` on `E` with
`dim E = d + 1`, `1 ≤ d`, and `|c| < g (d - 1 + g)`, then the restriction `F ∘ (↑)` is
non-constant on `S^d` (since a constant restriction has `Δ₁ V = 0`, forcing `V = ±1`, and
`Δ₂ V = 0`, forcing `c = ± g (d - 1 + g)`). -/
theorem exists_ne_of_isCartanMunznerFun_of_abs_lt {g : ℕ} {c : ℝ} {F : E → ℝ}
    (hF : IsCartanMunznerFun g c F) (hd : 1 ≤ d)
    (hc : |c| < (g : ℝ) * ((d : ℝ) - 1 + (g : ℝ))) :
    ∃ p q : sphere (0 : E) 1, (F ∘ ι) p ≠ (F ∘ ι) q := by
  -- Step 1: pick a unit vector `p₀ ∈ S^d` using `dim E = d + 1 ≥ 2`.
  have hfin : finrank ℝ E = d + 1 := Fact.out
  have hpos_dim : 0 < finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos_dim
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let p₀ : sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩
  -- Step 2: if `F ∘ ι` were constant, both Beltrami parameters vanish at `p₀`.
  by_contra hconst
  push Not at hconst
  have hfeq : F ∘ ι = fun _ : sphere (0 : E) 1 ↦ (F ∘ ι) p₀ :=
    funext fun q ↦ hconst q p₀
  have h1 := beltramiFirst_sphere_of_isCartanMunznerFun (d := d) hF p₀
  have h2 := beltramiSecond_sphere_of_isCartanMunznerFun (d := d) hF p₀
  rw [hfeq, beltramiFirst_const] at h1
  rw [hfeq, beltramiSecond_const] at h2
  -- Step 3: `Δ₁ = 0` forces `|(F ∘ ι) p₀| = 1` and `Δ₂ = 0` forces `|c| = g (d - 1 + g)`.
  have hg_pos : (0 : ℝ) < (g : ℝ) := by
    have hg1 : 1 ≤ g := ((isCartanMunznerFun_iff g c F).1 hF).1
    exact Nat.cast_pos.2 (by omega)
  have hv_sq : ((F ∘ ι) p₀) ^ 2 = 1 := by
    have hmul : (g : ℝ) ^ 2 * (1 - ((F ∘ ι) p₀) ^ 2) = 0 := h1.symm
    have hsub : 1 - ((F ∘ ι) p₀) ^ 2 = 0 :=
      (mul_eq_zero.1 hmul).resolve_left (pow_ne_zero 2 hg_pos.ne')
    linarith
  have hd_cast : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
  have hcoeff_nonneg : 0 ≤ (g : ℝ) * ((d : ℝ) - 1 + (g : ℝ)) := by nlinarith
  have hc_eq : c = (g : ℝ) * ((d : ℝ) - 1 + (g : ℝ)) * (F ∘ ι) p₀ := by linarith
  have habs_v : |(F ∘ ι) p₀| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, hv_sq, Real.sqrt_one]
  have habs_c : |c| = (g : ℝ) * ((d : ℝ) - 1 + (g : ℝ)) := by
    rw [hc_eq, abs_mul, abs_of_nonneg hcoeff_nonneg, habs_v, mul_one]
  linarith

/-- Combining `exists_ne_of_isCartanMunznerFun_of_abs_lt` and
`isBeltramiIsoparametric_of_isCartanMunznerFun`: when `1 ≤ d` and `|c| < g (d - 1 + g)`, any
Cartan–Münzner function restricts to a Beltrami isoparametric function on `S^d`. -/
theorem isBeltramiIsoparametric_of_isCartanMunznerFun_of_abs_lt {g : ℕ} {c : ℝ} {F : E → ℝ}
    (hF : IsCartanMunznerFun g c F) (hd : 1 ≤ d)
    (hc : |c| < (g : ℝ) * ((d : ℝ) - 1 + (g : ℝ))) :
    IsBeltramiIsoparametric (𝓡 d) (F ∘ ι) :=
  isBeltramiIsoparametric_of_isCartanMunznerFun hF
    (exists_ne_of_isCartanMunznerFun_of_abs_lt hF hd hc)

end SphericalCartanMunzner

/-! ### 4. Unit Height Functions (`g = 1, c = 0`) -/

section HeightFunctions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Linear height functions (`g = 1, c = 0`)**: for any unit vector `a ∈ E`, the linear
height function `z ↦ ⟪z, a⟫` is a Cartan–Münzner function with degree `g = 1` and constant
`c = 0`. -/
theorem isCartanMunznerFun_height {a : E} (ha : ‖a‖ = 1) :
    IsCartanMunznerFun 1 0 (fun z : E ↦ inner ℝ z a) := by
  let L : E →L[ℝ] ℝ := innerSL ℝ a
  have hfun : (fun z : E ↦ inner ℝ z a) = fun z ↦ L z := by
    funext z
    exact real_inner_comm a z
  have hgrad : ∀ x : E, gradient (fun z : E ↦ inner ℝ z a) x = a := by
    intro x
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [toDual_gradient, hfun, L.fderiv]
    ext v
    simp only [L, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hlap : ∀ x : E, Δ (fun z : E ↦ inner ℝ z a) x = 0 := by
    intro x
    rw [TauCeti.laplacian_eq_traceL, hfun]
    have hfd : fderiv ℝ (fun z : E ↦ L z) = fun _ : E ↦ L := funext fun _ ↦ L.fderiv
    rw [hfd, fderiv_const_apply, ContinuousLinearMap.map_zero]
  rw [isCartanMunznerFun_iff]
  refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
  · rw [hfun]
    exact L.contDiff
  · intro t x
    rw [real_inner_smul_left, pow_one]
  · intro x
    rw [hgrad x, ha]
    norm_num
  · intro x
    rw [hlap x, zero_mul]

/-- **Spherical height functions on `S^d` (`d ≥ 1`)**: for any unit vector `a ∈ E`
where `dim E = d + 1` and `1 ≤ d`, the spherical height function `p ↦ ⟪(p : E), a⟫` is globally
Beltrami isoparametric on `S^d`. -/
theorem isBeltramiIsoparametric_height {d : ℕ} [Fact (finrank ℝ E = d + 1)] (hd : 1 ≤ d)
    {a : E} (ha : ‖a‖ = 1) :
    IsBeltramiIsoparametric (𝓡 d) (fun p : sphere (0 : E) 1 ↦ inner ℝ (p : E) a) := by
  have hcm := isCartanMunznerFun_height ha
  have hd_cast : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
  have hc : |(0 : ℝ)| < ((1 : ℕ) : ℝ) * ((d : ℝ) - 1 + ((1 : ℕ) : ℝ)) := by
    rw [abs_zero]
    push_cast
    linarith
  exact isBeltramiIsoparametric_of_isCartanMunznerFun_of_abs_lt hcm hd hc

end HeightFunctions

end PaperLib.Isoparametric

end
