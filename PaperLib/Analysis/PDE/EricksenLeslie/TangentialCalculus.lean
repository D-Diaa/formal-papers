module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Round Surface Measure and Extrinsic Tangential Calculus on the Two-Sphere

Ambient $\mathbb{R}^3$ unit-sphere geometry, extrinsic coordinate and tangential differential
operators bridged to `TauCeti.coordinateDeriv`, `Laplacian.laplacian`, and
`TauCeti.Manifold.mgradient`, the round surface measure `sphereMeasure2` of area $4\pi$, uniform
ball absolute continuity, $\mathrm{SO}(3)$ Killing rotational integration by parts, tangential
integration by parts, surface-locality, commutator, and Green's first identity on $\mathbb{S}^2$
under standard Lean axioms.

## Main declarations

- `PaperLib.EricksenLeslie.Vec3`, `PaperLib.EricksenLeslie.northPole`,
  `PaperLib.EricksenLeslie.eastPole`, `PaperLib.EricksenLeslie.tangentProj`,
  `PaperLib.EricksenLeslie.coordPartialDeriv`, `PaperLib.EricksenLeslie.sphereGrad`,
  `PaperLib.EricksenLeslie.sphereLaplacian`, `PaperLib.EricksenLeslie.sphereVecGrad`,
  `PaperLib.EricksenLeslie.sphereVecGradNormSq`, `PaperLib.EricksenLeslie.sphereVecLaplacian`,
  `PaperLib.EricksenLeslie.sphereTension`: $\mathbb{R}^3$ poles, orthogonal tangent projection,
  and extrinsic tangential calculus.
- `PaperLib.EricksenLeslie.sphereGrad_coord`,
  `PaperLib.EricksenLeslie.sphereGrad_coord_eastPole_ne_zero`,
  `PaperLib.EricksenLeslie.sphereLaplacian_coord`,
  `PaperLib.EricksenLeslie.sphereLaplacian_coord_northPole`,
  `PaperLib.EricksenLeslie.sphereLaplacian_coord_northPole_ne_zero`,
  `PaperLib.EricksenLeslie.sphereTension_id_eq_zero`,
  `PaperLib.EricksenLeslie.exists_sphere_map_sphereTension_ne_zero`,
  `PaperLib.EricksenLeslie.killingDerivScalar_coord_eastPole`: coordinate formulas and
  non-vanishing witnesses on $\mathbb{S}^2$.
- `PaperLib.EricksenLeslie.sphereMeasure2`, `PaperLib.EricksenLeslie.sphereL2NormSq`,
  `PaperLib.EricksenLeslie.exists_small_ball_setIntegral_lt`,
  `PaperLib.EricksenLeslie.exists_uniform_small_ball_setIntegral_lt`,
  `PaperLib.EricksenLeslie.killingDerivScalar`,
  `PaperLib.EricksenLeslie.integral_killingDerivScalar_eq_zero`,
  `PaperLib.EricksenLeslie.integral_sphereGrad_eq_two_mul`,
  `PaperLib.EricksenLeslie.sphereGrad_eq_of_eq_on_sphere`,
  `PaperLib.EricksenLeslie.sphereGrad_comm_on`,
  `PaperLib.EricksenLeslie.sphereLaplacian_eq_sum_sphereGrad_on_sphere`,
  `PaperLib.EricksenLeslie.sphereLaplacian_eq_of_eq_on_sphere`,
  `PaperLib.EricksenLeslie.integral_sum_sphereGrad_mul_eq_neg_laplacian`: round surface measure
  and spherical integration by parts.

## References

- J. Eells & J. H. Sampson, *Harmonic Mappings of Riemannian Manifolds*, Amer. J. Math. **86**
  (1964), no. 1, 109, doi:10.2307/2373037.
- D. Gilbarg & N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer Berlin Heidelberg, 2001, doi:10.1007/978-3-642-61798-0.
- F. Hélein, *Regularity of weakly harmonic maps from a surface into a manifold with symmetries*,
  Manuscripta Math. **70** (1991), no. 1, 203–218, doi:10.1007/bf02568371.
- L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer Berlin
  Heidelberg, 2007, doi:10.1007/978-3-540-49938-1.
- R. Schoen & K. Uhlenbeck, *A regularity theory for harmonic maps*, J. Differential Geom. **17**
  (1982), no. 2, 307–335, doi:10.4310/jdg/1214436923.
- M. Struwe, *On the evolution of harmonic mappings of Riemannian surfaces*, Comment. Math. Helv.
  **60** (1985), no. 1, 558–581, doi:10.1007/bf02567432.
- M. E. Taylor, *Partial Differential Equations I*, Springer New York, 2010,
  doi:10.1007/978-1-4419-7055-8.
-/

public section

namespace PaperLib.EricksenLeslie

open MeasureTheory Filter Topology Bundle TauCeti
open scoped RealInnerProductSpace Pointwise Manifold

/-! ### Ambient $\mathbb{R}^3$ and unit-sphere geometry -/

/-- Euclidean three-space $\mathbb{R}^3$, modeled as `EuclideanSpace ℝ (Fin 3)`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- The north pole $e_3 = (0, 0, 1) \in \mathbb{R}^3$. -/
noncomputable def northPole : Vec3 := EuclideanSpace.single 2 (1 : ℝ)

/-- Definitional equation for `northPole`. -/
lemma northPole_def : northPole = EuclideanSpace.single 2 (1 : ℝ) := by rfl

/-- Coordinate evaluation of `northPole`. -/
@[simp, grind =] lemma northPole_apply (i : Fin 3) : northPole i = if i = 2 then 1 else 0 := by
  fin_cases i <;> simp [northPole_def]

/-- The Euclidean norm of `northPole` equals $1$. -/
@[simp, grind =] theorem norm_northPole : ‖northPole‖ = 1 := by simp [northPole_def]

/-- The north pole lies on the unit two-sphere $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
theorem northPole_mem_sphere : northPole ∈ Metric.sphere (0 : Vec3) 1 := by simp

/-- The equatorial east pole $e_1 = (1, 0, 0) \in \mathbb{R}^3$. -/
noncomputable def eastPole : Vec3 := EuclideanSpace.single 0 (1 : ℝ)

/-- Definitional equation for `eastPole`. -/
lemma eastPole_def : eastPole = EuclideanSpace.single 0 (1 : ℝ) := by rfl

/-- Coordinate evaluation of `eastPole`. -/
@[simp, grind =] lemma eastPole_apply (i : Fin 3) : eastPole i = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [eastPole_def]

/-- The Euclidean norm of `eastPole` equals $1$. -/
@[simp, grind =] theorem norm_eastPole : ‖eastPole‖ = 1 := by simp [eastPole_def]

/-- The east pole lies on the unit two-sphere $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
theorem eastPole_mem_sphere : eastPole ∈ Metric.sphere (0 : Vec3) 1 := by simp

/-- The north pole and east pole are distinct points of $\mathbb{R}^3$. -/
theorem northPole_ne_eastPole : northPole ≠ eastPole := by
  intro h; have h0 := congrArg (fun v : Vec3 ↦ v 0) h; simp at h0

/-- Coordinate characterization $z \in \mathbb{S}^2 \iff z_0^2 + z_1^2 + z_2^2 = 1$ in `Vec3`. -/
theorem mem_sphere_zero_one_three_iff (z : Vec3) :
    z ∈ Metric.sphere (0 : Vec3) 1 ↔ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg z) zero_le_one, one_pow,
    EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

/-- Every point of the unit sphere $\mathbb{S}^2 \subset \mathbb{R}^3$ is nonzero. -/
theorem sphere_subset_compl_zero : Metric.sphere (0 : Vec3) 1 ⊆ ({(0 : Vec3)}ᶜ : Set Vec3) := by
  rintro z hz rfl; simp at hz

/-- Orthogonal projection $\Pi_z v := v - \langle z, v\rangle z$ onto $z^\perp$. -/
noncomputable def tangentProj (z v : Vec3) : Vec3 := v - ⟪z, v⟫ • z

/-- Explicit formula $\Pi_z v = v - \langle z, v\rangle z$ for `tangentProj`. -/
@[grind =] lemma tangentProj_apply (z v : Vec3) : tangentProj z v = v - ⟪z, v⟫ • z := by rfl

/-- The tangent projection of the zero vector vanishes. -/
@[simp, grind =] lemma tangentProj_zero (z : Vec3) : tangentProj z 0 = 0 := by
  simp [tangentProj_apply]

/-- For any unit vector $z \in \mathbb{S}^2$, `tangentProj z v` is orthogonal to $z$. -/
theorem inner_self_tangentProj {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) (v : Vec3) :
    ⟪z, tangentProj z v⟫ = 0 := by
  have hzz : ⟪z, z⟫ = 1 := by simp [mem_sphere_zero_iff_norm.mp hz]
  rw [tangentProj_apply, inner_sub_right, real_inner_smul_right, hzz, mul_one, sub_self]

/-- Idempotence $\Pi_z(\Pi_z v) = \Pi_z v$ of `tangentProj` at every $z \in \mathbb{S}^2$. -/
theorem tangentProj_idem {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) (v : Vec3) :
    tangentProj z (tangentProj z v) = tangentProj z v := by
  rw [tangentProj_apply z (tangentProj z v), inner_self_tangentProj hz v, zero_smul, sub_zero]

/-! ### Extrinsic coordinate and tangential differential operators -/

private lemma diffAt_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {W : Set E} (hW : IsOpen W) {f : E → F}
    (hf : ContDiffOn ℝ 1 f W) {x : E} (hx : x ∈ W) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero

private lemma cont_sphere_of_contOn {W : Set Vec3} (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W)
    {f : Vec3 → ℝ} (hf : ContinuousOn f W) :
    Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦ f z.1) :=
  hf.comp_continuous continuous_subtype_val fun z ↦ hW_sub z.2

/-- $i$-th coordinate partial derivative $\partial_i f(x)$ via `TauCeti.coordinateDeriv [i]`. -/
noncomputable def coordPartialDeriv (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  TauCeti.coordinateDeriv [i] f x

/-- Definitional equation for `coordPartialDeriv` via `TauCeti.coordinateDeriv`. -/
lemma coordPartialDeriv_def (i : Fin 3) (f : Vec3 → ℝ) :
    coordPartialDeriv i f = TauCeti.coordinateDeriv [i] f := by rfl

/-- Pointwise Fréchet-derivative evaluation of `coordPartialDeriv`. -/
lemma coordPartialDeriv_apply (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) :
    coordPartialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [coordPartialDeriv_def, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

/-- Coordinate partial derivatives of a constant function vanish identically. -/
@[simp] lemma coordPartialDeriv_const (i : Fin 3) (c : ℝ) (x : Vec3) :
    coordPartialDeriv i (fun _ ↦ c) x = 0 := by
  rw [coordPartialDeriv_def, TauCeti.coordinateDeriv_const c (List.cons_ne_nil i []), Pi.zero_apply]

/-- Coordinate partial derivative $\partial_a (y \mapsto y_b)(x) = \delta_{ab}$. -/
lemma coordPartialDeriv_coord_eq (a b : Fin 3) (x : Vec3) :
    coordPartialDeriv a (fun y : Vec3 ↦ y b) x = if a = b then 1 else 0 := by
  rw [show (fun y : Vec3 ↦ y b) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) b) from rfl,
    coordPartialDeriv_apply, (EuclideanSpace.proj (𝕜 := ℝ) b).fderiv]
  fin_cases a <;> fin_cases b <;> simp

private lemma differentiableAt_coord (b : Fin 3) (x : Vec3) :
    DifferentiableAt ℝ (fun y : Vec3 ↦ y b) x := (EuclideanSpace.proj (𝕜 := ℝ) b).differentiableAt

/-- Leibniz product rule for `coordPartialDeriv` at a point of differentiability. -/
lemma coordPartialDeriv_mul_eq (i : Fin 3) {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartialDeriv i (fun y ↦ f y * g y) x =
      f x * coordPartialDeriv i g x + g x * coordPartialDeriv i f x := by
  rw [coordPartialDeriv_apply, coordPartialDeriv_apply, coordPartialDeriv_apply,
    fderiv_fun_mul hf hg]; simp [smul_eq_mul]

/-- Linearity of `coordPartialDeriv` over finite sums of differentiable functions. -/
lemma coordPartialDeriv_finset_sum {ι : Type*} (s : Finset ι) (i : Fin 3)
    {f : ι → Vec3 → ℝ} {x : Vec3} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    coordPartialDeriv i (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, coordPartialDeriv i (f a) x := by
  simp_rw [coordPartialDeriv_apply]; rw [fderiv_fun_sum hf, FunLike.coe_sum, Finset.sum_apply]

/-- Local $C^k$ regularity of `coordPartialDeriv a h` on an open set $W$ for $h \in C^{k+1}(W)$. -/
lemma contDiffOn_coordPartialDeriv_local (a : Fin 3) {k : ℕ} {W : Set Vec3} (hW_open : IsOpen W)
    {h : Vec3 → ℝ} (hh : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) h W) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (coordPartialDeriv a h) W := by
  rw [show coordPartialDeriv a h =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)) (fderiv ℝ h x) from
    funext (coordPartialDeriv_apply a h)]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)).contDiff.comp_contDiffOn
    (hh.fderiv_of_isOpen hW_open (m := (k : WithTop ℕ∞)) (by norm_cast))

/-- Extrinsic tangential spherical gradient $\nabla_{\mathbb{S}^2} f(x) \in \mathbb{R}^3$. -/
noncomputable def sphereGrad (f : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i ↦ coordPartialDeriv i f x - (∑ j : Fin 3, coordPartialDeriv j f x * x j) * x i

/-- Definitional equation for `sphereGrad`. -/
lemma sphereGrad_def (f : Vec3 → ℝ) (x : Vec3) : sphereGrad f x = WithLp.toLp 2 fun i ↦
    coordPartialDeriv i f x - (∑ j : Fin 3, coordPartialDeriv j f x * x j) * x i := by rfl

/-- Componentwise formula for `sphereGrad`. -/
@[simp, grind =] lemma sphereGrad_apply (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) : sphereGrad f x i =
    coordPartialDeriv i f x - (∑ j : Fin 3, coordPartialDeriv j f x * x j) * x i := by rfl

/-- The spherical gradient of a constant function vanishes identically. -/
@[simp] theorem sphereGrad_const (c : ℝ) (x : Vec3) : sphereGrad (fun _ ↦ c) x = 0 := by
  ext i; simp

/-- Tangentiality $\langle \nabla_{\mathbb{S}^2} f(z), z\rangle = 0$ on $\mathbb{S}^2$. -/
theorem sphereGrad_inner_self (f : Vec3 → ℝ) {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    ⟪sphereGrad f z, z⟫ = 0 := by
  have hnorm := (mem_sphere_zero_one_three_iff z).mp hz
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, sphereGrad_apply]
  linear_combination -(coordPartialDeriv 0 f z * z 0 + coordPartialDeriv 1 f z * z 1 +
    coordPartialDeriv 2 f z * z 2) * hnorm

/-- Agreement of `sphereGrad f x` with the tangent projection of the Euclidean gradient
$\Pi_{T_x\mathbb{S}^2}(\nabla_{\mathbb{R}^3} f(x))$ for every $f : \mathbb{R}^3 \to \mathbb{R}$
and $x \in \mathbb{R}^3$. -/
theorem sphereGrad_eq_tangentProj_gradient {f : Vec3 → ℝ} {x : Vec3} :
    sphereGrad f x = tangentProj x (gradient f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · have hfd : fderiv ℝ f x = InnerProductSpace.toDual ℝ Vec3 (gradient f x) :=
      hf.hasGradientAt.hasFDerivAt.fderiv
    have hcomp : ∀ i : Fin 3, gradient f x i = coordPartialDeriv i f x := fun i ↦ by
      rw [coordPartialDeriv_apply, hfd, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
      fin_cases i <;> simp
    ext i
    rw [sphereGrad_apply, tangentProj_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, hcomp i]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, hcomp j]
  · have hfd : fderiv ℝ f x = 0 := fderiv_zero_of_not_differentiableAt hf
    have hgrad : gradient f x = 0 := by
      simp [gradient, hfd]
    have hcpd : ∀ i : Fin 3, coordPartialDeriv i f x = 0 := fun i ↦ by
      simp [coordPartialDeriv_apply, hfd]
    ext i
    simp [sphereGrad_apply, hcpd, hgrad]

/-- Directional derivative agreement $\langle \nabla_{\mathbb{S}^2} f(x), v\rangle = Df(x)(v)$
for every $f : \mathbb{R}^3 \to \mathbb{R}$, $x \in \mathbb{R}^3$, and vector $v$ orthogonal to $x$
(in particular $v \in T_x\mathbb{S}^2$ when $x \in \mathbb{S}^2$). -/
theorem inner_sphereGrad_eq_fderiv {f : Vec3 → ℝ} {x v : Vec3} (hv : ⟪x, v⟫ = 0) :
    ⟪sphereGrad f x, v⟫ = fderiv ℝ f x v := by
  rw [sphereGrad_eq_tangentProj_gradient, tangentProj_apply, inner_sub_left,
    real_inner_smul_left, hv, mul_zero, sub_zero]
  by_cases hf : DifferentiableAt ℝ f x
  · have hfd : fderiv ℝ f x = InnerProductSpace.toDual ℝ Vec3 (gradient f x) :=
      hf.hasGradientAt.hasFDerivAt.fderiv
    rw [hfd, InnerProductSpace.toDual_apply_apply]
  · have hfd : fderiv ℝ f x = 0 := fderiv_zero_of_not_differentiableAt hf
    have hgrad : gradient f x = 0 := by
      simp [gradient, hfd]
    simp [hfd, hgrad]

/-- Spherical gradient of a linear height function $h_a(y) = \langle a, y\rangle$:
$\nabla_{\mathbb{S}^2} h_a(x) = \Pi_{T_x\mathbb{S}^2}(a) = a - \langle x, a\rangle x$. -/
theorem sphereGrad_inner (a x : Vec3) : sphereGrad (fun y ↦ ⟪a, y⟫) x = tangentProj x a := by
  have hgrad : HasGradientAt (fun y : Vec3 ↦ ⟪a, y⟫) a x :=
    hasGradientAt_iff_hasFDerivAt.mpr (InnerProductSpace.toDual ℝ Vec3 a).hasFDerivAt
  rw [sphereGrad_eq_tangentProj_gradient, hgrad.gradient]

/-- Ambient dimension witness $\dim_{\mathbb{R}} \mathbb{R}^3 = 2 + 1$ for `TauCeti`. -/
scoped instance instFactFinrankVec3 : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩

/-- Bridge between `TauCeti`'s `Manifold.mgradient (𝓡 2)` and `sphereGrad` on height functions. -/
theorem mvfderiv_coe_mgradient_inner_eq_sphereGrad (a : Vec3) (p : Metric.sphere (0 : Vec3) 1) :
    mvfderiv (𝓡 2) ((↑) : Metric.sphere (0 : Vec3) 1 → Vec3) p
        (Manifold.mgradient (𝓡 2) (fun q : Metric.sphere (0 : Vec3) 1 ↦ ⟪a, (q : Vec3)⟫) p) =
      sphereGrad (fun y ↦ ⟪a, y⟫) p.1 := by
  rw [TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere a p, sphereGrad_inner,
    tangentProj_apply, real_inner_comm]

/-- Spherical gradient of a coordinate function:
$(\nabla_{\mathbb{S}^2} y_\alpha)(x)_i = \delta_{i\alpha} - x_\alpha x_i$. -/
theorem sphereGrad_coord (α : Fin 3) (x : Vec3) (i : Fin 3) :
    sphereGrad (fun y : Vec3 ↦ y α) x i = (if i = α then 1 else 0) - x α * x i := by
  simp only [sphereGrad_apply, coordPartialDeriv_coord_eq]
  fin_cases α <;> fin_cases i <;> simp

/-- Non-vanishing witness for `sphereGrad` on $\mathbb{S}^2$:
$\nabla_{\mathbb{S}^2} y_2(e_1) \ne 0$. -/
theorem sphereGrad_coord_eastPole_ne_zero : sphereGrad (fun y : Vec3 ↦ y 2) eastPole ≠ 0 := by
  intro h
  have h2 := congrArg (fun v : Vec3 ↦ v 2) h
  rw [sphereGrad_coord] at h2
  simp at h2

/-- Componentwise Leibniz rule for `sphereGrad` on products of differentiable functions. -/
theorem sphereGrad_mul {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    sphereGrad (fun y ↦ f y * g y) x i = f x * sphereGrad g x i + g x * sphereGrad f x i := by
  simp only [sphereGrad_apply, coordPartialDeriv_mul_eq _ hf hg, Fin.sum_univ_three]; ring

/-- Additivity
$\nabla_{\mathbb{S}^2}(f + g)(x) = \nabla_{\mathbb{S}^2} f(x) + \nabla_{\mathbb{S}^2} g(x)$
at a point of differentiability. -/
theorem sphereGrad_add {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    sphereGrad (fun y ↦ f y + g y) x = sphereGrad f x + sphereGrad g x := by
  ext i
  rw [PiLp.add_apply, sphereGrad_apply, sphereGrad_apply, sphereGrad_apply]
  simp_rw [coordPartialDeriv_apply, fderiv_fun_add hf hg, add_apply, Fin.sum_univ_three]
  ring

/-- Scalar linearity $\nabla_{\mathbb{S}^2}(c f)(x) = c\,\nabla_{\mathbb{S}^2} f(x)$
for every $c \in \mathbb{R}$, $f : \mathbb{R}^3 \to \mathbb{R}$, and $x \in \mathbb{R}^3$. -/
theorem sphereGrad_smul (c : ℝ) (f : Vec3 → ℝ) (x : Vec3) :
    sphereGrad (fun y ↦ c * f y) x = c • sphereGrad f x := by
  by_cases hc : c = 0
  · subst hc; ext i; simp
  · by_cases hf : DifferentiableAt ℝ f x
    · have hsmul : fderiv ℝ (fun y ↦ c * f y) x = c • fderiv ℝ f x := fderiv_const_mul hf c
      ext i
      rw [PiLp.smul_apply, smul_eq_mul, sphereGrad_apply, sphereGrad_apply]
      simp_rw [coordPartialDeriv_apply, hsmul, smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := fun h ↦
        hf (by simpa [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹)
      have hfd₁ : fderiv ℝ f x = 0 := fderiv_zero_of_not_differentiableAt hf
      have hfd₂ : fderiv ℝ (fun y ↦ c * f y) x = 0 := fderiv_zero_of_not_differentiableAt hcf
      ext i
      simp [sphereGrad_apply, coordPartialDeriv_apply, hfd₁, hfd₂]

/-- Componentwise linearity of `sphereGrad` over finite sums of differentiable functions. -/
theorem sphereGrad_finset_sum_apply {ι : Type*} (s : Finset ι) {f : ι → Vec3 → ℝ} {z : Vec3}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) z) (i : Fin 3) :
    sphereGrad (fun y ↦ ∑ a ∈ s, f a y) z i = ∑ a ∈ s, sphereGrad (f a) z i := by
  simp only [sphereGrad_apply, coordPartialDeriv_finset_sum s _ hf]
  simp_rw [Finset.sum_mul, Finset.sum_sub_distrib]; congr 1; exact Finset.sum_comm

private lemma continuous_coord_sphere (i : Fin 3) :
    Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦ z.1 i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val

/-- Continuity of `z ↦ sphereGrad h z.1 i` on $\mathbb{S}^2$ for $h \in C^1(W)$. -/
lemma continuous_sphereGrad_on_sphere {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {h : Vec3 → ℝ} (hh : ContDiffOn ℝ 1 h W)
    (i : Fin 3) : Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦ sphereGrad h z.1 i) := by
  have hp : ∀ a : Fin 3, Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦
      coordPartialDeriv a h z.1) := fun a ↦ cont_sphere_of_contOn hW_sub
    (contDiffOn_coordPartialDeriv_local a (k := 0) hW_open (by simpa using hh)).continuousOn
  simp_rw [sphereGrad_apply]
  exact (hp i).sub ((continuous_finsetSum _ fun j _ ↦
    (hp j).mul (continuous_coord_sphere j)).mul (continuous_coord_sphere i))

/-- Local $C^1$ regularity of `y ↦ sphereGrad g y i` on an open set $W$ for $g \in C^2(W)$. -/
lemma contDiffOn_sphereGrad_c1 {W : Set Vec3} (hW_open : IsOpen W)
    {g : Vec3 → ℝ} (hg : ContDiffOn ℝ 2 g W) (i : Fin 3) :
    ContDiffOn ℝ 1 (fun y ↦ sphereGrad g y i) W := by
  have hp : ∀ c : Fin 3, ContDiffOn ℝ 1 (coordPartialDeriv c g) W := fun c ↦
    contDiffOn_coordPartialDeriv_local c (k := 1) hW_open (by simpa using hg)
  rw [show (fun y ↦ sphereGrad g y i) =
      fun y ↦ coordPartialDeriv i g y - (∑ c : Fin 3, coordPartialDeriv c g y * y c) * y i from
    funext fun y ↦ sphereGrad_apply g y i]
  exact (hp i).sub ((ContDiffOn.sum fun c _ ↦
    (hp c).mul (EuclideanSpace.proj (𝕜 := ℝ) c).contDiff.contDiffOn).mul
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn)

/-- Extrinsic spherical Laplace–Beltrami operator $\Delta_{\mathbb{S}^2} f(x)$. -/
noncomputable def sphereLaplacian (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  (∑ i : Fin 3, coordPartialDeriv i (coordPartialDeriv i f) x) -
    (∑ i : Fin 3, ∑ j : Fin 3, x i * x j * coordPartialDeriv i (coordPartialDeriv j f) x) -
    2 * ∑ i : Fin 3, x i * coordPartialDeriv i f x

/-- Explicit coordinate expansion of `sphereLaplacian`. -/
@[grind =] lemma sphereLaplacian_apply (f : Vec3 → ℝ) (x : Vec3) : sphereLaplacian f x =
    (∑ i : Fin 3, coordPartialDeriv i (coordPartialDeriv i f) x) -
      (∑ i : Fin 3, ∑ j : Fin 3, x i * x j * coordPartialDeriv i (coordPartialDeriv j f) x) -
      2 * ∑ i : Fin 3, x i * coordPartialDeriv i f x := by rfl

/-- The spherical Laplacian of a constant scalar function vanishes identically. -/
@[simp] theorem sphereLaplacian_const (c : ℝ) (x : Vec3) :
    sphereLaplacian (fun _ ↦ c) x = 0 := by
  have h1 : ∀ i, coordPartialDeriv i (fun _ ↦ c) = fun _ ↦ 0 := fun i ↦
    funext (coordPartialDeriv_const i c)
  simp [sphereLaplacian_apply, h1]

/-- Decomposition of `sphereLaplacian f x` in terms of `Laplacian.laplacian f x` on $W$. -/
theorem sphereLaplacian_eq_laplacian_sub {W : Set Vec3} (hW_open : IsOpen W)
    {f : Vec3 → ℝ} (hf : ContDiffOn ℝ 2 f W) {x : Vec3} (hx : x ∈ W) :
    sphereLaplacian f x = Laplacian.laplacian f x -
      (∑ i : Fin 3, ∑ j : Fin 3, x i * x j * coordPartialDeriv i (coordPartialDeriv j f) x) -
      2 * ∑ i : Fin 3, x i * coordPartialDeriv i f x := by
  have hdf := ((hf.contDiffAt (hW_open.mem_nhds hx)).fderiv_right (m := 1)
    (by norm_cast)).differentiableAt one_ne_zero
  rw [sphereLaplacian_apply,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hdf]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordPartialDeriv_apply, funext (coordPartialDeriv_apply i f), EuclideanSpace.basisFun_apply]

/-- Spherical Laplacian of a coordinate function:
$\Delta_{\mathbb{S}^2}(y \mapsto y_\alpha)(x) = -2 x_\alpha$. -/
theorem sphereLaplacian_coord (α : Fin 3) (x : Vec3) :
    sphereLaplacian (fun y : Vec3 ↦ y α) x = -2 * x α := by
  have h2 : ∀ i j : Fin 3,
      coordPartialDeriv i (coordPartialDeriv j (fun y : Vec3 ↦ y α)) x = 0 := fun i j ↦ by
    have hconst : coordPartialDeriv j (fun y : Vec3 ↦ y α) = fun _ ↦ if j = α then 1 else 0 :=
      funext fun y ↦ coordPartialDeriv_coord_eq j α y
    rw [hconst, coordPartialDeriv_const]
  rw [sphereLaplacian_apply]
  simp only [h2, mul_zero, Finset.sum_const_zero, sub_zero, zero_sub, coordPartialDeriv_coord_eq]
  fin_cases α <;> simp

/-- Evaluation of `sphereLaplacian` on the height function at the north pole:
$\Delta_{\mathbb{S}^2}(y \mapsto y_2)(e_3) = -2$. -/
theorem sphereLaplacian_coord_northPole :
    sphereLaplacian (fun y : Vec3 ↦ y 2) northPole = -2 := by
  simp [sphereLaplacian_coord]

/-- Non-vanishing witness for `sphereLaplacian` on $\mathbb{S}^2$:
$\Delta_{\mathbb{S}^2}(y \mapsto y_2)(e_3) \ne 0$. -/
theorem sphereLaplacian_coord_northPole_ne_zero :
    sphereLaplacian (fun y : Vec3 ↦ y 2) northPole ≠ 0 := by
  rw [sphereLaplacian_coord_northPole]
  norm_num

/-- $i$-th tangential gradient vector $(\nabla_{\mathbb{S}^2} d)_i(x) \in \mathbb{R}^3$. -/
noncomputable def sphereVecGrad (i : Fin 3) (d : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun α ↦ sphereGrad (fun y ↦ d y α) x i

/-- Definitional equation for `sphereVecGrad`. -/
lemma sphereVecGrad_def (i : Fin 3) (d : Vec3 → Vec3) (x : Vec3) :
    sphereVecGrad i d x = WithLp.toLp 2 fun α ↦ sphereGrad (fun y ↦ d y α) x i := by rfl

/-- Componentwise evaluation of `sphereVecGrad`. -/
@[simp, grind =] lemma sphereVecGrad_apply (i : Fin 3) (d : Vec3 → Vec3) (x : Vec3) (α : Fin 3) :
    sphereVecGrad i d x α = sphereGrad (fun y ↦ d y α) x i := by rfl

/-- Squared Frobenius norm $|\nabla_{\mathbb{S}^2} d(x)|^2$. -/
noncomputable def sphereVecGradNormSq (d : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, ‖sphereVecGrad i d x‖ ^ 2

/-- Definitional equation for `sphereVecGradNormSq`. -/
lemma sphereVecGradNormSq_def (d : Vec3 → Vec3) :
    sphereVecGradNormSq d = fun x ↦ ∑ i : Fin 3, ‖sphereVecGrad i d x‖ ^ 2 := by rfl

/-- Pointwise evaluation of `sphereVecGradNormSq`. -/
@[grind =] lemma sphereVecGradNormSq_apply (d : Vec3 → Vec3) (x : Vec3) :
    sphereVecGradNormSq d x = ∑ i : Fin 3, ‖sphereVecGrad i d x‖ ^ 2 := by rfl

/-- Componentwise spherical Laplace–Beltrami operator $\Delta_{\mathbb{S}^2} d(x)$. -/
noncomputable def sphereVecLaplacian (d : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun α ↦ sphereLaplacian (fun y ↦ d y α) x

/-- Definitional equation for `sphereVecLaplacian`. -/
lemma sphereVecLaplacian_def (d : Vec3 → Vec3) (x : Vec3) :
    sphereVecLaplacian d x = WithLp.toLp 2 fun α ↦ sphereLaplacian (fun y ↦ d y α) x := by rfl

/-- Componentwise evaluation of `sphereVecLaplacian`. -/
@[simp, grind =] lemma sphereVecLaplacian_apply (d : Vec3 → Vec3) (x : Vec3) (α : Fin 3) :
    sphereVecLaplacian d x α = sphereLaplacian (fun y ↦ d y α) x := by rfl

/-- Spherical harmonic-map tension field $\tau_{\mathbb{S}^2}(d)(x)$. -/
noncomputable def sphereTension (d : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  sphereVecLaplacian d x + sphereVecGradNormSq d x • d x

/-- Definitional equation for `sphereTension`. -/
lemma sphereTension_def (d : Vec3 → Vec3) :
    sphereTension d = fun x ↦ sphereVecLaplacian d x + sphereVecGradNormSq d x • d x := by rfl

/-- Pointwise evaluation of `sphereTension`. -/
@[grind =] lemma sphereTension_apply (d : Vec3 → Vec3) (x : Vec3) :
    sphereTension d x = sphereVecLaplacian d x + sphereVecGradNormSq d x • d x := by rfl

/-- The identity map on $\mathbb{S}^2$ has vanishing harmonic-map tension field
$\tau_{\mathbb{S}^2}(\mathrm{id})(z) = 0$. -/
theorem sphereTension_id_eq_zero {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    sphereTension (fun y : Vec3 ↦ y) z = 0 := by
  have hnorm := (mem_sphere_zero_one_three_iff z).mp hz
  have hgrad_sq : sphereVecGradNormSq (fun y : Vec3 ↦ y) z = 2 := by
    rw [sphereVecGradNormSq_apply]
    have hi : ∀ i : Fin 3, ‖sphereVecGrad i (fun y : Vec3 ↦ y) z‖ ^ 2 = 1 - z i ^ 2 := fun i ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, sphereVecGrad_apply,
        sphereGrad_coord]
      (fin_cases i <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
          Fin.reduceEq]) <;>
        first
        | linear_combination z 0 ^ 2 * hnorm
        | linear_combination z 1 ^ 2 * hnorm
        | linear_combination z 2 ^ 2 * hnorm
    simp only [Fin.sum_univ_three, hi]
    linear_combination -hnorm
  ext α
  rw [sphereTension_apply, hgrad_sq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    sphereVecLaplacian_apply, sphereLaplacian_coord, PiLp.zero_apply]
  ring

/-- Non-vanishing witness for `sphereTension`: the smooth unit-sphere map
$y \mapsto (\sin y_2, 0, \cos y_2)$ has nonzero tension at the north pole. -/
theorem exists_sphere_map_sphereTension_ne_zero :
    ∃ d : Vec3 → Vec3,
      (∀ y : Vec3, d y ∈ Metric.sphere (0 : Vec3) 1) ∧ sphereTension d northPole ≠ 0 := by
  let d : Vec3 → Vec3 := fun y ↦ WithLp.toLp 2 ![Real.sin (y 2), 0, Real.cos (y 2)]
  have hcomp0 : (fun y : Vec3 ↦ d y 0) = fun y ↦ Real.sin (y 2) := rfl
  have hcomp1 : (fun y : Vec3 ↦ d y 1) = fun _ ↦ 0 := rfl
  have hcomp2 : (fun y : Vec3 ↦ d y 2) = fun y ↦ Real.cos (y 2) := rfl
  have hcp_comp : ∀ (g : ℝ → ℝ) (g' : ℝ → ℝ),
      (∀ t : ℝ, HasDerivAt g (g' t) t) → ∀ (i : Fin 3) (x : Vec3),
        coordPartialDeriv i (fun y : Vec3 ↦ g (y 2)) x = if i = 2 then g' (x 2) else 0 := by
    intro g g' hg i x
    have hfd := (hg (x 2)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
    rw [coordPartialDeriv_apply, show (fun y : Vec3 ↦ g (y 2)) = g ∘ EuclideanSpace.proj (𝕜 := ℝ) 2
      from rfl, hfd.fderiv]
    fin_cases i <;> simp
  have hgrad_np : ∀ (g : ℝ → ℝ) (g' : ℝ → ℝ),
      (∀ t : ℝ, HasDerivAt g (g' t) t) → ∀ i : Fin 3,
        sphereGrad (fun y : Vec3 ↦ g (y 2)) northPole i = 0 := by
    intro g g' hg i
    rw [sphereGrad_apply]
    simp only [hcp_comp g g' hg, Fin.sum_univ_three, northPole_apply]
    fin_cases i <;> simp
  have hlap_np : ∀ (g : ℝ → ℝ) (g' : ℝ → ℝ),
      (∀ t : ℝ, HasDerivAt g (g' t) t) →
        sphereLaplacian (fun y : Vec3 ↦ g (y 2)) northPole = -2 * g' 1 := by
    intro g g' hg
    have h0 : coordPartialDeriv 0 (fun y : Vec3 ↦ g (y 2)) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [hcp_comp g g' hg]
    have h1 : coordPartialDeriv 1 (fun y : Vec3 ↦ g (y 2)) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [hcp_comp g g' hg]
    rw [sphereLaplacian_apply]
    simp [Fin.sum_univ_three, h0, h1, hcp_comp g g' hg]
  have hnorm_sq : sphereVecGradNormSq d northPole = 0 := by
    rw [sphereVecGradNormSq_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hv : sphereVecGrad i d northPole = 0 := by
      ext α
      fin_cases α
      · simpa [sphereVecGrad_apply, hcomp0] using hgrad_np Real.sin Real.cos Real.hasDerivAt_sin i
      · simp [sphereVecGrad_apply, hcomp1]
      · simpa [sphereVecGrad_apply, hcomp2] using
          hgrad_np Real.cos (fun t ↦ -Real.sin t) Real.hasDerivAt_cos i
    simp [hv]
  refine ⟨d, fun y ↦ ?_, fun h0 ↦ ?_⟩
  · rw [mem_sphere_zero_one_three_iff]
    simp [d]
  · have hc0 := congrArg (fun v : Vec3 ↦ v 0) h0
    have hc2 := congrArg (fun v : Vec3 ↦ v 2) h0
    rw [sphereTension_apply, hnorm_sq, zero_smul, add_zero, sphereVecLaplacian_apply, hcomp0,
      hlap_np Real.sin Real.cos Real.hasDerivAt_sin] at hc0
    rw [sphereTension_apply, hnorm_sq, zero_smul, add_zero, sphereVecLaplacian_apply, hcomp2,
      hlap_np Real.cos (fun t ↦ -Real.sin t) Real.hasDerivAt_cos] at hc2
    simp only [PiLp.zero_apply] at hc0 hc2
    have hsc := Real.sin_sq_add_cos_sq 1
    nlinarith

/-! ### Round surface measure `sphereMeasure2`, spherical $L^2$ norm, and ball continuity -/

/-- Unnormalized round surface measure $dv_0$ on $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
noncomputable def sphereMeasure2 : Measure (Metric.sphere (0 : Vec3) 1) :=
  (volume : Measure Vec3).toSphere

/-- Definitional equation for `sphereMeasure2`. -/
lemma sphereMeasure2_def : sphereMeasure2 = (volume : Measure Vec3).toSphere := by rfl

/-- `sphereMeasure2` is a finite Borel measure on $\mathbb{S}^2$. -/
instance instIsFiniteMeasureSphereMeasure2 : IsFiniteMeasure sphereMeasure2 := by
  rw [sphereMeasure2_def]; infer_instance

/-- `sphereMeasure2` assigns positive measure to nonempty open subsets of $\mathbb{S}^2$. -/
instance instIsOpenPosMeasureSphereMeasure2 : sphereMeasure2.IsOpenPosMeasure := by
  rw [sphereMeasure2_def]; infer_instance

/-- Total round surface area $dv_0(\mathbb{S}^2) = 4\pi$ of $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
@[simp, grind =] theorem sphereMeasure2_real_univ : sphereMeasure2.real Set.univ = 4 * Real.pi := by
  rw [sphereMeasure2_def, (volume : Measure Vec3).toSphere_real_apply_univ,
    finrank_euclideanSpace, Fintype.card_fin, Measure.real, EuclideanSpace.volume_ball_fin_three]
  have hpi : 0 ≤ Real.pi * 4 / 3 := by positivity
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal hpi, Nat.cast_ofNat]; ring

/-- Strict positivity $0 < dv_0(\mathbb{S}^2)$ of the round surface measure on $\mathbb{S}^2$. -/
theorem sphereMeasure2_univ_pos : 0 < sphereMeasure2 Set.univ :=
  isOpen_univ.measure_pos _ ⟨(⟨northPole, northPole_mem_sphere⟩ : Metric.sphere (0 : Vec3) 1),
    trivial⟩

/-- Every singleton $\{x\} \subseteq \mathbb{S}^2$ has zero `sphereMeasure2` measure. -/
theorem sphereMeasure2_singleton (x : Metric.sphere (0 : Vec3) 1) : sphereMeasure2 {x} = 0 := by
  rw [sphereMeasure2_def, (volume : Measure Vec3).toSphere_apply' (measurableSet_singleton x),
    Set.image_singleton]
  have hsub : Set.Ioo (0 : ℝ) 1 • ({x.1} : Set Vec3) ⊆
      (Submodule.span ℝ ({x.1} : Set Vec3) : Set Vec3) := by
    rintro y ⟨r, -, z, hz, rfl⟩; rw [Set.mem_singleton_iff] at hz; subst hz
    exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton x.1))
  have hne : Submodule.span ℝ ({x.1} : Set Vec3) ≠ ⊤ := fun htop ↦ by
    have hf : Module.finrank ℝ (Submodule.span ℝ ({x.1} : Set Vec3)) = 3 := by
      rw [htop, finrank_top, finrank_euclideanSpace, Fintype.card_fin]
    have hle : Module.finrank ℝ (Submodule.span ℝ ({x.1} : Set Vec3)) ≤ 1 := by
      simpa using finrank_span_le_card ({x.1} : Set Vec3) (R := ℝ)
    omega
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume _ hne), mul_zero]

/-- Integral of a constant scalar over $(\mathbb{S}^2, dv_0)$ equals $4\pi c$. -/
theorem integral_sphereMeasure2_const (c : ℝ) :
    (∫ _ : Metric.sphere (0 : Vec3) 1, c ∂sphereMeasure2) = 4 * Real.pi * c := by
  rw [integral_const, smul_eq_mul, sphereMeasure2_real_univ]

private lemma integrable_of_continuous_sphere {f : Metric.sphere (0 : Vec3) 1 → ℝ}
    (hf : Continuous f) : Integrable f sphereMeasure2 :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_sum_of_continuous_sphere {ι : Type*} (s : Finset ι)
    {f : ι → Metric.sphere (0 : Vec3) 1 → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ z, (∑ i ∈ s, f i z) ∂sphereMeasure2) = ∑ i ∈ s, ∫ z, f i z ∂sphereMeasure2 :=
  integral_finsetSum s fun i hi ↦ integrable_of_continuous_sphere (hf i hi)

/-- Spherical $L^2(\mathbb{S}^2, \mathbb{R}^3)$ squared norm $\|u\|_{L^2(\mathbb{S}^2)}^2$. -/
noncomputable def sphereL2NormSq (u : Vec3 → Vec3) : ℝ :=
  ∫ z : Metric.sphere (0 : Vec3) 1, ‖u z.1‖ ^ 2 ∂sphereMeasure2

/-- Integral representation of `sphereL2NormSq`. -/
@[grind =] lemma sphereL2NormSq_apply (u : Vec3 → Vec3) :
    sphereL2NormSq u = ∫ z : Metric.sphere (0 : Vec3) 1, ‖u z.1‖ ^ 2 ∂sphereMeasure2 := by rfl

/-- Nonnegativity $0 \le \|u\|_{L^2(\mathbb{S}^2)}^2$ of the spherical $L^2$ squared norm. -/
theorem sphereL2NormSq_nonneg (u : Vec3 → Vec3) : 0 ≤ sphereL2NormSq u := by
  rw [sphereL2NormSq_apply]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Shrinking-ball absolute continuity of `sphereMeasure2` integrals at $x_0 \in \mathbb{S}^2$. -/
theorem exists_small_ball_setIntegral_lt {f : Metric.sphere (0 : Vec3) 1 → ℝ}
    (hf_int : Integrable f sphereMeasure2) (x₀ : Vec3) (hx₀ : x₀ ∈ Metric.sphere (0 : Vec3) 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ r > 0,
      (∫ z in {z : Metric.sphere (0 : Vec3) 1 | ‖z.1 - x₀‖ < r}, f z ∂sphereMeasure2) < η := by
  let g : ℕ → Metric.sphere (0 : Vec3) 1 → ℝ := fun n ↦
    {z : Metric.sphere (0 : Vec3) 1 | ‖z.1 - x₀‖ < 1 / ((n : ℝ) + 1)}.indicator f
  have ho : ∀ r : ℝ, IsOpen {z : Metric.sphere (0 : Vec3) 1 | ‖z.1 - x₀‖ < r} := fun _ ↦
    isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const
  have hae : ∀ᵐ z ∂sphereMeasure2, Tendsto (fun n ↦ g n z) atTop (𝓝 0) := by
    have hne : ∀ᵐ z : Metric.sphere (0 : Vec3) 1 ∂sphereMeasure2, z ≠ ⟨x₀, hx₀⟩ := by
      rw [ae_iff (μ := sphereMeasure2)]
      simpa [Set.ofPred_eq_eq_singleton] using sphereMeasure2_singleton ⟨x₀, hx₀⟩
    filter_upwards [hne] with z hz
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (norm_sub_pos_iff.mpr fun h ↦ hz (Subtype.ext h))
    refine tendsto_const_nhds.congr' ?_; filter_upwards [Filter.Ici_mem_atTop N] with n hn
    refine (Set.indicator_of_notMem ?_ f).symm; simp only [Set.mem_ofPred_eq, not_lt]
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
  have hlim := tendsto_integral_of_dominated_convergence (fun z ↦ ‖f z‖)
    (fun n ↦ hf_int.aestronglyMeasurable.indicator (ho _).measurableSet) hf_int.norm
    (fun _ ↦ Eventually.of_forall fun z ↦ norm_indicator_le_norm_self f z) hae
  simp only [integral_zero] at hlim; obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
  exact ⟨1 / ((N : ℝ) + 1), by positivity, by rwa [← integral_indicator (ho _).measurableSet]⟩

/-- Uniform shrinking-ball absolute continuity of `sphereMeasure2` on compact $\mathbb{S}^2$. -/
theorem exists_uniform_small_ball_setIntegral_lt {f : Metric.sphere (0 : Vec3) 1 → ℝ}
    (hf_int : Integrable f sphereMeasure2) (hf_nn : ∀ z, 0 ≤ f z) {η : ℝ} (hη : 0 < η) :
    ∃ r₀ > 0, ∀ x₀ ∈ Metric.sphere (0 : Vec3) 1,
      (∫ z in {z : Metric.sphere (0 : Vec3) 1 | ‖z.1 - x₀‖ < r₀}, f z ∂sphereMeasure2) < η := by
  choose r hr_pos hr_lt using fun x : Metric.sphere (0 : Vec3) 1 ↦
    exists_small_ball_setIntegral_lt hf_int x.1 x.2 hη
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : Metric.sphere (0 : Vec3) 1 ↦ Metric.ball x (r x / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (half_pos (hr_pos y))⟩)
  have hF_ne : F.Nonempty := by
    by_contra hF; rw [Finset.not_nonempty_iff_eq_empty] at hF; subst hF
    exact absurd (hF_cov (Set.mem_univ ⟨northPole, northPole_mem_sphere⟩)) (by simp)
  let r₀ : ℝ := F.inf' hF_ne fun x ↦ r x / 2
  refine ⟨r₀, (Finset.lt_inf'_iff hF_ne).mpr fun x _ ↦ half_pos (hr_pos x), fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨x, hx_F, hx₀_in⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ ⟨x₀, hx₀⟩))
  have hr₀_le : r₀ ≤ r x / 2 := Finset.inf'_le _ hx_F
  have hsub : {z : Metric.sphere (0 : Vec3) 1 | ‖z.1 - x₀‖ < r₀} ⊆
      {z : Metric.sphere (0 : Vec3) 1 | ‖z.1 - x.1‖ < r x} := fun z hz ↦ by
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have hdx : ‖x₀ - x.1‖ < r x / 2 := by simpa [Subtype.dist_eq, dist_eq_norm] using hx₀_in
    calc ‖z.1 - x.1‖ ≤ ‖z.1 - x₀‖ + ‖x₀ - x.1‖ := by simpa using norm_add_le (z.1 - x₀) (x₀ - x.1)
      _ < r₀ + r x / 2 := add_lt_add hz hdx
      _ ≤ r x := by linarith
  exact (setIntegral_mono_set hf_int.integrableOn (Eventually.of_forall hf_nn)
    (Eventually.of_forall hsub)).trans_lt (hr_lt x)

/-! ### Killing rotational IBP, tangential IBP, locality, commutator, and Green identity -/

/-- Scalar $\mathrm{SO}(3)$ Killing rotational derivative $(L_{ij} h)(x)$. -/
noncomputable def killingDerivScalar (i j : Fin 3) (h : Vec3 → ℝ) (x : Vec3) : ℝ :=
  -(x j) * coordPartialDeriv i h x + (x i) * coordPartialDeriv j h x

/-- Definitional equation for `killingDerivScalar`. -/
lemma killingDerivScalar_def (i j : Fin 3) (h : Vec3 → ℝ) : killingDerivScalar i j h =
    fun x ↦ -(x j) * coordPartialDeriv i h x + (x i) * coordPartialDeriv j h x := by rfl

/-- Pointwise formula for `killingDerivScalar`. -/
@[grind =] lemma killingDerivScalar_apply (i j : Fin 3) (h : Vec3 → ℝ) (x : Vec3) :
    killingDerivScalar i j h x =
      -(x j) * coordPartialDeriv i h x + (x i) * coordPartialDeriv j h x := by rfl

/-- Non-vanishing witness for `killingDerivScalar` on $\mathbb{S}^2$:
$(L_{02} y_2)(e_1) = 1$. -/
theorem killingDerivScalar_coord_eastPole :
    killingDerivScalar 0 2 (fun y : Vec3 ↦ y 2) eastPole = 1 := by
  simp [killingDerivScalar_apply, coordPartialDeriv_coord_eq]

private noncomputable def killingGenCLM (i j : Fin 3) : Vec3 →L[ℝ] Vec3 :=
  -(EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.single i (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single j (1 : ℝ))

private noncomputable def killingRotCurve (i j : Fin 3) (x : Vec3) (t : ℝ) : Vec3 :=
  x + (1 - Real.cos t) • killingGenCLM i j (killingGenCLM i j x) + Real.sin t • killingGenCLM i j x

private lemma killingRotCurve_def (i j : Fin 3) (x : Vec3) (t : ℝ) :
    killingRotCurve i j x t =
      x + (1 - Real.cos t) • killingGenCLM i j (killingGenCLM i j x) +
        Real.sin t • killingGenCLM i j x := rfl

private lemma killingRotCurve_zero (i j : Fin 3) (x : Vec3) : killingRotCurve i j x 0 = x := by
  simp [killingRotCurve]

private lemma killingRotCurve_self (i : Fin 3) (x : Vec3) (t : ℝ) :
    killingRotCurve i i x t = x := by
  have h0 : ∀ y : Vec3, killingGenCLM i i y = 0 := fun y ↦ by simp [killingGenCLM]
  simp [killingRotCurve, h0]

private lemma killingGenCLM_cube {i j : Fin 3} (hij : i ≠ j) (x : Vec3) :
    killingGenCLM i j (killingGenCLM i j (killingGenCLM i j x)) = -killingGenCLM i j x := by
  ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [killingGenCLM]

private lemma norm_killingRotCurve (i j : Fin 3) (x : Vec3) (t : ℝ) :
    ‖killingRotCurve i j x t‖ = ‖x‖ := by
  by_cases hij : i = j
  · subst hij; rw [killingRotCurve_self]
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have hkill : ∀ (a b c : Fin 3) (y : Vec3), killingGenCLM a b y c =
        -(y b) * (if c = a then 1 else 0) + y a * (if c = b then 1 else 0) := fun a b c y ↦ by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [killingGenCLM]
    have hcurve : ∀ c : Fin 3, killingRotCurve i j x t c =
        x c + (1 - Real.cos t) * killingGenCLM i j (killingGenCLM i j x) c +
          Real.sin t * killingGenCLM i j x c := fun c ↦ by simp [killingRotCurve]
    simp only [hcurve, hkill]; have hsc := Real.cos_sq_add_sin_sq t
    (fin_cases i <;> fin_cases j <;> simp_all only [not_true_eq_false, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero,
      zero_add]) <;> first
      | linear_combination (x 0 ^ 2 + x 1 ^ 2) * hsc
      | linear_combination (x 0 ^ 2 + x 2 ^ 2) * hsc
      | linear_combination (x 1 ^ 2 + x 2 ^ 2) * hsc

private lemma killingRotCurve_add (i j : Fin 3) (x : Vec3) (t s : ℝ) :
    killingRotCurve i j (killingRotCurve i j x t) s = killingRotCurve i j x (t + s) := by
  by_cases hij : i = j
  · subst hij; simp [killingRotCurve_self]
  · set u := killingGenCLM i j x; set v := killingGenCLM i j u
    have hcube : killingGenCLM i j v = -u := killingGenCLM_cube hij x
    have hL1 : killingGenCLM i j (killingRotCurve i j x t) = Real.cos t • u + Real.sin t • v := by
      rw [killingRotCurve, map_add, map_add, map_smul, map_smul, hcube]
      ext k; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, u, v]; ring
    have hL2 : killingGenCLM i j (killingGenCLM i j (killingRotCurve i j x t)) =
        Real.cos t • v - Real.sin t • u := by
      rw [hL1, map_add, map_smul, map_smul, hcube]
      ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul, u, v]; ring
    change killingRotCurve i j x t +
        (1 - Real.cos s) • killingGenCLM i j (killingGenCLM i j (killingRotCurve i j x t)) +
        Real.sin s • killingGenCLM i j (killingRotCurve i j x t) = _
    rw [hL2, hL1, killingRotCurve, killingRotCurve, Real.cos_add, Real.sin_add]
    ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, u, v]; ring

private noncomputable def killingRotLIE (i j : Fin 3) (t : ℝ) : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toFun x := killingRotCurve i j x t
  map_add' x y := by simp only [killingRotCurve, map_add, smul_add]; abel
  map_smul' c x := by
    simp only [killingRotCurve, map_smul, RingHom.id_apply, smul_add, smul_smul, mul_comm c]
  invFun x := killingRotCurve i j x (-t)
  left_inv x := by dsimp only; rw [killingRotCurve_add, add_neg_cancel, killingRotCurve_zero]
  right_inv x := by dsimp only; rw [killingRotCurve_add, neg_add_cancel, killingRotCurve_zero]
  norm_map' x := norm_killingRotCurve i j x t

private noncomputable def lieSphereHomeomorph (A : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    Metric.sphere (0 : Vec3) 1 ≃ₜ Metric.sphere (0 : Vec3) 1 where
  toFun ω := ⟨A ω.1, by simp [mem_sphere_zero_iff_norm.mp ω.2]⟩
  invFun ω := ⟨A.symm ω.1, by simp [mem_sphere_zero_iff_norm.mp ω.2]⟩
  left_inv ω := Subtype.ext (A.symm_apply_apply ω.1)
  right_inv ω := Subtype.ext (A.apply_symm_apply ω.1)
  continuous_toFun := (A.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (A.symm.continuous.comp continuous_subtype_val).subtype_mk _

private lemma measurePreserving_lieSphereHomeomorph (A : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    MeasurePreserving (lieSphereHomeomorph A).toMeasurableEquiv sphereMeasure2 sphereMeasure2 := by
  refine ⟨(lieSphereHomeomorph A).toMeasurableEquiv.measurable, ?_⟩
  change (volume : Measure Vec3).toSphere.map
      (Subtype.map A fun x hx ↦ by simpa using hx) = (volume : Measure Vec3).toSphere
  rw [A.map_toSphere (volume : Measure Vec3), A.measurePreserving.map_eq]

private lemma hasDerivAt_killingRotCurve (i j : Fin 3) (x : Vec3) (t : ℝ) :
    HasDerivAt (killingRotCurve i j x) (killingGenCLM i j (killingRotCurve i j x t)) t := by
  set y := killingRotCurve i j x t
  have hcos : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).const_sub 1
  have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have h1 := ((hasDerivAt_const (0 : ℝ) y).add
    (hcos.smul_const (killingGenCLM i j (killingGenCLM i j y)))).add
    (hsin.smul_const (killingGenCLM i j y))
  rw [zero_smul, one_smul, zero_add, zero_add] at h1
  rw [show killingRotCurve i j x = fun s : ℝ ↦ killingRotCurve i j y (s - t) from
    funext fun s ↦ by simp only [y, killingRotCurve_add, add_sub_cancel]]
  have hc := h1.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  rwa [one_smul] at hc

private lemma hasDerivAt_comp_killingRotCurve (i j : Fin 3) {W : Set Vec3} (hW_open : IsOpen W)
    {h : Vec3 → ℝ} (hh : ContDiffOn ℝ 1 h W) (z : Vec3) (t : ℝ) (ht : killingRotCurve i j z t ∈ W) :
    HasDerivAt (fun s : ℝ ↦ h (killingRotCurve i j z s))
      (killingDerivScalar i j h (killingRotCurve i j z t)) t := by
  rw [show killingDerivScalar i j h (killingRotCurve i j z t) =
      fderiv ℝ h (killingRotCurve i j z t) (killingGenCLM i j (killingRotCurve i j z t)) by
    simp [killingDerivScalar_apply, killingGenCLM, coordPartialDeriv_apply, map_add, map_neg,
      map_smul, smul_eq_mul]]
  exact (diffAt_of_contDiffOn hW_open hh ht).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_killingRotCurve i j z t)

/-- Rotational invariance $\int_{\mathbb{S}^2} L_{ij} h(z)\,dv_0(z) = 0$ for $h \in C^1(W)$. -/
theorem integral_killingDerivScalar_eq_zero (i j : Fin 3) {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {h : Vec3 → ℝ} (hh : ContDiffOn ℝ 1 h W) :
    (∫ z : Metric.sphere (0 : Vec3) 1, killingDerivScalar i j h z.1 ∂sphereMeasure2) = 0 := by
  have hmem : ∀ (t : ℝ) (z : Metric.sphere (0 : Vec3) 1), killingRotCurve i j z.1 t ∈ W :=
    fun t z ↦ hW_sub (by
      rw [mem_sphere_zero_iff_norm, norm_killingRotCurve]; exact mem_sphere_zero_iff_norm.mp z.2)
  have hsnd : Continuous (fun p : ℝ × Metric.sphere (0 : Vec3) 1 ↦ p.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have hrot : Continuous (fun p : ℝ × Metric.sphere 0 1 ↦ killingRotCurve i j p.2.1 p.1) := by
    simp_rw [killingRotCurve_def]; have hL := (killingGenCLM i j).continuous
    exact (hsnd.add (((continuous_const.sub (Real.continuous_cos.comp continuous_fst)).smul
      (hL.comp (hL.comp hsnd))))).add
      ((Real.continuous_sin.comp continuous_fst).smul (hL.comp hsnd))
  have hcont_F' : Continuous (fun p : ℝ × Metric.sphere (0 : Vec3) 1 ↦
      killingDerivScalar i j h (killingRotCurve i j p.2.1 p.1)) := by
    have hp : ∀ a : Fin 3, ContinuousOn (coordPartialDeriv a h) W := fun a ↦
      (contDiffOn_coordPartialDeriv_local a (k := 0) hW_open (by simpa using hh)).continuousOn
    simp_rw [killingDerivScalar_apply]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hrot).neg.mul
      ((hp i).comp_continuous hrot fun p ↦ hmem p.1 p.2)).add
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hrot).mul
        ((hp j).comp_continuous hrot fun p ↦ hmem p.1 p.2))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod isCompact_univ
    |>.exists_bound_of_continuousOn hcont_F'.continuousOn
  have hF_bd : ∀ᵐ z : Metric.sphere (0 : Vec3) 1 ∂sphereMeasure2,
      ∀ t ∈ Metric.closedBall (0 : ℝ) (1 / 2),
        ‖killingDerivScalar i j h (killingRotCurve i j z.1 t)‖ ≤ B :=
    Eventually.of_forall fun z t ht ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
      exact hB (t, z) ⟨⟨by linarith [abs_le.mp ht], by linarith [abs_le.mp ht]⟩, Set.mem_univ z⟩
  have hcont_t : ∀ t : ℝ, Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦
      h (killingRotCurve i j z.1 t)) := fun t ↦
    hh.continuousOn.comp_continuous (hrot.comp (continuous_const.prodMk continuous_id)) (hmem t)
  have h_int_deriv : HasDerivAt
      (fun t : ℝ ↦ ∫ z : Metric.sphere (0 : Vec3) 1, h (killingRotCurve i j z.1 t) ∂sphereMeasure2)
      (∫ z : Metric.sphere (0 : Vec3) 1,
        killingDerivScalar i j h (killingRotCurve i j z.1 0) ∂sphereMeasure2) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
      (Eventually.of_forall fun t ↦ (hcont_t t).aestronglyMeasurable)
      (integrable_of_continuous_sphere (hcont_t 0))
      (hcont_F'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable hF_bd
      (integrable_const B) (Eventually.of_forall fun z t _ ↦
        hasDerivAt_comp_killingRotCurve i j hW_open hh z.1 t (hmem t z))).2
  have hconst : ∀ t : ℝ, (∫ z : Metric.sphere (0 : Vec3) 1,
      h (killingRotCurve i j z.1 t) ∂sphereMeasure2) =
      ∫ z : Metric.sphere (0 : Vec3) 1, h z.1 ∂sphereMeasure2 := fun t ↦ by
    have hmp := measurePreserving_lieSphereHomeomorph (killingRotLIE i j t)
    simpa [killingRotLIE, lieSphereHomeomorph] using hmp.integral_comp
      (lieSphereHomeomorph (killingRotLIE i j t)).toMeasurableEquiv.measurableEmbedding
      (fun z ↦ h z.1)
  simpa [killingRotCurve_zero] using
    h_int_deriv.unique (by simp_rw [hconst]; exact hasDerivAt_const 0 _)

/-- Tangential integration by parts $\int_{\mathbb{S}^2} (\nabla_{\mathbb{S}^2} h(z))_i\,dv_0(z) =
2 \int_{\mathbb{S}^2} z_i h(z)\,dv_0(z)$. -/
theorem integral_sphereGrad_eq_two_mul (i : Fin 3) {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {h : Vec3 → ℝ} (hh : ContDiffOn ℝ 1 h W) :
    (∫ z : Metric.sphere (0 : Vec3) 1, sphereGrad h z.1 i ∂sphereMeasure2) =
      2 * ∫ z : Metric.sphere (0 : Vec3) 1, z.1 i * h z.1 ∂sphereMeasure2 := by
  have hprod_c1 : ∀ j : Fin 3, ContDiffOn ℝ 1 (fun y : Vec3 ↦ y j * h y) W := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn).mul hh
  have hcont_k : ∀ j : Fin 3, Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦
      killingDerivScalar j i (fun y ↦ y j * h y) z.1) := fun j ↦ by
    have hp : ∀ a : Fin 3, Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦
        coordPartialDeriv a (fun y ↦ y j * h y) z.1) := fun a ↦ cont_sphere_of_contOn hW_sub
      (contDiffOn_coordPartialDeriv_local a (k := 0) hW_open
        (by simpa using hprod_c1 j)).continuousOn
    simp_rw [killingDerivScalar_apply]
    exact ((continuous_coord_sphere i).neg.mul (hp j)).add ((continuous_coord_sphere j).mul (hp i))
  have hsum_zero : (∫ z : Metric.sphere (0 : Vec3) 1,
      (∑ j : Fin 3, killingDerivScalar j i (fun y ↦ y j * h y) z.1) ∂sphereMeasure2) = 0 := by
    rw [integral_sum_of_continuous_sphere Finset.univ fun j _ ↦ hcont_k j]
    exact Finset.sum_eq_zero fun j _ ↦ integral_killingDerivScalar_eq_zero j i hW_open hW_sub
      (hprod_c1 j)
  have hpt : ∀ z : Metric.sphere (0 : Vec3) 1,
      (∑ j : Fin 3, killingDerivScalar j i (fun y ↦ y j * h y) z.1) =
        sphereGrad h z.1 i - 2 * (z.1 i * h z.1) := fun z ↦ by
    have hd := diffAt_of_contDiffOn hW_open hh (hW_sub z.2)
    have hmul : ∀ a b : Fin 3, coordPartialDeriv a (fun y : Vec3 ↦ y b * h y) z.1 =
        z.1 b * coordPartialDeriv a h z.1 + h z.1 * (if a = b then 1 else 0) := fun a b ↦ by
      rw [coordPartialDeriv_mul_eq a (differentiableAt_coord b z.1) hd,
        coordPartialDeriv_coord_eq a b z.1]
    have hnorm := (mem_sphere_zero_one_three_iff z.1).mp z.2
    (fin_cases i <;> simp only [Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, killingDerivScalar_apply, hmul, sphereGrad_apply, ↓reduceIte, Fin.reduceEq,
      mul_one, mul_zero, add_zero]) <;> first
      | linear_combination coordPartialDeriv 0 h z.1 * hnorm
      | linear_combination coordPartialDeriv 1 h z.1 * hnorm
      | linear_combination coordPartialDeriv 2 h z.1 * hnorm
  simp_rw [hpt] at hsum_zero
  have hint1 := integrable_of_continuous_sphere
    (continuous_sphereGrad_on_sphere hW_open hW_sub hh i)
  have hint2 : Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦ 2 * (z.1 i * h z.1))
      sphereMeasure2 := integrable_of_continuous_sphere (continuous_const.mul
    ((continuous_coord_sphere i).mul (cont_sphere_of_contOn hW_sub hh.continuousOn)))
  rw [integral_sub hint1 hint2, integral_const_mul] at hsum_zero; linarith

/-- Surface-locality of `sphereGrad`: if $g \in C^1(W)$ vanishes on $\mathbb{S}^2$, then
$(\nabla_{\mathbb{S}^2} g(z))_i = 0$ for all $z \in \mathbb{S}^2$. -/
theorem sphereGrad_eq_zero_on_sphere {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {g : Vec3 → ℝ} (hg : ContDiffOn ℝ 1 g W)
    (hzero : ∀ z ∈ Metric.sphere (0 : Vec3) 1, g z = 0)
    {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) (i : Fin 3) : sphereGrad g z i = 0 := by
  have hkill : ∀ j : Fin 3, killingDerivScalar j i g z = 0 := fun j ↦ by
    have hrot : ∀ s : ℝ, g (killingRotCurve j i z s) = 0 := fun s ↦ hzero _ (by
      rw [mem_sphere_zero_iff_norm, norm_killingRotCurve]; exact mem_sphere_zero_iff_norm.mp hz)
    have hd1 := hasDerivAt_comp_killingRotCurve j i hW_open hg z 0
      ((killingRotCurve_zero j i z).symm ▸ hW_sub hz)
    simpa [killingRotCurve_zero] using hd1.unique (by simp_rw [hrot]; exact hasDerivAt_const 0 0)
  have hnorm := (mem_sphere_zero_one_three_iff z).mp hz
  have hsum : (∑ j : Fin 3, z j * killingDerivScalar j i g z) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hkill j, mul_zero]
  have hid : (∑ j : Fin 3, z j * killingDerivScalar j i g z) = sphereGrad g z i := by
    (fin_cases i <;> simp only [Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, killingDerivScalar_apply, sphereGrad_apply]) <;> first
      | linear_combination coordPartialDeriv 0 g z * hnorm
      | linear_combination coordPartialDeriv 1 g z * hnorm
      | linear_combination coordPartialDeriv 2 g z * hnorm
  linarith

/-- Surface-locality of `sphereGrad`: two $C^1$ scalar functions agreeing on $\mathbb{S}^2$ have
identical spherical gradients on $\mathbb{S}^2$. -/
theorem sphereGrad_eq_of_eq_on_sphere {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {g₁ g₂ : Vec3 → ℝ}
    (hg₁ : ContDiffOn ℝ 1 g₁ W) (hg₂ : ContDiffOn ℝ 1 g₂ W)
    (heq : ∀ y ∈ Metric.sphere (0 : Vec3) 1, g₁ y = g₂ y)
    {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) : sphereGrad g₁ z = sphereGrad g₂ z := by
  have hcp_sub : ∀ k : Fin 3, coordPartialDeriv k (fun y ↦ g₁ y - g₂ y) z =
      coordPartialDeriv k g₁ z - coordPartialDeriv k g₂ z := fun k ↦ by
    rw [coordPartialDeriv_apply, coordPartialDeriv_apply, coordPartialDeriv_apply,
      show (fun y ↦ g₁ y - g₂ y) = g₁ - g₂ from rfl,
      fderiv_sub (diffAt_of_contDiffOn hW_open hg₁ (hW_sub hz))
        (diffAt_of_contDiffOn hW_open hg₂ (hW_sub hz)), sub_apply]
  ext i
  have h0 := sphereGrad_eq_zero_on_sphere hW_open hW_sub (hg₁.sub hg₂)
    (fun y hy ↦ sub_eq_zero.mpr (heq y hy)) hz i
  rw [sphereGrad_apply] at h0; simp_rw [hcp_sub] at h0
  simp only [sphereGrad_apply, Fin.sum_univ_three] at h0 ⊢; linarith

/-- Surface-locality of `sphereVecGrad` for $C^1$ vector fields agreeing on $\mathbb{S}^2$. -/
theorem sphereVecGrad_eq_of_eq_on_sphere {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {f₁ f₂ : Vec3 → Vec3}
    (hf₁ : ContDiffOn ℝ 1 f₁ W) (hf₂ : ContDiffOn ℝ 1 f₂ W)
    (heq : ∀ y ∈ Metric.sphere (0 : Vec3) 1, f₁ y = f₂ y)
    {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) (i : Fin 3) :
    sphereVecGrad i f₁ z = sphereVecGrad i f₂ z := by
  ext α; rw [sphereVecGrad_apply, sphereVecGrad_apply]
  exact congrArg (fun v : Vec3 ↦ v i) (sphereGrad_eq_of_eq_on_sphere hW_open hW_sub
    ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp hf₁ (Set.mapsTo_univ _ _))
    ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp hf₂ (Set.mapsTo_univ _ _))
    (fun y hy ↦ congrArg (fun v : Vec3 ↦ v α) (heq y hy)) hz)

private lemma coordPartialDeriv_comm_on {W : Set Vec3} (hW_open : IsOpen W)
    {f : Vec3 → ℝ} (hf : ContDiffOn ℝ 2 f W) {x : Vec3} (hx : x ∈ W) (i j : Fin 3) :
    coordPartialDeriv i (coordPartialDeriv j f) x =
      coordPartialDeriv j (coordPartialDeriv i f) x := by
  have hca : ContDiffAt ℝ 2 f x := hf.contDiffAt (hW_open.mem_nhds hx)
  have hdf := (hca.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
  have hclm : ∀ k : Fin 3, HasFDerivAt (fun y ↦ fderiv ℝ f y (EuclideanSpace.single k 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).comp
        (fderiv ℝ (fderiv ℝ f) x)) x := fun k ↦ by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).hasFDerivAt.comp x hdf.hasFDerivAt
  rw [coordPartialDeriv_apply, coordPartialDeriv_apply, funext (coordPartialDeriv_apply j f),
    funext (coordPartialDeriv_apply i f), (hclm j).fderiv, (hclm i).fderiv]
  exact hca.isSymmSndFDerivAt (by simp) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private lemma coordPartialDeriv_sphereGrad_eq {W : Set Vec3} (hW_open : IsOpen W)
    {f : Vec3 → ℝ} (hf : ContDiffOn ℝ 2 f W) {z : Vec3} (hzW : z ∈ W) (a b : Fin 3) :
    coordPartialDeriv b (fun y ↦ sphereGrad f y a) z =
      coordPartialDeriv b (coordPartialDeriv a f) z -
        (∑ m : Fin 3, (coordPartialDeriv b (coordPartialDeriv m f) z * z m +
          coordPartialDeriv m f z * (if b = m then 1 else 0))) * z a -
        (∑ m : Fin 3, coordPartialDeriv m f z * z m) * (if b = a then 1 else 0) := by
  have hcp : ∀ c : Fin 3, DifferentiableAt ℝ (coordPartialDeriv c f) z := fun c ↦
    diffAt_of_contDiffOn hW_open
      (contDiffOn_coordPartialDeriv_local c (k := 1) hW_open (by simpa using hf)) hzW
  have hsum : DifferentiableAt ℝ (fun y ↦ ∑ m : Fin 3, coordPartialDeriv m f y * y m) z :=
    DifferentiableAt.fun_sum fun m _ ↦ (hcp m).fun_mul (differentiableAt_coord m z)
  have hsub : coordPartialDeriv b
      (fun y ↦ coordPartialDeriv a f y - (∑ m : Fin 3, coordPartialDeriv m f y * y m) * y a) z =
      coordPartialDeriv b (coordPartialDeriv a f) z -
        coordPartialDeriv b (fun y ↦ (∑ m : Fin 3, coordPartialDeriv m f y * y m) * y a) z := by
    rw [coordPartialDeriv_apply, coordPartialDeriv_apply, coordPartialDeriv_apply]
    change fderiv ℝ (coordPartialDeriv a f -
      fun y ↦ (∑ m : Fin 3, coordPartialDeriv m f y * y m) * y a) z _ = _
    rw [fderiv_sub (hcp a) (hsum.fun_mul (differentiableAt_coord a z)), sub_apply]
  rw [funext fun y ↦ sphereGrad_apply f y a, hsub,
    coordPartialDeriv_mul_eq b hsum (differentiableAt_coord a z), coordPartialDeriv_coord_eq b a z,
    coordPartialDeriv_finset_sum Finset.univ b fun m _ ↦
      (hcp m).fun_mul (differentiableAt_coord m z)]
  have hs : (∑ m : Fin 3, coordPartialDeriv b (fun y ↦ coordPartialDeriv m f y * y m) z) =
      ∑ m : Fin 3, (coordPartialDeriv b (coordPartialDeriv m f) z * z m +
        coordPartialDeriv m f z * (if b = m then 1 else 0)) := Finset.sum_congr rfl fun m _ ↦ by
    rw [coordPartialDeriv_mul_eq b (hcp m) (differentiableAt_coord m z),
      coordPartialDeriv_coord_eq b m z]; ring
  rw [hs]; ring

/-- Tangential gradient commutator on $W$ for $f \in C^2(W)$. -/
theorem sphereGrad_comm_on {W : Set Vec3} (hW_open : IsOpen W) {f : Vec3 → ℝ}
    (hf : ContDiffOn ℝ 2 f W) {z : Vec3} (hzW : z ∈ W) (i j : Fin 3) :
    sphereGrad (fun y ↦ sphereGrad f y i) z j - sphereGrad (fun y ↦ sphereGrad f y j) z i =
      -(z i) * sphereGrad f z j + (z j) * sphereGrad f z i := by
  have hc01 := coordPartialDeriv_comm_on hW_open hf hzW 0 1
  have hc02 := coordPartialDeriv_comm_on hW_open hf hzW 0 2
  have hc12 := coordPartialDeriv_comm_on hW_open hf hzW 1 2
  rw [sphereGrad_apply (fun y ↦ sphereGrad f y i) z j,
    sphereGrad_apply (fun y ↦ sphereGrad f y j) z i]
  simp only [coordPartialDeriv_sphereGrad_eq hW_open hf hzW]
  rw [sphereGrad_apply f z j, sphereGrad_apply f z i]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      ↓reduceIte, Fin.reduceEq]; rw [hc01, hc02, hc12]; ring)

/-- Tangential divergence representation
$\sum_{i=1}^3 (\nabla_{\mathbb{S}^2}(\nabla_{\mathbb{S}^2} f)_i)_i(z) = \Delta_{\mathbb{S}^2} f(z)$
on $\mathbb{S}^2$ for $f \in C^2(W)$. -/
theorem sphereLaplacian_eq_sum_sphereGrad_on_sphere {W : Set Vec3} (hW_open : IsOpen W)
    {f : Vec3 → ℝ} (hf : ContDiffOn ℝ 2 f W) {z : Vec3} (hzW : z ∈ W)
    (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    (∑ i : Fin 3, sphereGrad (fun y ↦ sphereGrad f y i) z i) = sphereLaplacian f z := by
  have hnorm := (mem_sphere_zero_one_three_iff z).mp hz; rw [sphereLaplacian_apply]
  simp only [Fin.sum_univ_three, sphereGrad_apply (fun y ↦ sphereGrad f y _) z _,
    coordPartialDeriv_sphereGrad_eq hW_open hf hzW, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  linear_combination (2 * (coordPartialDeriv 0 f z * z 0 + coordPartialDeriv 1 f z * z 1 +
    coordPartialDeriv 2 f z * z 2) +
    (coordPartialDeriv 0 (coordPartialDeriv 0 f) z * z 0 +
      coordPartialDeriv 0 (coordPartialDeriv 1 f) z * z 1 +
      coordPartialDeriv 0 (coordPartialDeriv 2 f) z * z 2) * z 0 +
    (coordPartialDeriv 1 (coordPartialDeriv 0 f) z * z 0 +
      coordPartialDeriv 1 (coordPartialDeriv 1 f) z * z 1 +
      coordPartialDeriv 1 (coordPartialDeriv 2 f) z * z 2) * z 1 +
    (coordPartialDeriv 2 (coordPartialDeriv 0 f) z * z 0 +
      coordPartialDeriv 2 (coordPartialDeriv 1 f) z * z 1 +
      coordPartialDeriv 2 (coordPartialDeriv 2 f) z * z 2) * z 2) * hnorm

/-- Surface-locality of `sphereLaplacian` for $C^2$ functions agreeing on $\mathbb{S}^2$. -/
theorem sphereLaplacian_eq_of_eq_on_sphere {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {g₁ g₂ : Vec3 → ℝ}
    (hg₁ : ContDiffOn ℝ 2 g₁ W) (hg₂ : ContDiffOn ℝ 2 g₂ W)
    (heq : ∀ y ∈ Metric.sphere (0 : Vec3) 1, g₁ y = g₂ y)
    {z : Vec3} (hz : z ∈ Metric.sphere (0 : Vec3) 1) :
    sphereLaplacian g₁ z = sphereLaplacian g₂ z := by
  rw [← sphereLaplacian_eq_sum_sphereGrad_on_sphere hW_open hg₁ (hW_sub hz) hz,
    ← sphereLaplacian_eq_sum_sphereGrad_on_sphere hW_open hg₂ (hW_sub hz) hz]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsg_eq : ∀ y ∈ Metric.sphere (0 : Vec3) 1, sphereGrad g₁ y i = sphereGrad g₂ y i :=
    fun y hy ↦ congrArg (fun v : Vec3 ↦ v i) (sphereGrad_eq_of_eq_on_sphere hW_open hW_sub
      (hg₁.of_le (by norm_num)) (hg₂.of_le (by norm_num)) heq hy)
  exact congrArg (fun v : Vec3 ↦ v i) (sphereGrad_eq_of_eq_on_sphere hW_open hW_sub
    (contDiffOn_sphereGrad_c1 hW_open hg₁ i) (contDiffOn_sphereGrad_c1 hW_open hg₂ i) hsg_eq hz)

/-- Spherical Green first identity $\int_{\mathbb{S}^2} \sum_i (\nabla_{\mathbb{S}^2} f)_i
(\nabla_{\mathbb{S}^2} g)_i\,dv_0 = -\int_{\mathbb{S}^2} (\Delta_{\mathbb{S}^2} f)\,g\,dv_0$. -/
theorem integral_sum_sphereGrad_mul_eq_neg_laplacian {W : Set Vec3} (hW_open : IsOpen W)
    (hW_sub : Metric.sphere (0 : Vec3) 1 ⊆ W) {f g : Vec3 → ℝ} (hf : ContDiffOn ℝ 2 f W)
    (hg : ContDiffOn ℝ 1 g W) :
    (∫ z : Metric.sphere (0 : Vec3) 1,
      (∑ i : Fin 3, sphereGrad f z.1 i * sphereGrad g z.1 i) ∂sphereMeasure2) =
    -(∫ z : Metric.sphere (0 : Vec3) 1, sphereLaplacian f z.1 * g z.1 ∂sphereMeasure2) := by
  have hsg_c1 := contDiffOn_sphereGrad_c1 hW_open hf
  have hr0 : ∀ z : Metric.sphere (0 : Vec3) 1,
      (∑ i : Fin 3, z.1 i * (sphereGrad f z.1 i * g z.1)) = 0 := fun z ↦ by
    have h0 := sphereGrad_inner_self f z.2; rw [PiLp.inner_apply] at h0
    simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h0 ⊢
    linear_combination g z.1 * h0
  have hsum : (∫ z : Metric.sphere (0 : Vec3) 1,
      (∑ i : Fin 3, sphereGrad (fun y ↦ sphereGrad f y i * g y) z.1 i) ∂sphereMeasure2) = 0 := by
    rw [integral_sum_of_continuous_sphere Finset.univ fun i _ ↦
        continuous_sphereGrad_on_sphere hW_open hW_sub ((hsg_c1 i).mul hg) i,
      Finset.sum_congr rfl fun i _ ↦
        integral_sphereGrad_eq_two_mul i hW_open hW_sub ((hsg_c1 i).mul hg),
      ← Finset.mul_sum, ← integral_sum_of_continuous_sphere Finset.univ
        (f := fun i z ↦ z.1 i * (sphereGrad f z.1 i * g z.1)) fun i _ ↦
        (continuous_coord_sphere i).mul ((continuous_sphereGrad_on_sphere hW_open hW_sub
          (hf.of_le (by norm_num)) i).mul (cont_sphere_of_contOn hW_sub hg.continuousOn))]
    simp_rw [hr0, integral_zero, mul_zero]
  have hl_pt : ∀ z : Metric.sphere (0 : Vec3) 1,
      (∑ i : Fin 3, sphereGrad (fun y ↦ sphereGrad f y i * g y) z.1 i) =
      sphereLaplacian f z.1 * g z.1 +
        ∑ i : Fin 3, sphereGrad f z.1 i * sphereGrad g z.1 i := fun z ↦ by
    have hleib : ∀ i : Fin 3, sphereGrad (fun y ↦ sphereGrad f y i * g y) z.1 i =
        sphereGrad f z.1 i * sphereGrad g z.1 i +
          g z.1 * sphereGrad (fun y ↦ sphereGrad f y i) z.1 i := fun i ↦
      sphereGrad_mul (diffAt_of_contDiffOn hW_open (hsg_c1 i) (hW_sub z.2))
        (diffAt_of_contDiffOn hW_open hg (hW_sub z.2)) i
    simp_rw [hleib]; rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sphereLaplacian_eq_sum_sphereGrad_on_sphere hW_open hf (hW_sub z.2) z.2]; ring
  simp_rw [hl_pt] at hsum
  have hlap_c : Continuous (fun z : Metric.sphere (0 : Vec3) 1 ↦ sphereLaplacian f z.1) := by
    rw [show (fun z : Metric.sphere (0 : Vec3) 1 ↦ sphereLaplacian f z.1) =
        fun z ↦ ∑ i : Fin 3, sphereGrad (fun y ↦ sphereGrad f y i) z.1 i from
      funext fun z ↦ (sphereLaplacian_eq_sum_sphereGrad_on_sphere hW_open hf (hW_sub z.2) z.2).symm]
    exact continuous_finsetSum _ fun i _ ↦
      continuous_sphereGrad_on_sphere hW_open hW_sub (hsg_c1 i) i
  have hil : Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦ sphereLaplacian f z.1 * g z.1)
      sphereMeasure2 :=
    integrable_of_continuous_sphere (hlap_c.mul (cont_sphere_of_contOn hW_sub hg.continuousOn))
  have hig : Integrable (fun z : Metric.sphere (0 : Vec3) 1 ↦
      ∑ i : Fin 3, sphereGrad f z.1 i * sphereGrad g z.1 i) sphereMeasure2 :=
    integrable_of_continuous_sphere (continuous_finsetSum _ fun i _ ↦
      (continuous_sphereGrad_on_sphere hW_open hW_sub (hf.of_le (by norm_num)) i).mul
        (continuous_sphereGrad_on_sphere hW_open hW_sub hg i))
  rw [integral_add hil hig] at hsum; linarith

end PaperLib.EricksenLeslie
