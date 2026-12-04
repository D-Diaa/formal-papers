module

public import PaperLib.Geometry.Affine.Galilean.FrenetCurve

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Euclidean Circles, Circular Cylinders, Straight Lines, and Galilean Helices

This module develops the differential and metric geometry of Euclidean circles, non-isotropic
straight lines, circular cylinders, and Galilean general and circular helices in three-dimensional
Galilean space $\mathbb{G}_3$. All results are proved under standard Lean axioms.

- Euclidean circles (`PaperLib.GalileanSpace.galileanEuclideanCircle`) inside Euclidean fibers
  $E_{x_0}$, non-isotropic straight lines (`PaperLib.GalileanSpace.nonIsotropicLine`) and their
  characterization among $C^2$ arc-length curves by identically vanishing Galilean curvature
  (`PaperLib.GalileanSpace.galileanCurvature_arcCurve_eq_zero_iff_exists_nonIsotropicLine`), and
  circular cylinders of the first kind (`PaperLib.GalileanSpace.galileanCylinder`) with fiber
  cross-sections and squared Galilean distance characterization.
- Galilean general helices (`PaperLib.GalileanSpace.IsGalileanHelix`), Galilean circular helices
  (`PaperLib.GalileanSpace.IsGalileanCircularHelix`), and the Galilean analogue of Lancret's
  theorem (`PaperLib.GalileanSpace.galileanLancretAxis_tfae`,
  `PaperLib.GalileanSpace.isGalileanHelix_arcCurve_iff_exists_lancretAxis`) characterizing general
  helices along $C^3$ arc-length curves by constancy of the rectifying Darboux axis
  $T_\gamma(s) + c B_\gamma(s)$.
- Parametric cylindrical helices (`PaperLib.GalileanSpace.cylindricalHelixCoord`,
  `PaperLib.GalileanSpace.cylindricalHelix`), their cylinder embedding, exact curvature, torsion,
  and Lancret axis (`PaperLib.GalileanSpace.lancretAxis_cylindricalHelix`), together with concrete
  curve witnesses including the Galilean twisted cubic
  (`PaperLib.GalileanSpace.galileanTwistedCubic`) and a non-circular general helix
  (`PaperLib.GalileanSpace.exists_isGalileanHelix_not_isGalileanCircularHelix`).

## Main definitions

- `PaperLib.GalileanSpace.galileanEuclideanCircle`, `PaperLib.GalileanSpace.nonIsotropicLine`,
  `PaperLib.GalileanSpace.galileanCylinder`: Euclidean circles, non-isotropic straight lines, and
  circular cylinders in $\mathbb{G}_3$.
- `PaperLib.GalileanSpace.IsGalileanHelix`, `PaperLib.GalileanSpace.IsGalileanCircularHelix`:
  Galilean general and circular helices.
- `PaperLib.GalileanSpace.cylindricalHelixCoord`, `PaperLib.GalileanSpace.cylindricalHelix`,
  `PaperLib.GalileanSpace.galileanTwistedCubic`: parametric cylindrical helices and the Galilean
  twisted cubic.

## Main results

- `PaperLib.GalileanSpace.galileanCylinder_inter_euclideanPlaneAt`,
  `PaperLib.GalileanSpace.galileanCurvature_arcCurve_eq_zero_iff_exists_nonIsotropicLine`:
  cylinder cross-sections and the vanishing-curvature characterization of non-isotropic lines.
- `PaperLib.GalileanSpace.hasDerivAt_frenetTangent_add_smul_frenetBinormal_arcCurve`,
  `PaperLib.GalileanSpace.galileanLancretAxis_tfae`,
  `PaperLib.GalileanSpace.isGalileanHelix_arcCurve_iff_exists_lancretAxis`: the Galilean Lancret
  axis characterization theorem for general helices.
- `PaperLib.GalileanSpace.galileanCurvature_cylindricalHelix`,
  `PaperLib.GalileanSpace.galileanTorsion_cylindricalHelix`,
  `PaperLib.GalileanSpace.lancretAxis_cylindricalHelix`,
  `PaperLib.GalileanSpace.exists_isGalileanHelix_not_isGalileanCircularHelix`: cylindrical helix
  invariants and separation witnesses between general helices, circular helices, and non-helices.

## References

- Isaak M. Yaglom, *A Simple Non-Euclidean Geometry and Its Physical Basis*, Springer, 1979,
  doi:10.1007/978-1-4612-6135-3.
- Hans Sachs, *Isotrope Geometrie des Raumes*, Vieweg+Teubner, 1990,
  doi:10.1007/978-3-322-83785-1.
- Blaženka Divjak and Željka Milin Šipuš, *Special curves on ruled surfaces in Galilean and
  pseudo-Galilean spaces*, Acta Mathematica Hungarica, 2002, doi:10.1023/a:1022821824927.
- Željka Milin Šipuš, *Ruled Weingarten surfaces in the Galilean space*, Periodica Mathematica
  Hungarica, 2008, doi:10.1007/s10998-008-6213-6.
- Željka Milin Šipuš and Blaženka Divjak, *Translation surfaces in the Galilean space*, Glasnik
  Matematički, 2011, doi:10.3336/gm.46.2.14.
- Thomas Banchoff and Stephen Lovett, *Differential Geometry of Curves and Surfaces*, Chapman and
  Hall/CRC, 2016, doi:10.1201/b18913.
-/

public section

namespace PaperLib.GalileanSpace

section CirclesLinesAndCylinders

private lemma contDiff_one_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) :=
  ((hf : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f).fderiv_right le_rfl).clm_apply contDiff_const

private lemma contDiff_two_of_three {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 2 f :=
  hf.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)

private lemma differentiable_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ f :=
  (hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero

/-- The *Euclidean circle* $S^1_{\mathbb{G}}(x_0, y_0, z_0, r)$ of radius parameter $r$ centered
at $(x_0, y_0, z_0)$ inside the Euclidean plane $E_{x_0}$ of $\mathbb{G}_3$. -/
@[expose] def galileanEuclideanCircle (x₀ y₀ z₀ r : ℝ) : Set (Fin 3 → ℝ) :=
  {p : Fin 3 → ℝ | p 0 = x₀ ∧ (p 1 - y₀) ^ 2 + (p 2 - z₀) ^ 2 = r ^ 2}

lemma galileanEuclideanCircle_def (x₀ y₀ z₀ r : ℝ) :
    galileanEuclideanCircle x₀ y₀ z₀ r =
      {p : Fin 3 → ℝ | p 0 = x₀ ∧ (p 1 - y₀) ^ 2 + (p 2 - z₀) ^ 2 = r ^ 2} := rfl

@[grind =]
lemma mem_galileanEuclideanCircle_iff (x₀ y₀ z₀ r : ℝ) (p : Fin 3 → ℝ) :
    p ∈ galileanEuclideanCircle x₀ y₀ z₀ r ↔
      p 0 = x₀ ∧ (p 1 - y₀) ^ 2 + (p 2 - z₀) ^ 2 = r ^ 2 := Iff.rfl

/-- Every Euclidean circle $S^1_{\mathbb{G}}(x_0, y_0, z_0, r)$ lies inside the Euclidean plane
`PaperLib.GalileanSpace.euclideanPlaneAt` at temporal level $x_0$. -/
lemma galileanEuclideanCircle_subset_euclideanPlaneAt (x₀ y₀ z₀ r : ℝ) :
    galileanEuclideanCircle x₀ y₀ z₀ r ⊆ euclideanPlaneAt x₀ :=
  fun p hp ↦ (mem_euclideanPlaneAt_iff x₀ p).mpr
    ((mem_galileanEuclideanCircle_iff x₀ y₀ z₀ r p).mp hp).1

/-- Every point on `PaperLib.GalileanSpace.galileanEuclideanCircle` lies at Galilean distance
$|r|$ from its center $(x_0, y_0, z_0)$. -/
theorem galileanNorm_sub_eq_abs_of_mem_galileanEuclideanCircle {x₀ y₀ z₀ r : ℝ}
    {p : Fin 3 → ℝ} (hp : p ∈ galileanEuclideanCircle x₀ y₀ z₀ r) :
    galileanNorm (p - vec3 x₀ y₀ z₀) = |r| := by
  rcases (mem_galileanEuclideanCircle_iff x₀ y₀ z₀ r p).mp hp with ⟨hp0, hpr⟩
  rw [galileanNorm_of_isotropic (by simp [hp0])]
  simp only [Pi.sub_apply, vec3_one, vec3_two]
  rw [hpr, Real.sqrt_sq_eq_abs]

/-- Non-isotropic straight line $l_{a_1, b_1, a_2, b_2}(s) := (s, a_1 s + b_1, a_2 s + b_2)$ in
$\mathbb{G}_3$ parameterized by Galilean arc length. -/
@[expose] def nonIsotropicLine (a₁ b₁ a₂ b₂ : ℝ) : ℝ → Fin 3 → ℝ :=
  arcCurve (fun t ↦ a₁ * t + b₁) (fun t ↦ a₂ * t + b₂)

lemma nonIsotropicLine_def (a₁ b₁ a₂ b₂ : ℝ) :
    nonIsotropicLine a₁ b₁ a₂ b₂ = arcCurve (fun t ↦ a₁ * t + b₁) (fun t ↦ a₂ * t + b₂) := rfl

@[simp, grind =] lemma nonIsotropicLine_zero (a₁ b₁ a₂ b₂ s : ℝ) :
    nonIsotropicLine a₁ b₁ a₂ b₂ s 0 = s := rfl

@[simp, grind =] lemma nonIsotropicLine_one (a₁ b₁ a₂ b₂ s : ℝ) :
    nonIsotropicLine a₁ b₁ a₂ b₂ s 1 = a₁ * s + b₁ := rfl

@[simp, grind =] lemma nonIsotropicLine_two (a₁ b₁ a₂ b₂ s : ℝ) :
    nonIsotropicLine a₁ b₁ a₂ b₂ s 2 = a₂ * s + b₂ := rfl

/-- Explicit coordinate formula for `PaperLib.GalileanSpace.nonIsotropicLine` via
`PaperLib.GalileanSpace.vec3`. -/
lemma nonIsotropicLine_eq_vec3 (a₁ b₁ a₂ b₂ s : ℝ) :
    nonIsotropicLine a₁ b₁ a₂ b₂ s = vec3 s (a₁ * s + b₁) (a₂ * s + b₂) := by
  rw [nonIsotropicLine_def, arcCurve_def]

/-- Every `PaperLib.GalileanSpace.nonIsotropicLine` is parameterized by Galilean arc length. -/
lemma isArcLengthCurve_nonIsotropicLine (a₁ b₁ a₂ b₂ : ℝ) :
    IsArcLengthCurve (nonIsotropicLine a₁ b₁ a₂ b₂) := by
  rw [nonIsotropicLine_def]
  exact isArcLengthCurve_arcCurve _ _

/-- Every `PaperLib.GalileanSpace.nonIsotropicLine` is $C^n$ smooth for all $n$. -/
lemma contDiff_nonIsotropicLine (a₁ b₁ a₂ b₂ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (nonIsotropicLine a₁ b₁ a₂ b₂) := by
  rw [nonIsotropicLine_def]
  exact contDiff_arcCurve_iff.mpr
    ⟨(contDiff_const.mul contDiff_fun_id).add contDiff_const,
     (contDiff_const.mul contDiff_fun_id).add contDiff_const⟩

/-- Every `PaperLib.GalileanSpace.nonIsotropicLine` is an admissible curve in $\mathbb{G}_3$. -/
lemma isAdmissibleCurve_nonIsotropicLine (a₁ b₁ a₂ b₂ : ℝ) :
    IsAdmissibleCurve (nonIsotropicLine a₁ b₁ a₂ b₂) := by
  rw [nonIsotropicLine_def]
  exact isAdmissibleCurve_arcCurve
    ((differentiable_id.const_mul a₁).add_const b₁)
    ((differentiable_id.const_mul a₂).add_const b₂)

private lemma deriv_deriv_affine_eq_zero (a b s : ℝ) :
    deriv (deriv (fun t : ℝ ↦ a * t + b)) s = 0 := by
  have hd1 : deriv (fun t : ℝ ↦ a * t + b) = fun _ ↦ a :=
    funext fun t ↦ ((((hasDerivAt_id t).const_mul a).add_const b).congr_deriv (mul_one a)).deriv
  rw [hd1, deriv_const]

/-- Every non-isotropic straight line in $\mathbb{G}_3$ has identically zero Galilean
curvature. -/
@[simp, grind =]
theorem galileanCurvature_nonIsotropicLine (a₁ b₁ a₂ b₂ s : ℝ) :
    galileanCurvature (nonIsotropicLine a₁ b₁ a₂ b₂) s = 0 := by
  rw [nonIsotropicLine_def, galileanCurvature_arcCurve
    ((contDiff_const.mul contDiff_fun_id).add contDiff_const)
    ((contDiff_const.mul contDiff_fun_id).add contDiff_const) s,
    deriv_deriv_affine_eq_zero, deriv_deriv_affine_eq_zero]
  simp

private lemma eq_affine_of_deriv_deriv_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h0 : ∀ s : ℝ, deriv (deriv f) s = 0) (s : ℝ) :
    f s = deriv f 0 * s + f 0 := by
  have hdf : Differentiable ℝ (deriv f) :=
    (contDiff_one_deriv_of_two hf).differentiable one_ne_zero
  have hconst_df : ∀ t : ℝ, deriv f t = deriv f 0 :=
    fun t ↦ is_const_of_deriv_eq_zero hdf h0 t 0
  let g : ℝ → ℝ := fun t ↦ f t - deriv f 0 * t
  have hdg : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦
    ((differentiable_of_contDiff_two hf t).hasDerivAt.sub
      ((hasDerivAt_id t).const_mul (deriv f 0))).congr_deriv
      (by rw [hconst_df t, mul_one, sub_self])
  have hgs : g s = g 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hdg t).differentiableAt) (fun t ↦ (hdg t).deriv) s 0
  dsimp only [g] at hgs
  linarith

/-- Characterization of non-isotropic straight lines among $C^2$ Galilean arc-length curves:
$\kappa_{\Gamma_{y, z}}(s) = 0$ for all $s \in \mathbb{R}$ if and only if $\Gamma_{y, z}$ coincides
with `PaperLib.GalileanSpace.nonIsotropicLine` for some slope and intercept parameters
$a_1, b_1, a_2, b_2 \in \mathbb{R}$. -/
theorem galileanCurvature_arcCurve_eq_zero_iff_exists_nonIsotropicLine {y z : ℝ → ℝ}
    (hy : ContDiff ℝ 2 y) (hz : ContDiff ℝ 2 z) :
    (∀ s : ℝ, galileanCurvature (arcCurve y z) s = 0) ↔
      ∃ a₁ b₁ a₂ b₂ : ℝ, arcCurve y z = nonIsotropicLine a₁ b₁ a₂ b₂ := by
  refine ⟨fun hκ ↦ ?_, ?_⟩
  · have hyz0 : ∀ s : ℝ, deriv (deriv y) s ^ 2 + deriv (deriv z) s ^ 2 = 0 := fun s ↦ by
      have hs := hκ s
      rwa [galileanCurvature_arcCurve hy hz s, Real.sqrt_eq_zero (by positivity)] at hs
    have hy0 : ∀ s : ℝ, deriv (deriv y) s = 0 := fun s ↦ by
      nlinarith [hyz0 s, sq_nonneg (deriv (deriv y) s), sq_nonneg (deriv (deriv z) s)]
    have hz0 : ∀ s : ℝ, deriv (deriv z) s = 0 := fun s ↦ by
      nlinarith [hyz0 s, sq_nonneg (deriv (deriv y) s), sq_nonneg (deriv (deriv z) s)]
    refine ⟨deriv y 0, y 0, deriv z 0, z 0, ?_⟩
    ext s i
    fin_cases i
    · simp
    · simp [eq_affine_of_deriv_deriv_eq_zero hy hy0 s]
    · simp [eq_affine_of_deriv_deriv_eq_zero hz hz0 s]
  · rintro ⟨a₁, b₁, a₂, b₂, hEq⟩ s
    rw [hEq, galileanCurvature_nonIsotropicLine]

/-- The *circular cylinder* $C_{a_1, b_1, a_2, b_2, r}$ of radius parameter $r$ around the
non-isotropic axis line $l_{a_1, b_1, a_2, b_2}$ in $\mathbb{G}_3$. -/
@[expose] def galileanCylinder (a₁ b₁ a₂ b₂ r : ℝ) : Set (Fin 3 → ℝ) :=
  {p : Fin 3 → ℝ | (p 1 - (a₁ * p 0 + b₁)) ^ 2 + (p 2 - (a₂ * p 0 + b₂)) ^ 2 = r ^ 2}

lemma galileanCylinder_def (a₁ b₁ a₂ b₂ r : ℝ) :
    galileanCylinder a₁ b₁ a₂ b₂ r =
      {p : Fin 3 → ℝ | (p 1 - (a₁ * p 0 + b₁)) ^ 2 + (p 2 - (a₂ * p 0 + b₂)) ^ 2 = r ^ 2} := rfl

@[simp, grind =]
lemma mem_galileanCylinder_iff (a₁ b₁ a₂ b₂ r : ℝ) (p : Fin 3 → ℝ) :
    p ∈ galileanCylinder a₁ b₁ a₂ b₂ r ↔
      (p 1 - (a₁ * p 0 + b₁)) ^ 2 + (p 2 - (a₂ * p 0 + b₂)) ^ 2 = r ^ 2 := Iff.rfl

/-- Every fiber cross-section of `PaperLib.GalileanSpace.galileanCylinder` by the Euclidean plane
$E_s$ equals the Euclidean circle $S^1_{\mathbb{G}}(s, a_1 s + b_1, a_2 s + b_2, r)$. -/
theorem galileanCylinder_inter_euclideanPlaneAt (a₁ b₁ a₂ b₂ r s : ℝ) :
    galileanCylinder a₁ b₁ a₂ b₂ r ∩ euclideanPlaneAt s =
      galileanEuclideanCircle s (a₁ * s + b₁) (a₂ * s + b₂) r := by
  ext p
  simp only [Set.mem_inter_iff, mem_galileanCylinder_iff, mem_euclideanPlaneAt_iff,
    mem_galileanEuclideanCircle_iff]
  exact ⟨fun ⟨hcyl, hs⟩ ↦ ⟨hs, hs ▸ hcyl⟩, fun ⟨hs, hcir⟩ ↦ ⟨hs.symm ▸ hcir, hs⟩⟩

/-- Characterization of `PaperLib.GalileanSpace.galileanCylinder` via the Galilean self-pairing
of the isotropic displacement $p - l_{a_1, b_1, a_2, b_2}(p_0)$ from its axis line. -/
theorem mem_galileanCylinder_iff_galileanInner_sub (a₁ b₁ a₂ b₂ r : ℝ) (p : Fin 3 → ℝ) :
    p ∈ galileanCylinder a₁ b₁ a₂ b₂ r ↔
      galileanInner (p - nonIsotropicLine a₁ b₁ a₂ b₂ (p 0))
        (p - nonIsotropicLine a₁ b₁ a₂ b₂ (p 0)) = r ^ 2 := by
  have hiso : (p - nonIsotropicLine a₁ b₁ a₂ b₂ (p 0)) 0 = 0 := by simp
  rw [mem_galileanCylinder_iff, galileanInner_of_isotropic hiso hiso]
  simp only [Pi.sub_apply, nonIsotropicLine_one, nonIsotropicLine_two]
  ring_nf

end CirclesLinesAndCylinders

section GalileanHelicesAndLancretAxis

/-- A $C^3$ Galilean arc-length curve $\gamma : \mathbb{R} \to \mathbb{G}_3$ is a *Galilean
general helix* if $\kappa_\gamma(s) > 0$ and $\tau_\gamma(s) \neq 0$ for all $s \in \mathbb{R}$
and the curvature-to-torsion ratio $\kappa_\gamma(s) / \tau_\gamma(s)$ is constant on
$\mathbb{R}$. -/
@[expose] def IsGalileanHelix (γ : ℝ → Fin 3 → ℝ) : Prop :=
  IsArcLengthCurve γ ∧ ContDiff ℝ 3 γ ∧ (∀ s : ℝ, 0 < galileanCurvature γ s) ∧
    (∀ s : ℝ, galileanTorsion γ s ≠ 0) ∧
    ∃ c : ℝ, ∀ s : ℝ, galileanCurvature γ s / galileanTorsion γ s = c

lemma isGalileanHelix_def (γ : ℝ → Fin 3 → ℝ) :
    IsGalileanHelix γ =
      (IsArcLengthCurve γ ∧ ContDiff ℝ 3 γ ∧ (∀ s : ℝ, 0 < galileanCurvature γ s) ∧
        (∀ s : ℝ, galileanTorsion γ s ≠ 0) ∧
        ∃ c : ℝ, ∀ s : ℝ, galileanCurvature γ s / galileanTorsion γ s = c) := rfl

@[grind =]
lemma isGalileanHelix_iff (γ : ℝ → Fin 3 → ℝ) :
    IsGalileanHelix γ ↔
      IsArcLengthCurve γ ∧ ContDiff ℝ 3 γ ∧ (∀ s : ℝ, 0 < galileanCurvature γ s) ∧
        (∀ s : ℝ, galileanTorsion γ s ≠ 0) ∧
        ∃ c : ℝ, ∀ s : ℝ, galileanCurvature γ s / galileanTorsion γ s = c := Iff.rfl

/-- A $C^3$ Galilean arc-length curve $\gamma : \mathbb{R} \to \mathbb{G}_3$ is a *Galilean
circular helix* if there exist constants $\kappa_0 > 0$ and $\tau_0 \neq 0$ such that
$\kappa_\gamma(s) = \kappa_0$ and $\tau_\gamma(s) = \tau_0$ for all $s \in \mathbb{R}$. -/
@[expose] def IsGalileanCircularHelix (γ : ℝ → Fin 3 → ℝ) : Prop :=
  IsArcLengthCurve γ ∧ ContDiff ℝ 3 γ ∧
    ∃ κ₀ τ₀ : ℝ, 0 < κ₀ ∧ τ₀ ≠ 0 ∧
      (∀ s : ℝ, galileanCurvature γ s = κ₀) ∧ (∀ s : ℝ, galileanTorsion γ s = τ₀)

lemma isGalileanCircularHelix_def (γ : ℝ → Fin 3 → ℝ) :
    IsGalileanCircularHelix γ =
      (IsArcLengthCurve γ ∧ ContDiff ℝ 3 γ ∧
        ∃ κ₀ τ₀ : ℝ, 0 < κ₀ ∧ τ₀ ≠ 0 ∧
          (∀ s : ℝ, galileanCurvature γ s = κ₀) ∧ (∀ s : ℝ, galileanTorsion γ s = τ₀)) := rfl

@[grind =]
lemma isGalileanCircularHelix_iff (γ : ℝ → Fin 3 → ℝ) :
    IsGalileanCircularHelix γ ↔
      IsArcLengthCurve γ ∧ ContDiff ℝ 3 γ ∧
        ∃ κ₀ τ₀ : ℝ, 0 < κ₀ ∧ τ₀ ≠ 0 ∧
          (∀ s : ℝ, galileanCurvature γ s = κ₀) ∧ (∀ s : ℝ, galileanTorsion γ s = τ₀) := Iff.rfl

/-- Every Galilean circular helix is a Galilean general helix. -/
theorem IsGalileanCircularHelix.isGalileanHelix {γ : ℝ → Fin 3 → ℝ}
    (hγ : IsGalileanCircularHelix γ) : IsGalileanHelix γ := by
  rcases (isGalileanCircularHelix_iff γ).mp hγ with ⟨harc, hsmooth, κ₀, τ₀, hκ₀, hτ₀, hκ, hτ⟩
  exact (isGalileanHelix_iff γ).mpr
    ⟨harc, hsmooth, fun s ↦ (hκ s).symm ▸ hκ₀, fun s ↦ (hτ s).symm ▸ hτ₀,
      κ₀ / τ₀, fun s ↦ by rw [hκ s, hτ s]⟩

/-- `HasDerivAt` formula for the rectifying Darboux vector $T_\gamma(s) + c B_\gamma(s)$ along a
$C^3$ Galilean arc-length curve at any point where $\kappa_\gamma(s) \neq 0$:
$\frac{d}{ds}(T_\gamma(s) + c B_\gamma(s)) = (\kappa_\gamma(s) - c \tau_\gamma(s)) N_\gamma(s)$. -/
theorem hasDerivAt_frenetTangent_add_smul_frenetBinormal_arcCurve {y z : ℝ → ℝ}
    (hy : ContDiff ℝ 3 y) (hz : ContDiff ℝ 3 z) {s : ℝ}
    (hκ : galileanCurvature (arcCurve y z) s ≠ 0) (c : ℝ) :
    HasDerivAt (fun t ↦ frenetTangent (arcCurve y z) t + c • frenetBinormal (arcCurve y z) t)
      ((galileanCurvature (arcCurve y z) s - c * galileanTorsion (arcCurve y z) s) •
        frenetNormal (arcCurve y z) s) s := by
  have hT := hasDerivAt_frenetTangent_arcCurve (contDiff_two_of_three hy)
    (contDiff_two_of_three hz) hκ
  have hB := (hasDerivAt_frenetBinormal_arcCurve hy hz hκ).const_smul c
  refine (hT.add hB).congr_deriv ?_
  rw [smul_smul, sub_smul]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- `deriv` formula for the rectifying Darboux vector $T_\gamma(s) + c B_\gamma(s)$ along a $C^3$
Galilean arc-length curve at any point where $\kappa_\gamma(s) \neq 0$. -/
theorem deriv_frenetTangent_add_smul_frenetBinormal_arcCurve {y z : ℝ → ℝ}
    (hy : ContDiff ℝ 3 y) (hz : ContDiff ℝ 3 z) {s : ℝ}
    (hκ : galileanCurvature (arcCurve y z) s ≠ 0) (c : ℝ) :
    deriv (fun t ↦ frenetTangent (arcCurve y z) t + c • frenetBinormal (arcCurve y z) t) s =
      (galileanCurvature (arcCurve y z) s - c * galileanTorsion (arcCurve y z) s) •
        frenetNormal (arcCurve y z) s :=
  (hasDerivAt_frenetTangent_add_smul_frenetBinormal_arcCurve hy hz hκ c).deriv

/-- Any vector $U = T_\gamma(s) + c B_\gamma(s)$ along a $C^2$ Galilean arc-length curve
`PaperLib.GalileanSpace.arcCurve` necessarily has temporal coordinate $U_0 = 1$. -/
theorem lancretAxis_zero_eq_one {y z : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (hz : ContDiff ℝ 2 z)
    {c s : ℝ} {U : Fin 3 → ℝ}
    (hU : frenetTangent (arcCurve y z) s + c • frenetBinormal (arcCurve y z) s = U) :
    U 0 = 1 := by
  have h0 := congrFun hU 0
  rw [Pi.add_apply, Pi.smul_apply,
    frenetTangent_arcCurve (differentiable_of_contDiff_two hy s)
      (differentiable_of_contDiff_two hz s),
    frenetBinormal_arcCurve hy hz s] at h0
  simp only [vec3_zero, vec3_smul, mul_zero, smul_eq_mul, add_zero] at h0
  exact h0.symm

/-- Along a $C^3$ Galilean arc-length curve with $\kappa_\gamma > 0$ and $\tau_\gamma \neq 0$
everywhere, $\kappa_\gamma(s) / \tau_\gamma(s) = c$ for all $s \in \mathbb{R}$ if and only if
$\frac{d}{ds}(T_\gamma(s) + c B_\gamma(s)) = 0$ for all $s \in \mathbb{R}$. -/
theorem galileanCurvature_div_galileanTorsion_eq_iff_deriv_eq_zero {y z : ℝ → ℝ}
    (hy : ContDiff ℝ 3 y) (hz : ContDiff ℝ 3 z)
    (hκ : ∀ s : ℝ, 0 < galileanCurvature (arcCurve y z) s)
    (hτ : ∀ s : ℝ, galileanTorsion (arcCurve y z) s ≠ 0) (c : ℝ) :
    (∀ s : ℝ, galileanCurvature (arcCurve y z) s / galileanTorsion (arcCurve y z) s = c) ↔
      (∀ s : ℝ,
        deriv (fun t ↦ frenetTangent (arcCurve y z) t + c • frenetBinormal (arcCurve y z) t) s =
          0) := by
  have hy2 : ContDiff ℝ 2 y := contDiff_two_of_three hy
  have hz2 : ContDiff ℝ 2 z := contDiff_two_of_three hz
  refine forall_congr' fun s ↦ ?_
  have hκs : galileanCurvature (arcCurve y z) s ≠ 0 := (hκ s).ne'
  have hN_ne : frenetNormal (arcCurve y z) s ≠ 0 :=
    (isGalileanOrthonormalTrihedron_frenet_arcCurve hy2 hz2 hκs).ne_zero_N
  rw [deriv_frenetTangent_add_smul_frenetBinormal_arcCurve hy hz hκs c,
    smul_eq_zero_iff_left hN_ne, sub_eq_zero, div_eq_iff (hτ s)]

/-- Along a $C^3$ Galilean arc-length curve with $\kappa_\gamma > 0$ everywhere,
$\frac{d}{ds}(T_\gamma(s) + c B_\gamma(s)) = 0$ for all $s \in \mathbb{R}$ if and only if there
exists a constant vector $U \in \mathbb{G}_3$ such that $T_\gamma(s) + c B_\gamma(s) = U$ for all
$s \in \mathbb{R}$. -/
theorem deriv_frenetTangent_add_smul_frenetBinormal_eq_zero_iff_exists_const {y z : ℝ → ℝ}
    (hy : ContDiff ℝ 3 y) (hz : ContDiff ℝ 3 z)
    (hκ : ∀ s : ℝ, 0 < galileanCurvature (arcCurve y z) s) (c : ℝ) :
    (∀ s : ℝ,
      deriv (fun t ↦ frenetTangent (arcCurve y z) t + c • frenetBinormal (arcCurve y z) t) s = 0) ↔
      ∃ U : Fin 3 → ℝ,
        ∀ s : ℝ, frenetTangent (arcCurve y z) s + c • frenetBinormal (arcCurve y z) s = U := by
  let F : ℝ → Fin 3 → ℝ :=
    fun t ↦ frenetTangent (arcCurve y z) t + c • frenetBinormal (arcCurve y z) t
  have hF_diff : Differentiable ℝ F := fun s ↦
    (hasDerivAt_frenetTangent_add_smul_frenetBinormal_arcCurve hy hz (hκ s).ne' c).differentiableAt
  refine ⟨fun h0 ↦ ⟨F 0, fun s ↦ is_const_of_deriv_eq_zero hF_diff h0 s 0⟩, ?_⟩
  rintro ⟨U, hU⟩ s
  have hF_eq : F = fun _ ↦ U := funext hU
  change deriv F s = 0
  rw [hF_eq, deriv_const]

/-- Along a $C^3$ Galilean arc-length curve with $\kappa_\gamma > 0$ and $\tau_\gamma \neq 0$
everywhere, $\kappa_\gamma(s) / \tau_\gamma(s) = c$ for all $s \in \mathbb{R}$ if and only if
there exists a constant vector $U \in \mathbb{G}_3$ such that $T_\gamma(s) + c B_\gamma(s) = U$
for all $s \in \mathbb{R}$. -/
theorem galileanCurvature_div_galileanTorsion_eq_iff_exists_const {y z : ℝ → ℝ}
    (hy : ContDiff ℝ 3 y) (hz : ContDiff ℝ 3 z)
    (hκ : ∀ s : ℝ, 0 < galileanCurvature (arcCurve y z) s)
    (hτ : ∀ s : ℝ, galileanTorsion (arcCurve y z) s ≠ 0) (c : ℝ) :
    (∀ s : ℝ, galileanCurvature (arcCurve y z) s / galileanTorsion (arcCurve y z) s = c) ↔
      ∃ U : Fin 3 → ℝ,
        ∀ s : ℝ, frenetTangent (arcCurve y z) s + c • frenetBinormal (arcCurve y z) s = U :=
  (galileanCurvature_div_galileanTorsion_eq_iff_deriv_eq_zero hy hz hκ hτ c).trans
    (deriv_frenetTangent_add_smul_frenetBinormal_eq_zero_iff_exists_const hy hz hκ c)

/-- Three-way Galilean Lancret equivalence (`List.TFAE` form) for a $C^3$ Galilean arc-length
curve $\gamma = \Gamma_{y, z}$ with $\kappa_\gamma > 0$ and $\tau_\gamma \neq 0$ everywhere and
any constant $c \in \mathbb{R}$:
1. $\kappa_\gamma(s) / \tau_\gamma(s) = c$ for all $s \in \mathbb{R}$;
2. $\frac{d}{ds}(T_\gamma(s) + c B_\gamma(s)) = 0$ for all $s \in \mathbb{R}$;
3. there exists $U \in \mathbb{G}_3$ such that $T_\gamma(s) + c B_\gamma(s) = U$ for all
   $s \in \mathbb{R}$. -/
theorem galileanLancretAxis_tfae {y z : ℝ → ℝ}
    (hy : ContDiff ℝ 3 y) (hz : ContDiff ℝ 3 z)
    (hκ : ∀ s : ℝ, 0 < galileanCurvature (arcCurve y z) s)
    (hτ : ∀ s : ℝ, galileanTorsion (arcCurve y z) s ≠ 0) (c : ℝ) :
    List.TFAE
      [∀ s : ℝ, galileanCurvature (arcCurve y z) s / galileanTorsion (arcCurve y z) s = c,
       ∀ s : ℝ,
         deriv (fun t ↦ frenetTangent (arcCurve y z) t + c • frenetBinormal (arcCurve y z) t) s =
           0,
       ∃ U : Fin 3 → ℝ,
         ∀ s : ℝ, frenetTangent (arcCurve y z) s + c • frenetBinormal (arcCurve y z) s = U] := by
  tfae_have 1 ↔ 2 := galileanCurvature_div_galileanTorsion_eq_iff_deriv_eq_zero hy hz hκ hτ c
  tfae_have 2 ↔ 3 :=
    deriv_frenetTangent_add_smul_frenetBinormal_eq_zero_iff_exists_const hy hz hκ c
  tfae_finish

/-- Galilean Lancret axis characterization of general helices: a $C^3$ Galilean arc-length curve
$\gamma = \Gamma_{y, z}$ satisfying $\kappa_\gamma(s) > 0$ and $\tau_\gamma(s) \neq 0$ for all
$s \in \mathbb{R}$ is a Galilean general helix if and only if there exist $c \in \mathbb{R}$ and a
constant vector $U \in \mathbb{G}_3$ such that $T_\gamma(s) + c B_\gamma(s) = U$ for all
$s \in \mathbb{R}$. -/
theorem isGalileanHelix_arcCurve_iff_exists_lancretAxis {y z : ℝ → ℝ}
    (hy : ContDiff ℝ 3 y) (hz : ContDiff ℝ 3 z)
    (hκ : ∀ s : ℝ, 0 < galileanCurvature (arcCurve y z) s)
    (hτ : ∀ s : ℝ, galileanTorsion (arcCurve y z) s ≠ 0) :
    IsGalileanHelix (arcCurve y z) ↔
      ∃ (c : ℝ) (U : Fin 3 → ℝ),
        ∀ s : ℝ, frenetTangent (arcCurve y z) s + c • frenetBinormal (arcCurve y z) s = U := by
  rw [isGalileanHelix_iff]
  refine ⟨fun ⟨_, _, _, _, c, hc⟩ ↦
    ⟨c, (galileanCurvature_div_galileanTorsion_eq_iff_exists_const hy hz hκ hτ c).mp hc⟩, ?_⟩
  rintro ⟨c, U, hU⟩
  exact ⟨isArcLengthCurve_arcCurve y z, contDiff_arcCurve_iff.mpr ⟨hy, hz⟩, hκ, hτ, c,
    (galileanCurvature_div_galileanTorsion_eq_iff_exists_const hy hz hκ hτ c).mpr ⟨U, hU⟩⟩

end GalileanHelicesAndLancretAxis

section ParametricCylindricalHelix

/-- Scalar harmonic-linear component $t \mapsto a t + b + c_1 \cos(w t) + c_2 \sin(w t)$ of a
Galilean cylindrical helix. -/
@[expose] noncomputable def cylindricalHelixCoord (a b c₁ c₂ w t : ℝ) : ℝ :=
  a * t + b + c₁ * Real.cos (w * t) + c₂ * Real.sin (w * t)

lemma cylindricalHelixCoord_def (a b c₁ c₂ w : ℝ) :
    cylindricalHelixCoord a b c₁ c₂ w =
      fun t ↦ a * t + b + c₁ * Real.cos (w * t) + c₂ * Real.sin (w * t) := rfl

@[simp, grind =]
lemma cylindricalHelixCoord_apply (a b c₁ c₂ w t : ℝ) :
    cylindricalHelixCoord a b c₁ c₂ w t =
      a * t + b + c₁ * Real.cos (w * t) + c₂ * Real.sin (w * t) := rfl

/-- Smoothness ($C^n$ for all $n$) of `PaperLib.GalileanSpace.cylindricalHelixCoord`. -/
lemma contDiff_cylindricalHelixCoord (a b c₁ c₂ w : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cylindricalHelixCoord a b c₁ c₂ w) := by
  rw [cylindricalHelixCoord_def]
  have hwt : ContDiff ℝ n (fun t : ℝ ↦ w * t) := contDiff_const.mul contDiff_fun_id
  exact (((contDiff_const.mul contDiff_fun_id).add contDiff_const).add
    (contDiff_const.mul (Real.contDiff_cos.comp hwt))).add
    (contDiff_const.mul (Real.contDiff_sin.comp hwt))

/-- First `HasDerivAt` formula for `PaperLib.GalileanSpace.cylindricalHelixCoord`. -/
lemma hasDerivAt_cylindricalHelixCoord (a b c₁ c₂ w s : ℝ) :
    HasDerivAt (cylindricalHelixCoord a b c₁ c₂ w)
      (a - c₁ * w * Real.sin (w * s) + c₂ * w * Real.cos (w * s)) s := by
  rw [cylindricalHelixCoord_def]
  have hwt : HasDerivAt (fun t : ℝ ↦ w * t) w s :=
    ((hasDerivAt_id s).const_mul w).congr_deriv (mul_one w)
  have hcos : HasDerivAt (fun t : ℝ ↦ c₁ * Real.cos (w * t)) (c₁ * (-Real.sin (w * s) * w)) s :=
    ((Real.hasDerivAt_cos (w * s)).comp s hwt).const_mul c₁
  have hsin : HasDerivAt (fun t : ℝ ↦ c₂ * Real.sin (w * t)) (c₂ * (Real.cos (w * s) * w)) s :=
    ((Real.hasDerivAt_sin (w * s)).comp s hwt).const_mul c₂
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t + b) a s :=
    (((hasDerivAt_id s).const_mul a).add_const b).congr_deriv (mul_one a)
  exact ((hlin.add hcos).add hsin).congr_deriv (by ring)

/-- First `deriv` formula for `PaperLib.GalileanSpace.cylindricalHelixCoord`. -/
lemma deriv_cylindricalHelixCoord (a b c₁ c₂ w s : ℝ) :
    deriv (cylindricalHelixCoord a b c₁ c₂ w) s =
      a - c₁ * w * Real.sin (w * s) + c₂ * w * Real.cos (w * s) :=
  (hasDerivAt_cylindricalHelixCoord a b c₁ c₂ w s).deriv

/-- Second `deriv` formula for `PaperLib.GalileanSpace.cylindricalHelixCoord`. -/
lemma deriv_deriv_cylindricalHelixCoord (a b c₁ c₂ w s : ℝ) :
    deriv (deriv (cylindricalHelixCoord a b c₁ c₂ w)) s =
      -w ^ 2 * (c₁ * Real.cos (w * s) + c₂ * Real.sin (w * s)) := by
  have hfun : deriv (cylindricalHelixCoord a b c₁ c₂ w) =
      cylindricalHelixCoord 0 a (c₂ * w) (-c₁ * w) w := by
    ext t; rw [deriv_cylindricalHelixCoord, cylindricalHelixCoord_apply]; ring
  rw [hfun, deriv_cylindricalHelixCoord]
  ring

/-- Third `deriv` formula for `PaperLib.GalileanSpace.cylindricalHelixCoord`. -/
lemma deriv_deriv_deriv_cylindricalHelixCoord (a b c₁ c₂ w s : ℝ) :
    deriv (deriv (deriv (cylindricalHelixCoord a b c₁ c₂ w))) s =
      w ^ 3 * (c₁ * Real.sin (w * s) - c₂ * Real.cos (w * s)) := by
  have hfun : deriv (deriv (cylindricalHelixCoord a b c₁ c₂ w)) =
      cylindricalHelixCoord 0 0 (-w ^ 2 * c₁) (-w ^ 2 * c₂) w := by
    ext t; rw [deriv_deriv_cylindricalHelixCoord, cylindricalHelixCoord_apply]; ring
  rw [hfun, deriv_cylindricalHelixCoord]
  ring

/-- Parametric *cylindrical helix*
$H_{a_1, b_1, a_2, b_2, c_1, c_2, w}(s) :=
(s, a_1 s + b_1 + c_1 \cos(w s) + c_2 \sin(w s),
a_2 s + b_2 - c_2 \cos(w s) + c_1 \sin(w s))$ in $\mathbb{G}_3$. -/
@[expose] noncomputable def cylindricalHelix (a₁ b₁ a₂ b₂ c₁ c₂ w : ℝ) : ℝ → Fin 3 → ℝ :=
  arcCurve (cylindricalHelixCoord a₁ b₁ c₁ c₂ w) (cylindricalHelixCoord a₂ b₂ (-c₂) c₁ w)

lemma cylindricalHelix_def (a₁ b₁ a₂ b₂ c₁ c₂ w : ℝ) :
    cylindricalHelix a₁ b₁ a₂ b₂ c₁ c₂ w =
      arcCurve (cylindricalHelixCoord a₁ b₁ c₁ c₂ w)
        (cylindricalHelixCoord a₂ b₂ (-c₂) c₁ w) := rfl

@[simp, grind =] lemma cylindricalHelix_zero (a₁ b₁ a₂ b₂ c₁ c₂ w s : ℝ) :
    cylindricalHelix a₁ b₁ a₂ b₂ c₁ c₂ w s 0 = s := rfl

@[simp, grind =] lemma cylindricalHelix_one (a₁ b₁ a₂ b₂ c₁ c₂ w s : ℝ) :
    cylindricalHelix a₁ b₁ a₂ b₂ c₁ c₂ w s 1 =
      a₁ * s + b₁ + c₁ * Real.cos (w * s) + c₂ * Real.sin (w * s) := rfl

@[simp, grind =] lemma cylindricalHelix_two (a₁ b₁ a₂ b₂ c₁ c₂ w s : ℝ) :
    cylindricalHelix a₁ b₁ a₂ b₂ c₁ c₂ w s 2 =
      a₂ * s + b₂ + -c₂ * Real.cos (w * s) + c₁ * Real.sin (w * s) := rfl

/-- Explicit coordinate formula for `PaperLib.GalileanSpace.cylindricalHelix` via
`PaperLib.GalileanSpace.vec3`. -/
lemma cylindricalHelix_eq_vec3 (a₁ b₁ a₂ b₂ c₁ c₂ w s : ℝ) :
    cylindricalHelix a₁ b₁ a₂ b₂ c₁ c₂ w s =
      vec3 s
        (a₁ * s + b₁ + c₁ * Real.cos (w * s) + c₂ * Real.sin (w * s))
        (a₂ * s + b₂ - c₂ * Real.cos (w * s) + c₁ * Real.sin (w * s)) := by
  rw [cylindricalHelix_def, arcCurve_def, cylindricalHelixCoord_apply, cylindricalHelixCoord_apply]
  congr 1
  ring

/-- Every `PaperLib.GalileanSpace.cylindricalHelix` is parameterized by Galilean arc length. -/
lemma isArcLengthCurve_cylindricalHelix (a₁ b₁ a₂ b₂ c₁ c₂ w : ℝ) :
    IsArcLengthCurve (cylindricalHelix a₁ b₁ a₂ b₂ c₁ c₂ w) := by
  rw [cylindricalHelix_def]
  exact isArcLengthCurve_arcCurve _ _

/-- Every `PaperLib.GalileanSpace.cylindricalHelix` is $C^n$ smooth for all $n$. -/
lemma contDiff_cylindricalHelix (a₁ b₁ a₂ b₂ c₁ c₂ w : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cylindricalHelix a₁ b₁ a₂ b₂ c₁ c₂ w) := by
  rw [cylindricalHelix_def]
  exact contDiff_arcCurve_iff.mpr
    ⟨contDiff_cylindricalHelixCoord a₁ b₁ c₁ c₂ w,
     contDiff_cylindricalHelixCoord a₂ b₂ (-c₂) c₁ w⟩

/-- Every point of `PaperLib.GalileanSpace.cylindricalHelix` lies on the circular cylinder
`PaperLib.GalileanSpace.galileanCylinder` of radius $\sqrt{c_1^2 + c_2^2}$ around the axis line
$l_{a_1, b_1, a_2, b_2}$. -/
theorem cylindricalHelix_mem_galileanCylinder (a₁ b₁ a₂ b₂ c₁ c₂ w s : ℝ) :
    cylindricalHelix a₁ b₁ a₂ b₂ c₁ c₂ w s ∈
      galileanCylinder a₁ b₁ a₂ b₂ (Real.sqrt (c₁ ^ 2 + c₂ ^ 2)) := by
  rw [mem_galileanCylinder_iff, cylindricalHelix_eq_vec3, Real.sq_sqrt (by positivity)]
  simp only [vec3_zero, vec3_one, vec3_two]
  calc
    (a₁ * s + b₁ + c₁ * Real.cos (w * s) + c₂ * Real.sin (w * s) - (a₁ * s + b₁)) ^ 2 +
        (a₂ * s + b₂ - c₂ * Real.cos (w * s) + c₁ * Real.sin (w * s) - (a₂ * s + b₂)) ^ 2
      = (c₁ ^ 2 + c₂ ^ 2) * (Real.cos (w * s) ^ 2 + Real.sin (w * s) ^ 2) := by ring
    _ = c₁ ^ 2 + c₂ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Exact Galilean curvature of `PaperLib.GalileanSpace.cylindricalHelix`:
$\kappa(s) = \sqrt{c_1^2 + c_2^2}\, w^2$ for all $s \in \mathbb{R}$. -/
theorem galileanCurvature_cylindricalHelix (a₁ b₁ a₂ b₂ c₁ c₂ w s : ℝ) :
    galileanCurvature (cylindricalHelix a₁ b₁ a₂ b₂ c₁ c₂ w) s =
      Real.sqrt (c₁ ^ 2 + c₂ ^ 2) * w ^ 2 := by
  rw [cylindricalHelix_def,
    galileanCurvature_arcCurve (contDiff_cylindricalHelixCoord a₁ b₁ c₁ c₂ w)
      (contDiff_cylindricalHelixCoord a₂ b₂ (-c₂) c₁ w) s,
    deriv_deriv_cylindricalHelixCoord, deriv_deriv_cylindricalHelixCoord]
  have hsq : (-w ^ 2 * (c₁ * Real.cos (w * s) + c₂ * Real.sin (w * s))) ^ 2 +
      (-w ^ 2 * (-c₂ * Real.cos (w * s) + c₁ * Real.sin (w * s))) ^ 2 =
      (c₁ ^ 2 + c₂ ^ 2) * (w ^ 2) ^ 2 := by
    calc
      (-w ^ 2 * (c₁ * Real.cos (w * s) + c₂ * Real.sin (w * s))) ^ 2 +
          (-w ^ 2 * (-c₂ * Real.cos (w * s) + c₁ * Real.sin (w * s))) ^ 2
        = (c₁ ^ 2 + c₂ ^ 2) * (w ^ 2) ^ 2 * (Real.cos (w * s) ^ 2 + Real.sin (w * s) ^ 2) := by
          ring
      _ = (c₁ ^ 2 + c₂ ^ 2) * (w ^ 2) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg w)]

private lemma sq_add_sq_pos_of_or_ne_zero {c₁ c₂ : ℝ} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    0 < c₁ ^ 2 + c₂ ^ 2 := by
  rcases hc with hc1 | hc2
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc1) (sq_nonneg c₂)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg c₁) (sq_pos_of_ne_zero hc2)

/-- Exact Galilean torsion of a nondegenerate `PaperLib.GalileanSpace.cylindricalHelix`:
whenever $(c_1, c_2) \neq (0, 0)$ and $w \neq 0$, $\tau(s) = w$ for all $s \in \mathbb{R}$. -/
theorem galileanTorsion_cylindricalHelix {c₁ c₂ w : ℝ} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hw : w ≠ 0)
    (a₁ b₁ a₂ b₂ s : ℝ) :
    galileanTorsion (cylindricalHelix a₁ b₁ a₂ b₂ c₁ c₂ w) s = w := by
  have hden_ne : (c₁ ^ 2 + c₂ ^ 2) * w ^ 4 ≠ 0 :=
    mul_ne_zero (sq_add_sq_pos_of_or_ne_zero hc).ne' (pow_ne_zero 4 hw)
  rw [cylindricalHelix_def,
    galileanTorsion_arcCurve (contDiff_cylindricalHelixCoord a₁ b₁ c₁ c₂ w)
      (contDiff_cylindricalHelixCoord a₂ b₂ (-c₂) c₁ w) s,
    deriv_deriv_cylindricalHelixCoord, deriv_deriv_cylindricalHelixCoord,
    deriv_deriv_deriv_cylindricalHelixCoord, deriv_deriv_deriv_cylindricalHelixCoord]
  have hsc := Real.cos_sq_add_sin_sq (w * s)
  have hnum : (-w ^ 2 * (c₁ * Real.cos (w * s) + c₂ * Real.sin (w * s))) *
        (w ^ 3 * (-c₂ * Real.sin (w * s) - c₁ * Real.cos (w * s))) -
      (w ^ 3 * (c₁ * Real.sin (w * s) - c₂ * Real.cos (w * s))) *
        (-w ^ 2 * (-c₂ * Real.cos (w * s) + c₁ * Real.sin (w * s))) =
      w * ((c₁ ^ 2 + c₂ ^ 2) * w ^ 4) := by
    linear_combination w * ((c₁ ^ 2 + c₂ ^ 2) * w ^ 4) * hsc
  have hden : (-w ^ 2 * (c₁ * Real.cos (w * s) + c₂ * Real.sin (w * s))) ^ 2 +
      (-w ^ 2 * (-c₂ * Real.cos (w * s) + c₁ * Real.sin (w * s))) ^ 2 =
      (c₁ ^ 2 + c₂ ^ 2) * w ^ 4 := by
    linear_combination (c₁ ^ 2 + c₂ ^ 2) * w ^ 4 * hsc
  rw [hnum, hden, mul_div_cancel_right₀ w hden_ne]

/-- Every nondegenerate `PaperLib.GalileanSpace.cylindricalHelix` ($(c_1, c_2) \neq (0, 0)$ and
$w \neq 0$) is a Galilean circular helix. -/
theorem isGalileanCircularHelix_cylindricalHelix {c₁ c₂ w : ℝ} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0)
    (hw : w ≠ 0) (a₁ b₁ a₂ b₂ : ℝ) :
    IsGalileanCircularHelix (cylindricalHelix a₁ b₁ a₂ b₂ c₁ c₂ w) :=
  (isGalileanCircularHelix_iff _).mpr
    ⟨isArcLengthCurve_cylindricalHelix a₁ b₁ a₂ b₂ c₁ c₂ w,
     contDiff_cylindricalHelix a₁ b₁ a₂ b₂ c₁ c₂ w,
     Real.sqrt (c₁ ^ 2 + c₂ ^ 2) * w ^ 2, w,
     mul_pos (Real.sqrt_pos.mpr (sq_add_sq_pos_of_or_ne_zero hc)) (sq_pos_of_ne_zero hw), hw,
     galileanCurvature_cylindricalHelix a₁ b₁ a₂ b₂ c₁ c₂ w,
     galileanTorsion_cylindricalHelix hc hw a₁ b₁ a₂ b₂⟩

/-- Every nondegenerate `PaperLib.GalileanSpace.cylindricalHelix` ($(c_1, c_2) \neq (0, 0)$ and
$w \neq 0$) is a Galilean general helix. -/
theorem isGalileanHelix_cylindricalHelix {c₁ c₂ w : ℝ} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hw : w ≠ 0)
    (a₁ b₁ a₂ b₂ : ℝ) :
    IsGalileanHelix (cylindricalHelix a₁ b₁ a₂ b₂ c₁ c₂ w) :=
  (isGalileanCircularHelix_cylindricalHelix hc hw a₁ b₁ a₂ b₂).isGalileanHelix

/-- Explicit constant Lancret axis of a nondegenerate `PaperLib.GalileanSpace.cylindricalHelix`:
whenever $(c_1, c_2) \neq (0, 0)$ and $w \neq 0$,
$T_\gamma(s) + \sqrt{c_1^2 + c_2^2}\, w B_\gamma(s) = (1, a_1, a_2)$, the unit velocity vector of
the cylinder axis line $l_{a_1, b_1, a_2, b_2}$. -/
theorem lancretAxis_cylindricalHelix {c₁ c₂ w : ℝ} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hw : w ≠ 0)
    (a₁ b₁ a₂ b₂ s : ℝ) :
    frenetTangent (cylindricalHelix a₁ b₁ a₂ b₂ c₁ c₂ w) s +
        (Real.sqrt (c₁ ^ 2 + c₂ ^ 2) * w) •
          frenetBinormal (cylindricalHelix a₁ b₁ a₂ b₂ c₁ c₂ w) s =
      vec3 1 a₁ a₂ := by
  have hR_ne : Real.sqrt (c₁ ^ 2 + c₂ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (sq_add_sq_pos_of_or_ne_zero hc)).ne'
  have hy2 : ContDiff ℝ 2 (cylindricalHelixCoord a₁ b₁ c₁ c₂ w) :=
    contDiff_cylindricalHelixCoord a₁ b₁ c₁ c₂ w
  have hz2 : ContDiff ℝ 2 (cylindricalHelixCoord a₂ b₂ (-c₂) c₁ w) :=
    contDiff_cylindricalHelixCoord a₂ b₂ (-c₂) c₁ w
  have hκ : galileanCurvature (arcCurve (cylindricalHelixCoord a₁ b₁ c₁ c₂ w)
      (cylindricalHelixCoord a₂ b₂ (-c₂) c₁ w)) s =
      Real.sqrt (c₁ ^ 2 + c₂ ^ 2) * w ^ 2 := by
    rw [← cylindricalHelix_def, galileanCurvature_cylindricalHelix]
  rw [cylindricalHelix_def,
    frenetTangent_arcCurve (hasDerivAt_cylindricalHelixCoord a₁ b₁ c₁ c₂ w s).differentiableAt
      (hasDerivAt_cylindricalHelixCoord a₂ b₂ (-c₂) c₁ w s).differentiableAt,
    frenetBinormal_arcCurve hy2 hz2 s, hκ,
    deriv_cylindricalHelixCoord, deriv_cylindricalHelixCoord,
    deriv_deriv_cylindricalHelixCoord, deriv_deriv_cylindricalHelixCoord, smul_smul]
  have hcoef : Real.sqrt (c₁ ^ 2 + c₂ ^ 2) * w * (Real.sqrt (c₁ ^ 2 + c₂ ^ 2) * w ^ 2)⁻¹ = w⁻¹ := by
    field_simp [hR_ne, hw]
  rw [hcoef, vec3_smul, vec3_add, vec3_inj]
  refine ⟨by ring, ?_, ?_⟩ <;> (field_simp [hw]; ring)

end ParametricCylindricalHelix

section HelixAndNonHelixWitnesses

/-- No non-isotropic straight line `PaperLib.GalileanSpace.nonIsotropicLine` is a Galilean
general helix, since its Galilean curvature vanishes identically. -/
lemma not_isGalileanHelix_nonIsotropicLine (a₁ b₁ a₂ b₂ : ℝ) :
    ¬ IsGalileanHelix (nonIsotropicLine a₁ b₁ a₂ b₂) := by
  intro h
  have h0 := ((isGalileanHelix_iff _).mp h).2.2.1 0
  rw [galileanCurvature_nonIsotropicLine] at h0
  exact lt_irrefl 0 h0

/-- No non-isotropic straight line `PaperLib.GalileanSpace.nonIsotropicLine` is a Galilean
circular helix. -/
lemma not_isGalileanCircularHelix_nonIsotropicLine (a₁ b₁ a₂ b₂ : ℝ) :
    ¬ IsGalileanCircularHelix (nonIsotropicLine a₁ b₁ a₂ b₂) :=
  fun h ↦ not_isGalileanHelix_nonIsotropicLine a₁ b₁ a₂ b₂ h.isGalileanHelix

/-- The *Galilean twisted cubic* $\Gamma_{s^2 / 2, s^3 / 6}(s) := (s, s^2 / 2, s^3 / 6)$ in
$\mathbb{G}_3$. -/
@[expose] noncomputable def galileanTwistedCubic : ℝ → Fin 3 → ℝ :=
  arcCurve (fun s ↦ s ^ 2 / 2) (fun s ↦ s ^ 3 / 6)

lemma galileanTwistedCubic_def :
    galileanTwistedCubic = arcCurve (fun s ↦ s ^ 2 / 2) (fun s ↦ s ^ 3 / 6) := rfl

@[simp, grind =] lemma galileanTwistedCubic_zero (s : ℝ) : galileanTwistedCubic s 0 = s := rfl

@[simp, grind =]
lemma galileanTwistedCubic_one (s : ℝ) : galileanTwistedCubic s 1 = s ^ 2 / 2 := rfl

@[simp, grind =]
lemma galileanTwistedCubic_two (s : ℝ) : galileanTwistedCubic s 2 = s ^ 3 / 6 := rfl

private lemma deriv_deriv_twistedCubic_y :
    deriv (deriv (fun t : ℝ ↦ t ^ 2 / 2)) = fun _ ↦ 1 := by
  have hd1 : deriv (fun t : ℝ ↦ t ^ 2 / 2) = id := funext fun t ↦ by
    rw [id_eq]
    exact (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)).deriv
  ext s
  rw [hd1, deriv_id]


private lemma deriv_deriv_twistedCubic_z (s : ℝ) :
    deriv (deriv (fun t : ℝ ↦ t ^ 3 / 6)) s = s := by
  have hd1 : deriv (fun t : ℝ ↦ t ^ 3 / 6) = fun t ↦ t ^ 2 / 2 :=
    funext fun t ↦ (((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)).deriv
  rw [hd1]
  exact (((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)).deriv

private lemma deriv_deriv_deriv_twistedCubic_z (s : ℝ) :
    deriv (deriv (deriv (fun t : ℝ ↦ t ^ 3 / 6))) s = 1 := by
  rw [show deriv (deriv (fun t : ℝ ↦ t ^ 3 / 6)) = id from funext deriv_deriv_twistedCubic_z,
    deriv_id]

/-- Exact Galilean curvature $\kappa(s) = \sqrt{1 + s^2}$ of
`PaperLib.GalileanSpace.galileanTwistedCubic`. -/
lemma galileanCurvature_galileanTwistedCubic (s : ℝ) :
    galileanCurvature galileanTwistedCubic s = Real.sqrt (1 + s ^ 2) := by
  rw [galileanTwistedCubic_def,
    galileanCurvature_arcCurve ((contDiff_fun_id.pow 2).div_const 2)
      ((contDiff_fun_id.pow 3).div_const 6) s,
    deriv_deriv_twistedCubic_y, deriv_deriv_twistedCubic_z, one_pow]

/-- Exact Galilean torsion $\tau(s) = (1 + s^2)^{-1}$ of
`PaperLib.GalileanSpace.galileanTwistedCubic`. -/
lemma galileanTorsion_galileanTwistedCubic (s : ℝ) :
    galileanTorsion galileanTwistedCubic s = (1 + s ^ 2)⁻¹ := by
  rw [galileanTwistedCubic_def,
    galileanTorsion_arcCurve ((contDiff_fun_id.pow 2).div_const 2)
      ((contDiff_fun_id.pow 3).div_const 6) s,
    deriv_deriv_twistedCubic_y, deriv_const,
    deriv_deriv_twistedCubic_z, deriv_deriv_deriv_twistedCubic_z]
  ring

/-- The Galilean twisted cubic has strictly positive Galilean curvature everywhere on
$\mathbb{R}$. -/
theorem galileanCurvature_galileanTwistedCubic_pos (s : ℝ) :
    0 < galileanCurvature galileanTwistedCubic s := by
  rw [galileanCurvature_galileanTwistedCubic]
  exact Real.sqrt_pos.mpr (by positivity)

/-- The Galilean twisted cubic has strictly positive Galilean torsion everywhere on
$\mathbb{R}$. -/
theorem galileanTorsion_galileanTwistedCubic_pos (s : ℝ) :
    0 < galileanTorsion galileanTwistedCubic s := by
  rw [galileanTorsion_galileanTwistedCubic]
  positivity

/-- Although `PaperLib.GalileanSpace.galileanTwistedCubic` is smooth, parameterized by Galilean
arc length, and has $\kappa(s) > 0$ and $\tau(s) > 0$ everywhere, its ratio
$\kappa(s) / \tau(s) = (1 + s^2)^{3/2}$ is nonconstant ($1$ at $s = 0$ versus $2\sqrt{2}$ at
$s = 1$), so it is not a Galilean general helix. -/
theorem not_isGalileanHelix_galileanTwistedCubic :
    ¬ IsGalileanHelix galileanTwistedCubic := by
  intro h
  rcases (isGalileanHelix_iff _).mp h with ⟨_, _, _, _, c, hc⟩
  have h0 := hc 0
  have h1 := hc 1
  rw [galileanCurvature_galileanTwistedCubic, galileanTorsion_galileanTwistedCubic] at h0 h1
  norm_num at h0 h1
  subst h0
  have hsq := congrArg (· ^ 2) h1
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- The Galilean twisted cubic is not a Galilean circular helix. -/
lemma not_isGalileanCircularHelix_galileanTwistedCubic :
    ¬ IsGalileanCircularHelix galileanTwistedCubic :=
  fun h ↦ not_isGalileanHelix_galileanTwistedCubic h.isGalileanHelix

private lemma contDiff_three_integral_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 3 (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, f u) ∧
      deriv (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, f u) = f := by
  have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) (f s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 s)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
  have hderiv : deriv (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) = f := funext fun s ↦ (hd s).deriv
  have hc3 : ContDiff ℝ (2 + 1) (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) :=
    contDiff_succ_iff_deriv.mpr
      ⟨fun s ↦ (hd s).differentiableAt, fun h ↦ by simp at h, hderiv.symm ▸ hf⟩
  exact ⟨hc3, hderiv⟩

/-- Separation of general and circular Galilean helices: the smooth arc-length curve
$\gamma = \Gamma_{y, z}$ with $y(s) = \int_0^s \cos(u + u^3 / 3)\, du$ and
$z(s) = \int_0^s \sin(u + u^3 / 3)\, du$ has $\kappa_\gamma(s) = \tau_\gamma(s) = 1 + s^2 > 0$
everywhere and constant ratio $\kappa_\gamma / \tau_\gamma \equiv 1$, hence is a Galilean general
helix that is not a Galilean circular helix. -/
theorem exists_isGalileanHelix_not_isGalileanCircularHelix :
    ∃ γ : ℝ → Fin 3 → ℝ, IsGalileanHelix γ ∧ ¬ IsGalileanCircularHelix γ := by
  let θ : ℝ → ℝ := fun u ↦ u + u ^ 3 / 3
  have hθ_cd : ContDiff ℝ 2 θ := contDiff_fun_id.add ((contDiff_fun_id.pow 3).div_const 3)
  have hθ_hd : ∀ s : ℝ, HasDerivAt θ (1 + s ^ 2) s := fun s ↦
    ((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).div_const 3)).congr_deriv (by ring)
  let y : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, Real.cos (θ u)
  let z : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, Real.sin (θ u)
  have hy_int : ContDiff ℝ 3 y ∧ deriv y = fun s ↦ Real.cos (θ s) :=
    contDiff_three_integral_of_contDiff_two (f := fun u ↦ Real.cos (θ u))
      (Real.contDiff_cos.comp hθ_cd)
  have hz_int : ContDiff ℝ 3 z ∧ deriv z = fun s ↦ Real.sin (θ s) :=
    contDiff_three_integral_of_contDiff_two (f := fun u ↦ Real.sin (θ u))
      (Real.contDiff_sin.comp hθ_cd)
  rcases hy_int with ⟨hy3, hy_deriv⟩
  rcases hz_int with ⟨hz3, hz_deriv⟩
  have hy2 : deriv (deriv y) = fun s ↦ -(1 + s ^ 2) * Real.sin (θ s) := by
    rw [hy_deriv]
    ext s
    exact (((Real.hasDerivAt_cos (θ s)).comp s (hθ_hd s)).congr_deriv (by ring)).deriv
  have hz2 : deriv (deriv z) = fun s ↦ (1 + s ^ 2) * Real.cos (θ s) := by
    rw [hz_deriv]
    ext s
    exact (((Real.hasDerivAt_sin (θ s)).comp s (hθ_hd s)).congr_deriv (by ring)).deriv
  have hy3' : ∀ s : ℝ, deriv (deriv (deriv y)) s =
      -2 * s * Real.sin (θ s) - (1 + s ^ 2) ^ 2 * Real.cos (θ s) := fun s ↦ by
    rw [hy2]
    have hp : HasDerivAt (fun t : ℝ ↦ -(1 + t ^ 2)) (-2 * s) s :=
      (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_pow 2 s)).neg).congr_deriv (by ring)
    have hq : HasDerivAt (fun t : ℝ ↦ Real.sin (θ t)) (Real.cos (θ s) * (1 + s ^ 2)) s :=
      (Real.hasDerivAt_sin (θ s)).comp s (hθ_hd s)
    exact ((hp.mul hq).congr_deriv (by ring)).deriv
  have hz3' : ∀ s : ℝ, deriv (deriv (deriv z)) s =
      2 * s * Real.cos (θ s) - (1 + s ^ 2) ^ 2 * Real.sin (θ s) := fun s ↦ by
    rw [hz2]
    have hp : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * s) s :=
      ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_pow 2 s)).congr_deriv (by ring)
    have hq : HasDerivAt (fun t : ℝ ↦ Real.cos (θ t)) (-Real.sin (θ s) * (1 + s ^ 2)) s :=
      (Real.hasDerivAt_cos (θ s)).comp s (hθ_hd s)
    exact ((hp.mul hq).congr_deriv (by ring)).deriv
  have hden : ∀ s : ℝ,
      (-(1 + s ^ 2) * Real.sin (θ s)) ^ 2 + ((1 + s ^ 2) * Real.cos (θ s)) ^ 2 =
        (1 + s ^ 2) ^ 2 := fun s ↦ by
    linear_combination (1 + s ^ 2) ^ 2 * Real.cos_sq_add_sin_sq (θ s)
  have hκ_eq : ∀ s : ℝ, galileanCurvature (arcCurve y z) s = 1 + s ^ 2 := fun s ↦ by
    rw [galileanCurvature_arcCurve (contDiff_two_of_three hy3) (contDiff_two_of_three hz3) s,
      hy2, hz2, hden s, Real.sqrt_sq (by positivity)]
  have hτ_eq : ∀ s : ℝ, galileanTorsion (arcCurve y z) s = 1 + s ^ 2 := fun s ↦ by
    have hpos : 0 < 1 + s ^ 2 := by positivity
    rw [galileanTorsion_arcCurve hy3 hz3 s, hy3' s, hz3' s, hy2, hz2, hden s]
    have hnum : -(1 + s ^ 2) * Real.sin (θ s) *
          (2 * s * Real.cos (θ s) - (1 + s ^ 2) ^ 2 * Real.sin (θ s)) -
        (-2 * s * Real.sin (θ s) - (1 + s ^ 2) ^ 2 * Real.cos (θ s)) *
          ((1 + s ^ 2) * Real.cos (θ s)) = (1 + s ^ 2) * (1 + s ^ 2) ^ 2 := by
      linear_combination (1 + s ^ 2) * (1 + s ^ 2) ^ 2 * Real.cos_sq_add_sin_sq (θ s)
    rw [hnum, mul_div_cancel_right₀ _ (pow_ne_zero 2 hpos.ne')]
  refine ⟨arcCurve y z, ?_, ?_⟩
  · exact (isGalileanHelix_iff _).mpr
      ⟨isArcLengthCurve_arcCurve y z, contDiff_arcCurve_iff.mpr ⟨hy3, hz3⟩,
       fun s ↦ by rw [hκ_eq s]; positivity, fun s ↦ by rw [hτ_eq s]; positivity,
       1, fun s ↦ by rw [hκ_eq s, hτ_eq s, div_self (by positivity)]⟩
  · intro hcirc
    rcases (isGalileanCircularHelix_iff _).mp hcirc with ⟨_, _, κ₀, _, _, _, hκc, _⟩
    have h0 := hκc 0; have h1 := hκc 1
    rw [hκ_eq 0] at h0; rw [hκ_eq 1] at h1
    linarith

/-- Smooth positive witness for `PaperLib.GalileanSpace.IsGalileanCircularHelix`. -/
lemma exists_isGalileanCircularHelix : ∃ γ : ℝ → Fin 3 → ℝ, IsGalileanCircularHelix γ :=
  ⟨cylindricalHelix 0 0 0 0 1 0 1,
    isGalileanCircularHelix_cylindricalHelix (Or.inl one_ne_zero) one_ne_zero 0 0 0 0⟩

/-- Negative witness for `PaperLib.GalileanSpace.IsGalileanCircularHelix`. -/
lemma exists_not_isGalileanCircularHelix : ∃ γ : ℝ → Fin 3 → ℝ, ¬ IsGalileanCircularHelix γ :=
  ⟨nonIsotropicLine 0 0 0 0, not_isGalileanCircularHelix_nonIsotropicLine 0 0 0 0⟩

/-- Smooth positive witness for `PaperLib.GalileanSpace.IsGalileanHelix`. -/
lemma exists_isGalileanHelix : ∃ γ : ℝ → Fin 3 → ℝ, IsGalileanHelix γ :=
  ⟨cylindricalHelix 0 0 0 0 1 0 1,
    isGalileanHelix_cylindricalHelix (Or.inl one_ne_zero) one_ne_zero 0 0 0 0⟩

/-- Negative witness for `PaperLib.GalileanSpace.IsGalileanHelix`. -/
lemma exists_not_isGalileanHelix : ∃ γ : ℝ → Fin 3 → ℝ, ¬ IsGalileanHelix γ :=
  ⟨galileanTwistedCubic, not_isGalileanHelix_galileanTwistedCubic⟩

end HelixAndNonHelixWitnesses

end PaperLib.GalileanSpace
